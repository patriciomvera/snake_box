import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s26681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053968763756265483) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 5682263782215928414216) (lf 95119098552453) (lf 95119098552453)) (lf 5973286983) (lf 13503521126143666798638)) (node (node (lf 352267) (lf 819749695013699628) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 7674755346455666966554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1712335) (lf 3195149)) (node (node (lf 1543675923) (lf 1117012566838296634) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 14564384919) (lf 3342667)) (node (node (lf 120409073868947) (lf 1117024664016519264) (lf 120409073868947) (lf 120409073868947)) (lf 1581243) (lf 15101272225) (lf 3416479))) (node (node (node (lf 1335431) (lf 1116987276057215004) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 7305793433487435923464) (lf 100617059377319) (lf 100617059377319)) (lf 99740291179273090748661770) (lf 958547)) (node (node (lf 95118293049477) (lf 1117015864433705004) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 7674737344151785357360) (lf 130304007577771) (lf 130304007577771)) (lf 132505178579089) (lf 3522845)) (node (node (lf 12147925139) (lf 1117024661869035584) (lf 12147925139) (lf 12147925139)) (lf 3557187605) (lf 16711885015) (lf 3539285)) (node (node (lf 720662262378037388) (lf 134699302109192) (lf 720662262378037388) (lf 720662262378037388)) (lf 5033746499) (lf 13134604253569890156580) (lf 1035922479140667403))) (node (node (node (lf 4630814725) (lf 1117009266290098204) (lf 4630814725) (lf 4630814725)) (node (lf 3288670247) (lf 7231790286609372577804) (lf 3288670247) (lf 3288670247)) (lf 44535388921925) (lf 958549)) (node (node (lf 81605370723245044590002182) (lf 8043735278220454035508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11879702699) (lf 14295916739) (lf 3211569)) (node (node (lf 10256632915856606773254) (lf 136355146186824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 100617327796375) (lf 120410684874907) (lf 3514795)) (node (node (lf 15100813469) (lf 1103489671851704356) (lf 15100813469) (lf 15100813469)) (lf 97926681079912863791333380) (lf 7584145481) (lf 136351656763446))) (node (node (node (lf 1122439) (lf 136350716723240) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 7674584201973245181964) (lf 97318121808009) (lf 97318121808009)) (lf 130305886822541) (lf 1941725)) (node (node (lf 5435957257) (lf 1117009268034928694) (lf 5435957257) (lf 5435957257)) (lf 132504104607919) (lf 119311307530437) (lf 3522875)) (node (node (lf 10805747849) (lf 1117021364676280404) (lf 10805747849) (lf 10805747849)) (lf 94905178115550791936065562) (lf 1843415) (lf 3285391)) (node (node (lf 15235063971) (lf 936845487771353136) (lf 15235063971) (lf 15235063971)) (lf 118211393151171) (lf 129758144512202) (lf 16644137032)))) (node (node (node (node (lf 155659) (lf 136354878021734) (lf 155659) (lf 155659)) (node (lf 774711505958748292) (lf 6272586614173472079880) (lf 774711505958748292) (lf 774711505958748292)) (lf 5436416069) (lf 7584210993)) (node (node (lf 1400971) (lf 1116994973712465964) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 7969885240535582031904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1712209) (lf 3244303)) (node (node (lf 12013707411) (lf 1117019163908161594) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 118211661586583) (lf 3490125)) (node (node (lf 981886983751221386) (lf 1117021365884239974) (lf 981886983751221386) (lf 981886983751221386)) (lf 1532079) (lf 1013430876934635680) (lf 3539325))) (node (node (node (lf 1597579) (lf 1116991674103791644) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 7674737322161552801800) (lf 127005875364007) (lf 127005875364007)) (lf 120410282221763) (lf 811091)) (node (node (lf 6346382602072256233604) (lf 1117024660526858284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 7969903274725300846660) (lf 792728653582860428) (lf 792728653582860428)) (lf 1080978823360118928) (lf 3277089)) (node (node (lf 10537312389) (lf 136353132675144) (lf 10537312389) (lf 10537312389)) (lf 33538661720085) (lf 16711950553) (lf 3490135)) (node (node (lf 990879889489035404) (lf 693631316280950796) (lf 990879889489035404) (lf 990879889489035404)) (lf 15235326147) (lf 7449927719) (lf 864790093561856052))) (node (node (node (lf 13221568645) (lf 1035913683048103964) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 7969660049559096819724) (lf 26940786647049) (lf 26940786647049)) (lf 1495239061920104516) (lf 2007221)) (node (node (lf 1695889) (lf 8634058110177997701172) (lf 1695889) (lf 1695889)) (lf 1433771) (lf 14430134419) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 1117012568046256204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421737) (lf 14832853197) (lf 3506533)) (node (node (lf 12953329809) (lf 1103500666968145956) (lf 12953329809) (lf 12953329809)) (lf 954875284410613892) (lf 7584129065) (lf 102263910334522))) (node (node (node (lf 1122313) (lf 1117012565630337064) (lf 1122313) (lf 1122313)) (node (lf 96768366002312) (lf 7969876222341210996748) (lf 96768366002312) (lf 96768366002312)) (lf 8707854109071898132620) (lf 3252619)) (node (node (lf 9731940489) (lf 136351656476726) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 9003002018649834406084) (lf 3506497)) (node (node (lf 87970997764232) (lf 136353803960406) (lf 87970997764232) (lf 87970997764232)) (lf 102816283967642) (lf 1794255) (lf 3482023)) (node (node (lf 12013887651) (lf 1103496271069052996) (lf 12013887651) (lf 12013887651)) (lf 963883583311200390) (lf 129207784521898) (lf 136353670029396)))) (node (node (node (node (lf 548883) (lf 136355549110384) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7674566185375712411656) (lf 1368103) (lf 1368103)) (lf 4899512329) (lf 132507057660081)) (node (node (lf 42334217805837) (lf 981879282807144492) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 7674755351953225105444) (lf 24741897609229) (lf 24741897609229)) (lf 62128917192777) (lf 3162391)) (node (node (lf 14161207443) (lf 1117004870659440704) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 53332287348821) (lf 3244369)) (node (node (lf 15944730714125) (lf 1103472077786349576) (lf 15944730714125) (lf 15944730714125)) (lf 4362575921) (lf 7181492323) (lf 819740903416971292))) (node (node (node (lf 7158066364012550996100) (lf 837755299309240348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 936823496666382344) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 129207314800843) (lf 2007251)) (node (node (lf 7527046286980775231620) (lf 864790089333997620) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 7969930299621600002122) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728595) (lf 3260711)) (node (node (lf 14295408773) (lf 136353803845704) (lf 14295408773) (lf 14295408773)) (lf 134152566751380) (lf 1558312547387064346) (lf 3473755)) (node (node (lf 1318945) (lf 1103490769752735756) (lf 1318945) (lf 1318945)) (lf 14161633475) (lf 15503999174) (lf 136351522545716))) (node (node (node (lf 11074183301) (lf 774711501595705384) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 6272586616372495335436) (lf 2751766537) (lf 2751766537)) (lf 114912724082885) (lf 2040052)) (node (node (lf 1695919) (lf 1117019163505508404) (lf 1695919) (lf 1695919)) (lf 91880723694654925561987088) (lf 1744981) (lf 3424567)) (node (node (lf 118209782145171) (lf 1117019165116121164) (lf 118209782145171) (lf 118209782145171)) (lf 171527438237736) (lf 15101304989) (lf 3309929)) (node (node (lf 1008911880453062800) (lf 134701315375142) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 116561924366468) (lf 1621351947657871400) (lf 136351925198906))) (node (node (node (lf 9740205152082650513412) (lf 1117021361723490344) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831877675) (lf 6272613642368306118676) (lf 58827831877675) (lf 58827831877675)) (lf 5436465227) (lf 3482023)) (node (node (lf 10805715081) (lf 864793387868880954) (lf 10805715081) (lf 10805715081)) (lf 132504104607913) (lf 9003002018649834291348) (lf 3162439)) (node (node (lf 118757994446984) (lf 1117015867520712794) (lf 118757994446984) (lf 118757994446984)) (lf 4094124061) (lf 53332287299617) (lf 3506547)) (node (node (lf 55528357437477) (lf 134703328641092) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 16175177933) (lf 1035947767908483083)))) (node (node (node (node (lf 1204357) (lf 6862963500321660567580) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 7305676339897124077576) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5973286921) (lf 16174940336)) (node (node (lf 95117487743109) (lf 1117004869317263404) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068316684945203691532) (lf 7674728333653995716650) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 123709085573325) (lf 3277083)) (node (node (lf 1220629) (lf 1117015865775882304) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 123709622509781) (lf 3391829)) (node (node (lf 10478020865789331144716) (lf 1103490769484300296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12953452704) (lf 15772442819) (lf 837761898996252712))) (node (node (node (lf 4630585349) (lf 1116998271173656604) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 6051198665889813790732) (lf 22542605918217) (lf 22542605918217)) (lf 8634058124478226456714) (lf 1728691)) (node (node (lf 253963) (lf 981883680853655604) (lf 253963) (lf 253963)) (lf 7449485359) (lf 6107586627) (lf 3375405)) (node (node (lf 117110136348821) (lf 136354475016264) (lf 117110136348821) (lf 117110136348821)) (lf 3691307031) (lf 121510733373595) (lf 3375457)) (node (node (lf 10625756950164884652048) (lf 1103496267847827476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 46734412161093) (lf 127008761233574) (lf 954863185889493046))) (node (node (node (lf 73735) (lf 1116994973444030504) (lf 73735) (lf 73735)) (node (lf 335881) (lf 6272613637970259607564) (lf 335881) (lf 335881)) (lf 130306155323589) (lf 1007675)) (node (node (lf 2214731789) (lf 1116998272918487094) (lf 2214731789) (lf 2214731789)) (lf 106114751783085) (lf 12544308436063486623812) (lf 3359035)) (node (node (lf 14563860629) (lf 1117012568583127124) (lf 14563860629) (lf 14563860629)) (lf 32439015923739) (lf 8265136760400524181660) (lf 3457387)) (node (node (lf 2886000675) (lf 1103500667370799146) (lf 2886000675) (lf 2886000675)) (lf 98531217785703672605851654) (lf 13355992209000575549514) (lf 136352327884864))) (node (node (node (lf 756683911430455428) (lf 8043591158634331406380) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204227498147) (lf 7969876227838769135638) (lf 129204227498147) (lf 129204227498147)) (lf 7449731147) (lf 3260681)) (node (node (lf 14027071633) (lf 1117004870256787514) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497320616) (lf 12617969311018801217558) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 1117024663613866074) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 4094074925) (lf 1585320401054597152) (lf 3187075)) (node (node (lf 95119098552483) (lf 134703462858822) (lf 95119098552483) (lf 95119098552483)) (lf 40136939708425) (lf 62129856929895) (lf 136354475368544))))) (node (node (node (node (node (lf 155653) (lf 1080990361923141643) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 7305586267904576503816) (lf 99517145063557) (lf 99517145063557)) (lf 48933166964745) (lf 13503521126143398363182)) (node (node (lf 614411) (lf 1116992774689177644) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 7305793446681575456800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13893198023) (lf 3244301)) (node (node (lf 1812127763) (lf 1117015865373229114) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 119311441649815) (lf 3375437)) (node (node (lf 837755303000948874) (lf 136354877718628) (lf 837755303000948874) (lf 837755303000948874)) (lf 1581239) (lf 15101206689) (lf 3441021))) (node (node (node (lf 1597575) (lf 7084360458003596869660) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 7674728314962298044424) (lf 127005338443943) (lf 127005338443943)) (lf 99740291233317385788735498) (lf 974947)) (node (node (lf 112710479093893) (lf 136350985388076) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 7674737355146901635140) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353681) (lf 3178785)) (node (node (lf 14295408787) (lf 1008918473160097864) (lf 14295408787) (lf 14295408787)) (lf 4094074917) (lf 136904298930389) (lf 3359063)) (node (node (lf 990879889489084564) (lf 666609718516678668) (lf 990879889489084564) (lf 990879889489084564)) (lf 13356277955) (lf 1892455) (lf 136350985674796))) (node (node (node (lf 9463472261) (lf 1117010365801742364) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 7305577262904345001996) (lf 2751782921) (lf 2751782921)) (lf 44535388921869) (lf 958517)) (node (node (lf 1187979) (lf 1117009267900710964) (lf 1187979) (lf 1187979)) (lf 11879702695) (lf 14295916691) (lf 3244337)) (node (node (lf 10256777031044682629126) (lf 136355548889160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282290327) (lf 990912328639266970) (lf 3375461)) (node (node (lf 106113677893777) (lf 1103490771363348516) (lf 106113677893777) (lf 106113677893777)) (lf 117111747289283) (lf 7584145449) (lf 136351656796214))) (node (node (node (lf 1237127) (lf 1117004869048827944) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 7969732107153134878732) (lf 792726454291169416) (lf 792726454291169416)) (lf 8707854109071898132676) (lf 16376496348)) (node (node (lf 3288604689) (lf 1117010367546572854) (lf 3288604689) (lf 3288604689)) (lf 106114751766697) (lf 117112149942421) (lf 3350935)) (node (node (lf 14563942549) (lf 1117024663211212884) (lf 14563942549) (lf 14563942549)) (lf 12550824107) (lf 1843407) (lf 3309935)) (node (node (lf 11476983971) (lf 1103500667773452336) (lf 11476983971) (lf 11476983971)) (lf 127007486173379) (lf 129758144512170) (lf 1035940071326973963)))) (node (node (node (node (lf 286731) (lf 136355146424426) (lf 286731) (lf 286731)) (node (lf 810740302977712260) (lf 6493947543058389352456) (lf 810740302977712260) (lf 810740302977712260)) (lf 44535120437257) (lf 62129856716849)) (node (node (lf 1663115) (lf 864785691287486508) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 7969930276531855818784) (lf 1417261) (lf 1417261)) (lf 53331750395977) (lf 3260687)) (node (node (lf 14161191059) (lf 1117021362931449914) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14430036119) (lf 3539277)) (node (node (lf 1286173) (lf 1117024664419172454) (lf 1286173) (lf 1286173)) (lf 1499311) (lf 1859683) (lf 3383707))) (node (node (node (lf 1335443) (lf 1116992773615435804) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 7969885227341442498568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 129206375243971) (lf 679987)) (node (node (lf 7526974222789667537028) (lf 1116992775226048564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 7969930296323065118788) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8855446076609906966672) (lf 3195173)) (node (node (lf 12147990677) (lf 116554944118856) (lf 12147990677) (lf 12147990677)) (lf 93091568025196665124454420) (lf 1117015867454570708) (lf 3359067)) (node (node (lf 2214846491) (lf 1103472078054785036) (lf 2214846491) (lf 2214846491)) (lf 13624729795) (lf 6912794663) (lf 98965106786356))) (node (node (node (lf 10000375941) (lf 136349911646236) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 666609718046916620) (lf 3288670245) (lf 3288670245)) (lf 1495239061920104460) (lf 7986798679)) (node (node (lf 1433739) (lf 1117012566435643444) (lf 1433739) (lf 1433739)) (lf 1433767) (lf 14698569923) (lf 3473717)) (node (node (lf 12282159251) (lf 1008918473428697164) (lf 12282159251) (lf 12282159251)) (lf 4362526761) (lf 14832853149) (lf 3539301)) (node (node (lf 15100813457) (lf 1103489671985922086) (lf 15100813457) (lf 15100813457)) (lf 112163408068740) (lf 6778593321) (lf 1035930175722176523))) (node (node (node (lf 9740061023700435124228) (lf 1117015864165269544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768365985928) (lf 7674737324360576057356) (lf 96768365985928) (lf 96768365985928)) (lf 8707854107422429315212) (lf 3293443)) (node (node (lf 10805715085) (lf 1117019163639726134) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 9003002018649834406036) (lf 3522881)) (node (node (lf 972865490509791368) (lf 1117019165787209814) (lf 972865490509791368) (lf 972865490509791368)) (lf 4362575931) (lf 1761487) (lf 3359091)) (node (node (lf 15235113123) (lf 936856482887630916) (lf 15235113123) (lf 15235113123)) (lf 1035941177349128326) (lf 16175177963) (lf 136353670062164)))) (node (node (node (node (lf 548899) (lf 8043537106642709839900) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 6494001586253917896712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5973352521) (lf 16175169744)) (node (node (lf 80999653353768227677749252) (lf 94564711465004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7674728331454972461094) (lf 26941055082509) (lf 26941055082509)) (lf 101553310987325458780586000) (lf 3227927)) (node (node (lf 12013756563) (lf 1117009268706017344) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 48934106603593) (lf 3293521)) (node (node (lf 18143888187405) (lf 1103475376321282056) (lf 18143888187405) (lf 18143888187405)) (lf 4362477601) (lf 15772475619) (lf 837755301926486044))) (node (node (node (lf 1089541) (lf 1116994972638724124) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 5534689831825006821388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 129207314768067) (lf 2007219)) (node (node (lf 253969) (lf 8043645206227906461748) (lf 253969) (lf 253969)) (lf 1433647) (lf 5839167571) (lf 3309863)) (node (node (lf 14295670933) (lf 1053962166686400584) (lf 14295670933) (lf 14295670933)) (lf 1098977826827436180) (lf 1558312547386998810) (lf 3490139)) (node (node (lf 35736342749213) (lf 1103496267310956556) (lf 35736342749213) (lf 35736342749213)) (lf 15235375299) (lf 15503999142) (lf 136351522578484))) (node (node (node (lf 13221666949) (lf 1116987276862521384) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 7231817308207136849932) (lf 3288670217) (lf 3288670217)) (lf 121510062301387) (lf 16712106200)) (node (node (lf 927837190414745734) (lf 1117021362528796724) (lf 927837190414745734) (lf 927837190414745734)) (lf 91882494582086001678942224) (lf 48933972369429) (lf 3211577)) (node (node (lf 963870385950048390) (lf 1117021364139409484) (lf 963870385950048390) (lf 963870385950048390)) (lf 171528109342760) (lf 14832804045) (lf 3342697)) (node (node (lf 1335331) (lf 1103489672254357546) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 1621357445350228008) (lf 136351925231674))) (node (node (node (lf 9740205152083120300038) (lf 1117024660258422824) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 7674755343157132083220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465223) (lf 3383707)) (node (node (lf 11879456905) (lf 864793389747929146) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 1761367) (lf 3211591)) (node (node (lf 118757994430600) (lf 136354072395866) (lf 118757994430600) (lf 118757994430600)) (lf 4362575925) (lf 193520556769360) (lf 3539315)) (node (node (lf 55528894308389) (lf 1103496271203270726) (lf 55528894308389) (lf 55528894308389)) (lf 44535120453701) (lf 16175177901) (lf 136354072682586)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 7231916385199915925512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1663051) (lf 132506990543024)) (node (node (lf 95118293082253) (lf 1117009267363840044) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316686594672459788) (lf 7969876238833885413418) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 132505178595533) (lf 3375389)) (node (node (lf 46731190509587) (lf 136352327565376) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 136903762043093) (lf 3424597)) (node (node (lf 10478020867438799912972) (lf 1103492968507588616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1597507) (lf 15772442787) (lf 136350717272104))) (node (node (node (lf 1409392645) (lf 85768618442780) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 6124985642184786214924) (lf 2751782949) (lf 2751782949)) (lf 8634058123378647646346) (lf 134155586912434)) (node (node (lf 385055) (lf 98962757976116) (lf 385055) (lf 385055)) (lf 3154468903) (lf 6107586579) (lf 3457325)) (node (node (lf 117110136283269) (lf 128649974808648) (lf 117110136283269) (lf 117110136283269)) (lf 11437512780695877238806) (lf 14698569931) (lf 3408225)) (node (node (lf 10625756967207516225552) (lf 1103489670912180246) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 55530505183301) (lf 7584145509) (lf 963870385144250422))) (node (node (node (lf 188423) (lf 8043645199630836695080) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 7231844329804901122060) (lf 97318121824421) (lf 97318121824421)) (lf 114912724033677) (lf 208915397509180)) (node (node (lf 3288473613) (lf 981884780365283382) (lf 3288473613) (lf 3288473613)) (lf 132503030849709) (lf 12544308436063486623764) (lf 3440955)) (node (node (lf 10805764233) (lf 1117015867118059604) (lf 10805764233) (lf 10805764233)) (lf 11585104750433446281258) (lf 15101288663) (lf 3506539)) (node (node (lf 11208532131) (lf 1103489672657010736) (lf 11208532131) (lf 11208532131)) (lf 98531217821732469624815622) (lf 13355992209000575549482) (lf 126452897726536))) (node (node (node (lf 1138699) (lf 8486313016404165951532) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 7674737329858134196246) (lf 129205167038635) (lf 129205167038635)) (lf 7449731143) (lf 3293449)) (node (node (lf 14027202705) (lf 1117009268303364154) (lf 14027202705) (lf 14027202705)) (lf 8855234388183685070992) (lf 12618104419557713788950) (lf 3342663)) (node (node (lf 102814874558611) (lf 136354475049056) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 1585320401054597152) (lf 3219847)) (node (node (lf 99517145063587) (lf 134704133947472) (lf 99517145063587) (lf 99517145063587)) (lf 48933703852103) (lf 13503521126143666995278) (lf 126450683117579))))) (node (node (node (node (node (lf 286725) (lf 136354877988966) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 7674521149379438624776) (lf 99517413499013) (lf 99517413499013)) (lf 4899528713) (lf 1974385)) (node (node (lf 1155211) (lf 7084387488397454164012) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 7674728328156437577760) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1695947) (lf 3162383)) (node (node (lf 10134659219) (lf 1053944574500438074) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 14430134471) (lf 3440973)) (node (node (lf 981870491076804746) (lf 136355146186852) (lf 981870491076804746) (lf 981870491076804746)) (lf 1581231) (lf 123709890961617) (lf 3473789))) (node (node (node (lf 1204363) (lf 810733699665920028) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 7969876220142187741192) (lf 127005875314855) (lf 127005875314855)) (lf 113813212455107) (lf 1007715)) (node (node (lf 112711552835717) (lf 1117019162968637484) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 7969885260326791331908) (lf 130304007577741) (lf 130304007577741)) (lf 1080987069898670284) (lf 3211553)) (node (node (lf 99516339626131) (lf 112156897542216) (lf 99516339626131) (lf 99516339626131)) (lf 4094074901) (lf 15101272277) (lf 3408215)) (node (node (lf 990879889489084556) (lf 1103463281961631756) (lf 990879889489084556) (lf 990879889489084556)) (lf 13624713411) (lf 7986864231) (lf 136350985707564))) (node (node (node (lf 10000343173) (lf 1117012564825030684) (lf 10000343173) (lf 10000343173)) (node (lf 335911) (lf 7453151215494289850380) (lf 335911) (lf 335911)) (lf 42336231399437) (lf 2040053)) (node (node (lf 1187975) (lf 8043744285419708792884) (lf 1187975) (lf 1187975)) (lf 1450159) (lf 14698602707) (lf 3309873)) (node (node (lf 10256777044238822162438) (lf 1117009269511323724) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 100617260679318) (lf 15101305051) (lf 3424613)) (node (node (lf 123705863938193) (lf 1103496268921569316) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 6912811049) (lf 918836587893719098))) (node (node (node (lf 1368199) (lf 1117009267095404584) (lf 1368199) (lf 1368199)) (node (lf 96768366002340) (lf 7453250294686092181516) (lf 96768366002340) (lf 96768366002340)) (lf 8117504253868195217548) (lf 3162371)) (node (node (lf 5436088337) (lf 1117012566569861174) (lf 5436088337) (lf 5436088337)) (lf 97318390276241) (lf 119311307415701) (lf 3375425)) (node (node (lf 14563844233) (lf 1117012568717344854) (lf 14563844233) (lf 14563844233)) (lf 12550824091) (lf 14698602703) (lf 3342703)) (node (node (lf 12013854883) (lf 1103490773510832196) (lf 12013854883) (lf 12013854883)) (lf 127008023044291) (lf 129758144315562) (lf 136353133191244)))) (node (node (node (node (lf 548875) (lf 136355146457194) (lf 548875) (lf 548875)) (node (lf 810742502000967812) (lf 7231844327605877866504) (lf 810742502000967812) (lf 810742502000967812)) (lf 5973286981) (lf 7583965233)) (node (node (lf 1155085) (lf 1116998272247398444) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7231871364596804927524) (lf 26941055131685) (lf 26941055131685)) (lf 62127843418185) (lf 3293455)) (node (node (lf 10403111059) (lf 1117024661466382394) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 972895731106496662) (lf 3178833)) (node (node (lf 18143888236565) (lf 1117024664687607914) (lf 18143888236565) (lf 18143888236565)) (lf 105565600006318) (lf 6913040483) (lf 100064886702087))) (node (node (node (lf 1597587) (lf 7084387479601361141788) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 891787500392595464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 129207314784459) (lf 111830139851395718072385586)) (node (node (lf 7527046280383705464964) (lf 837768491569725492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 972885279034245188) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1080987069898670224) (lf 3162407)) (node (node (lf 14295474325) (lf 136353669611592) (lf 14295474325) (lf 14295474325)) (lf 99517816152213) (lf 1794139) (lf 3391835)) (node (node (lf 2214846487) (lf 792710508485935116) (lf 2214846487) (lf 2214846487)) (lf 14161600707) (lf 61029808136231) (lf 954862086109429812))) (node (node (node (lf 11074117765) (lf 1117019161894895644) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 5682272791614206427148) (lf 2751766537) (lf 2751766537)) (lf 1495237412451287052) (lf 7986798647)) (node (node (lf 1695883) (lf 1117015864970575924) (lf 1695883) (lf 1695883)) (lf 1450033) (lf 14698569875) (lf 3506485)) (node (node (lf 14429642899) (lf 1117015866581188684) (lf 14429642899) (lf 14429642899)) (lf 4362510377) (lf 15101305045) (lf 3178857)) (node (node (lf 15101075617) (lf 1103490771497566246) (lf 15101075617) (lf 15101075617)) (lf 116561454579844) (lf 7583899689) (lf 1053944576715079738))) (node (node (node (lf 9740205138888510980100) (lf 136350716952616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 7674755338759085572108) (lf 1400875) (lf 1400875)) (lf 8707854109071898083468) (lf 3318163)) (node (node (lf 11879456909) (lf 1117021362663014454) (lf 11879456909) (lf 11879456909)) (lf 132503030833297) (lf 9002984002601856041108) (lf 3547567)) (node (node (lf 118757994446996) (lf 1117021364810498134) (lf 118757994446996) (lf 118757994446996)) (lf 4094124085) (lf 123159933796558) (lf 3391859)) (node (node (lf 1351717) (lf 1103500669115629636) (lf 1351717) (lf 1351717)) (lf 1035945575395639430) (lf 15906726093) (lf 136353804247126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985077033926684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7305658325498614562824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48933703852041) (lf 16175169712)) (node (node (lf 81000833945388945089052676) (lf 1035922479140896812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508964) (lf 7969876236634862157862) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 101553901283135817486237712) (lf 3277079)) (node (node (lf 14161240211) (lf 1117010368217661504) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 53332287348809) (lf 3342673)) (node (node (lf 10478020867438799962132) (lf 1103478674856214536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1441187618913386528) (lf 15504007363) (lf 1035913683047514123))) (node (node (node (lf 872488965) (lf 864776895194464284) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 5682263784414951669772) (lf 1384489) (lf 1384489)) (lf 8043708269824413548682) (lf 1859795)) (node (node (lf 385041) (lf 1116998272784269364) (lf 385041) (lf 385041)) (lf 3288719403) (lf 6107603027) (lf 3326247)) (node (node (lf 99516339626117) (lf 136354072313928) (lf 99516339626117) (lf 99516339626117)) (lf 134152566636692) (lf 12765696388194831515674) (lf 3539291)) (node (node (lf 53330676293661) (lf 936825696562053132) (lf 53330676293661) (lf 53330676293661)) (lf 8338874188302428700867) (lf 127008761233574) (lf 837769595577647158))) (node (node (node (lf 13221798021) (lf 1116991674909098024) (lf 13221798021) (lf 13221798021)) (node (lf 401449) (lf 7453178237092054122508) (lf 401449) (lf 401449)) (lf 114912724082829) (lf 1007723)) (node (node (lf 1187857) (lf 1117024661063729204) (lf 1187857) (lf 1187857)) (lf 91882494649641645491159056) (lf 46734814781461) (lf 3277113)) (node (node (lf 10805764245) (lf 1117024662674341964) (lf 10805764245) (lf 10805764245)) (lf 171528109326376) (lf 14832803997) (lf 3359083)) (node (node (lf 2617548835) (lf 1103490771766001706) (lf 2617548835) (lf 2617548835)) (lf 56630687899719) (lf 1925227) (lf 1035933474257109003))) (node (node (node (lf 11342520453) (lf 7084360466799689891884) (lf 11342520453) (lf 11342520453)) (node (lf 129204361732267) (lf 7231862349700968775702) (lf 129204361732267) (lf 129204361732267)) (lf 7449747535) (lf 3178761)) (node (node (lf 14026940553) (lf 1116998273186922554) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 48934106488855) (lf 3227975)) (node (node (lf 1269787) (lf 1117019166055645274) (lf 1269787) (lf 1269787)) (lf 4362575917) (lf 193520556769312) (lf 3252619)) (node (node (lf 55528894341157) (lf 1103500669249847366) (lf 55528894341157) (lf 55528894341157)) (lf 48933166964805) (lf 15906480301) (lf 136354072715354)))) (node (node (node (node (lf 1597573) (lf 774704902646890524) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 7305703361494888349704) (lf 100616656707747) (lf 100616656707747)) (lf 58829979623499) (lf 974965)) (node (node (lf 112710479126669) (lf 1117010366875484204) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 7305793455477668479024) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353741) (lf 3473693)) (node (node (lf 46732801187861) (lf 1117019164310814784) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 14564384981) (lf 3473749)) (node (node (lf 88521223348365) (lf 1103496267042521096) (lf 88521223348365) (lf 88521223348365)) (lf 4765294659) (lf 1053968771877191842) (lf 810742499986800684))) (node (node (node (lf 2483134469) (lf 136349911416860) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 6272559594774731063308) (lf 3288670247) (lf 3288670247)) (lf 8634058124478159274122) (lf 2007157)) (node (node (lf 647199) (lf 136351522029620) (lf 647199) (lf 647199)) (lf 7449468971) (lf 14430150867) (lf 3522861)) (node (node (lf 7822230220957683957892) (lf 16643817544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388647) (lf 14698569883) (lf 3440993)) (node (node (lf 10805813393) (lf 765696606900404250) (lf 10805813393) (lf 10805813393)) (lf 55531042054213) (lf 6913040457) (lf 981884783653765174))) (node (node (node (lf 319495) (lf 1116998271978962984) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 7674566187574735667212) (lf 92919941079177) (lf 92919941079177)) (lf 121510062301325) (lf 2007277)) (node (node (lf 2214731785) (lf 136351656247350) (lf 2214731785) (lf 2214731785)) (lf 106114751783081) (lf 12544308434414017740820) (lf 3473723)) (node (node (lf 14563942551) (lf 136353669742676) (lf 14563942551) (lf 14563942551)) (lf 11585104750433446281242) (lf 1843419) (lf 3162479)) (node (node (lf 11476967587) (lf 1103490772168654896) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768226848774) (lf 13355992207350703931434) (lf 126450682888203))) (node (node (node (lf 106507) (lf 8855247897879028072492) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 6272613645666841002010) (lf 129204361715875) (lf 129204361715875)) (lf 14027448523) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 1117010367815008314) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 119311441748167) (lf 3162443)) (node (node (lf 120407060603027) (lf 1117019166458298464) (lf 120407060603027) (lf 120407060603027)) (lf 4094009373) (lf 15101305041) (lf 3375485)) (node (node (lf 99517413499043) (lf 134704670818392) (lf 99517413499043) (lf 99517413499043)) (lf 5436416071) (lf 13503521126143666995246) (lf 16644104292))))) (node (node (node (node (node (lf 548869) (lf 136354877718539) (lf 548869) (lf 548869)) (node (lf 810742502202319010) (lf 5903651732698609958920) (lf 810742502202319010) (lf 810742502202319010)) (lf 48933703852101) (lf 7584211025)) (node (node (lf 1269899) (lf 837764093523214380) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 7674737335355692335136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1695943) (lf 3211535)) (node (node (lf 10403094675) (lf 136351924912186) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14430134423) (lf 3457357)) (node (node (lf 8043618171440365453450) (lf 136355548889188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1532087) (lf 123709622460577) (lf 3506557))) (node (node (node (lf 1335435) (lf 8486313007608072929308) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 7453376393276635529224) (lf 127005875298467) (lf 127005875298467)) (lf 129206509478091) (lf 1007699)) (node (node (lf 112711552966797) (lf 1117021361991925804) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 7674755369545411149892) (lf 130303739076749) (lf 130303739076749)) (lf 1008921229322190992) (lf 3244321)) (node (node (lf 117110136283283) (lf 1080976068271767624) (lf 117110136283283) (lf 117110136283283)) (lf 3557072917) (lf 16711885013) (lf 3424599)) (node (node (lf 990878240020267148) (lf 666609718919331852) (lf 990878240020267148) (lf 990878240020267148)) (lf 14161584323) (lf 7449927751) (lf 837768496066019380))) (node (node (node (lf 11074084997) (lf 1117015863359963164) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 7674512144379207122956) (lf 2751782921) (lf 2751782921)) (lf 44535388872717) (lf 2007253)) (node (node (lf 1433745) (lf 1117010367412355124) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 14430134467) (lf 3375413)) (node (node (lf 10256777044239291965446) (lf 1117010369022967884) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 4362526773) (lf 14832853205) (lf 3457381)) (node (node (lf 123708011454621) (lf 936838890701586468) (lf 123708011454621) (lf 123708011454621)) (lf 116561924366530) (lf 7584129097) (lf 1008908580441292858))) (node (node (node (lf 1630343) (lf 1117010366607048744) (lf 1630343) (lf 1630343)) (node (lf 92919873962120) (lf 7674728317161321299980) (lf 92919873962120) (lf 92919873962120)) (lf 8707800064226900869260) (lf 3187075)) (node (node (lf 5436219409) (lf 1117015865104793654) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 121510330671253) (lf 3408193)) (node (node (lf 14563942537) (lf 1117015867252277334) (lf 14563942537) (lf 14563942537)) (lf 12550758555) (lf 1794263) (lf 3457393)) (node (node (lf 15235080355) (lf 1103492972534120516) (lf 15235080355) (lf 15235080355)) (lf 127008023109831) (lf 1062978719843958954) (lf 1035944469373550603)))) (node (node (node (node (lf 286739) (lf 136355549077616) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 7305631303900850290696) (lf 810742502202318980) (lf 810742502202318980)) (lf 48933166948361) (lf 1657386792661942320)) (node (node (lf 24740957921293) (lf 963864884029227052) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 7674728330355460833316) (lf 26941055131661) (lf 26941055131661)) (lf 62128917192781) (lf 3326223)) (node (node (lf 12013723795) (lf 136352327336000) (lf 12013723795) (lf 12013723795)) (lf 12148170915) (lf 1777753) (lf 3211601)) (node (node (lf 18143888236557) (lf 1103458883646619656) (lf 18143888236557) (lf 18143888236557)) (lf 1581121) (lf 7181475939) (lf 126452897726475))) (node (node (node (lf 1597603) (lf 837755297430192156) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 7969930263337716285448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 129206509461699) (lf 2007267)) (node (node (lf 7527046286980976582794) (lf 1116994974249336884) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 7969930297422576746566) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1080987069898653840) (lf 3227943)) (node (node (lf 12147925125) (lf 117654455763016) (lf 12147925125) (lf 12147925125)) (lf 134152566751396) (lf 1558312547387064394) (lf 3440987)) (node (node (lf 2080595991) (lf 1103489670241091596) (lf 2080595991) (lf 2080595991)) (lf 15235342531) (lf 127008828350631) (lf 1035926877187244043))) (node (node (node (lf 13221601413) (lf 1117024659453116444) (lf 13221601413) (lf 13221601413)) (node (lf 335909) (lf 6125012663782550487052) (lf 335909) (lf 335909)) (lf 1495239061920055308) (lf 7986667575)) (node (node (lf 1695879) (lf 136351522258996) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 8043744303020015894674) (lf 3522869)) (node (node (lf 14429905047) (lf 136353132871756) (lf 14429905047) (lf 14429905047)) (lf 171528109342772) (lf 15101305037) (lf 3228009)) (node (node (lf 123708011454609) (lf 1103496269055787046) (lf 123708011454609) (lf 123708011454609)) (lf 954875284410613892) (lf 13282160192310947151912) (lf 1080966174479351866))) (node (node (node (lf 79791760605864921497911300) (lf 1117019162700202024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 6272586620770541846548) (lf 32438613270563) (lf 32438613270563)) (lf 1695823) (lf 3416479)) (node (node (lf 14026940557) (lf 1117024661197946934) (lf 14026940557) (lf 14026940557)) (lf 106114751733905) (lf 9003002017000365523092) (lf 3227973)) (node (node (lf 118757323341960) (lf 1117024663345430614) (lf 118757323341960) (lf 118757323341960)) (lf 4094124077) (lf 1843297) (lf 3424627)) (node (node (lf 29140078370853) (lf 972885279906660420) (lf 29140078370853) (lf 29140078370853)) (lf 1035945575865442438) (lf 15906726061) (lf 136353804279894)))) (node (node (node (node (lf 1138821) (lf 6641602571436743295004) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 7674593206973476683784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436416009) (lf 132506990543024)) (node (node (lf 81000834017446539126980612) (lf 136350985158700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672508940) (lf 7305793452179133595690) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 101553901350691461298454544) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 1117012567240949824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 53332287332425) (lf 3375445)) (node (node (lf 10478020867438799962124) (lf 1103489669972656136) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12953460897) (lf 15504007331) (lf 136349911965724))) (node (node (node (lf 2483101701) (lf 864776897073512476) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 5903624713299868942348) (lf 2751782949) (lf 2751782949)) (lf 8634004080183119200394) (lf 1859763)) (node (node (lf 647185) (lf 963869282075738164) (lf 647185) (lf 647185)) (lf 3288719399) (lf 6107619411) (lf 3162411)) (node (node (lf 117108525670533) (lf 123152013983816) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 14832853147) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 1103489670777962516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1613893) (lf 15503769766) (lf 100064618414134))) (node (node (node (lf 7231862348606289805445) (lf 1116992774420742184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 7674539165976971395084) (lf 3288670217) (lf 3288670217)) (lf 121509793849541) (lf 1007707)) (node (node (lf 1140957193) (lf 1116994974383554614) (lf 1140957193) (lf 1140957193)) (lf 97318524526761) (lf 48933972254741) (lf 3309881)) (node (node (lf 10134659209) (lf 1117010369559838804) (lf 10134659209) (lf 10134659209)) (lf 1531963) (lf 14832738461) (lf 3441003)) (node (node (lf 2885984291) (lf 909820591069544490) (lf 2885984291) (lf 2885984291)) (lf 98530627489893313900199942) (lf 61030076604459) (lf 136352327852096))) (node (node (node (lf 11342585993) (lf 810742495758942252) (lf 11342585993) (lf 11342585993)) (node (lf 102815948431523) (lf 7674728322658879438870) (lf 102815948431523) (lf 102815948431523)) (lf 5302214727) (lf 3227913)) (node (node (lf 11879587985) (lf 136351924682810) (lf 11879587985) (lf 11879587985)) (lf 7084346957107568115856) (lf 12618104419557713788998) (lf 3260743)) (node (node (lf 50031738724379) (lf 1117021365078933594) (lf 50031738724379) (lf 50031738724379)) (lf 4362575901) (lf 193520556703776) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 972886379418288198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4899528773) (lf 1080994218401956012) (lf 1035951066443415563)))) (node (node (node (node (lf 1204359) (lf 8486276978811053899804) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 7674638242969750470664) (lf 127004935774371) (lf 127004935774371)) (lf 99739700883462732043010058) (lf 958563)) (node (node (lf 112711552868493) (lf 1117012565898772524) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 7674728336952530599984) (lf 97318390292621) (lf 97318390292621)) (lf 123709085556881) (lf 3490077)) (node (node (lf 10537312403) (lf 1117021363334103104) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 15101272279) (lf 3490133)) (node (node (lf 121506572181645) (lf 1103500665089097736) (lf 121506572181645) (lf 121506572181645)) (lf 5033730115) (lf 6778560549) (lf 819749699509993516))) (node (node (node (lf 4630683653) (lf 1117004868243521564) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 6493920523659648335884) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 958565)) (node (node (lf 647215) (lf 1117004869854134324) (lf 647215) (lf 647215)) (lf 7449468967) (lf 14698586323) (lf 3178801)) (node (node (lf 1237015) (lf 136354877718600) (lf 1237015) (lf 1237015)) (lf 12282388631) (lf 14698504347) (lf 3490145)) (node (node (lf 12953329821) (lf 1103489671583268896) (lf 12953329821) (lf 12953329821)) (lf 55531042086981) (lf 6913040425) (lf 1008906381418037302))) (node (node (node (lf 581639) (lf 92365688209448) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 7231862344203410636812) (lf 97318121824393) (lf 97318121824393)) (lf 130306155323533) (lf 2007261)) (node (node (lf 3288473609) (lf 1117004869988352054) (lf 3288473609) (lf 3288473609)) (lf 132503030849705) (lf 12544308436063486509076) (lf 3506491)) (node (node (lf 14563860617) (lf 1117019165652992084) (lf 14563860617) (lf 14563860617)) (lf 11585104750433446215706) (lf 15101255887) (lf 3244399)) (node (node (lf 12013838499) (lf 1103496269726875696) (lf 12013838499) (lf 12013838499)) (lf 98531217821735768159698950) (lf 129207851638955) (lf 16644104264))) (node (node (node (lf 221195) (lf 1116991675177533484) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 7231844337501482516506) (lf 129205167022243) (lf 129205167022243)) (lf 14027448519) (lf 3178765)) (node (node (lf 1204243) (lf 8634058113476532584506) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 14564384967) (lf 3195211)) (node (node (lf 120409073885339) (lf 1117021365481586784) (lf 120409073885339) (lf 120409073885339)) (lf 12953542839) (lf 15101272273) (lf 3391869)) (node (node (lf 99517413531813) (lf 5460866824533992112136) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453641) (lf 110620845065368920025317422) (lf 16644137060))))))
set_option maxRecDepth 524288 in
private def p26681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1745a74b618206016c5b0476780ca1d9a5c2c65717092c360448b0c961f02245874ad580ce2b5256dc0f515b52ba607c8ae8886b022c21a40b1810a02c2056c08501590cce3248332845701941154437811610da21dc08b087508ce0328232845f0194117422d80ca08b2118c06504610a26044828885030224140428381120a0a142c08905092b260448ac8850f022414344eb8c8e13aa1f5c06707d5054e03181528157021405540af810a02ba278c64709e113b632384ec89d3191c27444ef8c8e13ba198c64906610cd63248334957b021c55e4185810e06120c1c0870305061e043818687db019c1f643ef80ce0fba1f4c06707d12bfe3248afe95ef0eac57b4ab780ca2ada5d7c55703451a9e353806a975b16640184b758bda198a35dc7690d752bc62c18af096bb00bc10643f180ce0fc25adc23f16b51c0619c800e8d0b1b8c380414181c6020c5ba857116ba1a12080c10102812eae0438b62975300b400c83cc80f3018403c4ae7808e2b9a5d3c1db04111a2e24385b881831a2c0604b7588e22dd25d2c0fb174711fc0694b6381f61a4e24080d28d13016406080590d0a1a243bc87750cea1a4c5b1806a9743182c24a4b9f81de06a25cec0d301da03dc0d44b9b8de219d2039c05900e52d9e5b380c0969f0aec5a74b9981f62e5a379c6f30dff1dec37f4b9781120b040694439811610e25cac2ed01a52e4e02c8b9296db03045b681428deb030434286890ef21dd433a86f5172701b400383d6887b022c21e4b9180ca0b0c0694b8f806a025a5c3c0df08ee2e1a5c5c47100b20e845c54b8d80b22e2e1ff83d88d1f1a3c0604b8980b2050a5c3c25716e71014334c0590cd12d4634280c08f032d4410a476d8f021db43164b5b81be003a359c6770d85003e02c8b730e6e1acc109800f000a2d6a5b9c0590cf61a5c5b94b6796ce0862377c7750ddd1bee37186fa8d0f1a1c06046a78d4e06da341c6770d052e1625b85308e5b01943964273810209ca054c08501da0a8c0544b83839a16223b3c2c304551cb616187668e331e04396468d8d1a0302372c7810e311b6637286d89703127430b4b7f837e06a25bec35d0ce719cc36c46ad81d21ab235bc7790d6d1abe3ba86ae8d4f1a9c33bc7750ced2dee02d80c116da05225bac0e701812dae3c586d88d031dec3404b4d969a0b4a565c62d0cb62b2c3b547838f06196a054c04d01512d9e5b586ae9093071c1cc482780ba2dd240fc0db05260b4a356c085008602a2336c81f104e07d442446678d5a1acc333866d0cea1be45b34b798d120302334c0c10d0a1a2433386690cea1bd45b3cb6700dd2dde3ba86f496eb076410a4b6980b62da25b9c06b00060502360c6810ef61b025b8c08b08fa034a5b4cb6901812dbe3ba869296db1a4c5b5c7750d112da63458b0102811b1633686c496cf001c1ec46918ef21a425a5c06b01822d2c33a46998ec21a625b2c1bf07312d8e11a822b066e05025b0c1af02812d7e3bc86ac8de31de43784b5d8cce1a8c0dc46958d2a1d843584b5b828201ac5acc6910ef219d2107c089041d2bd60458af496af016c0a04b558cda1aca5a9c0e5036d2d4635980c10cda1a32107c2c90509081e103801b041d06260438188969f07641094189821a06225a6c0c10d7e2d2e3bc868496930194165876783b608aa338c6710ecd2b660248ad88ca7021c0c4451b839a0e620f3c6470a36194a0f2c1e503ce18ea589c55716252d1e2938aea968b191c3314b43829e0d125a0c09d08d92cfe0bb8194967b04ac594c64916512cee07c81d08ce719cc3bec77d0cb52ce65998572966f192c1ea84f696530c2c198477f8cb615dc594877e966b15d4599c73b0cdf19bc3bf865a96632be401846e58ce61b92597c12b0c8a0c341984b2d8ae62cae38c8b298f021cea57dc647097a14742aa812d09d51b2632d8afb0d912c9e323830d02660cc2592c5490cc514862908aea8edf1dbc3164b238942185a38dc7770e352c86089863a8ca319143284b1f8e661d0436f4b1d8e2e1cae3c5872a963714c4316872f0eee1dba58cc4f70e2e1c8e3c58722962f1ddc36442e185ea0b840694b158aae02740e281a49627070c04e81a4962318bc5694b0f85920a02586c2c7050512be2f68549085a118a252c4a5019212ba585c6410a2612cc26c41df83be07741b44b0986d202240ee82c905052b8e1d58ae29517022c24183ab08790cbe324832e95132c2454483fd15152c262098401150d2c1e5838a2f07fa28aa583c413080228a2582c2d30d5a1de435f4b03819214342b64b018ec21a5257fc30d065d033e06680cf00612bf632d874515f71ddc3c14af983be078431d4af780ce120c1f44af5890a10f2579c54f08d12bc6240856c95df153c2364aed8bea198a575c6450ca52ba62c1848109592b9e03080f304c201e2572c12103fa00c2571c08b090610d2570c57d0cc52b5e04583a515ad2b7e23f8add80ce0e8c1f54adb88fe12b256cc06101ea01e256bc45108fa10d256ac47f07d12b4e2ab866295a3195c20e8acf8a5e2b3632d872b15971e2c3be4ac983c60a02563c65b0d761da43c24ac58a9e198a561c22506892b0632b841d0a692afe085811503452af608a818495771304261803095731964184836b06b52ade0f182c704652ad632b84b70a5d2ace24684911299) (q (ReplayFast.packedGroup 6 0x18cc33147358e7615ca34ec71b09b518f617883988afb1a8432d453383fe2fda1afc13709dd01f63f8807d06be1ebc1af85330e621d643fd8c43189620021afc07d0a661cc43ac835f189d01f629987310e0e1a743fb808300fa153c2a687e30fce30e4226435f8a6615f440186570e6618f41af85ef0f4118f6331863d0ee50d7e29987350dc21cc435d807d01020a5c167835f0fa91e3e16d8b948afb195c2be85330e621d6461a8c3e8afb1a743fb85630a661cc43ac8c350d761e3c03d807d010215442be87950c2e0b3417087d506ee0b1406982ed052e1e820e2c1c501a5315609c833298a704b42754c418bda2d12299c5330fe331043f84c47823a0662620c69d0aba1fda299c07f010614ca403c2eb07311f765b5869a8eb709ec2f1469d8eb61a743318645100d1f2e3be830716d60d823d7c6630c921f743d7435f80fe02041af87ca987f1ccc33186490c7a1ebc3b987dd86da0dcc623469d80fe020c03e869d0f2a15542a585570fce1fc43f18c310e621c1c3ee469d98821f5403f808306ee30fc34e869b0d421c1c3958c530fe2195c29a86210cb5314e041807d0a921f8c3eec44b09161f72620cc410f970e043e54c4d8e0e1cc2620c75b00fe020c03e8c4d06de0dc43d087950aaa152c2ab87e70fe21f8c61887310e0e31042258803091231461758616989b196403f808106be01fc04186df0dc21ccc32d86410c421f9c29a85470fe1312618383608eb71d6c4018c350bd617cc3aa87fb100218fc32a8c490ef91d6e3ad8c4d18821f8c2f68c4f9002310c3fd4c41810601f46204c4d8ff61c2c35e870900fa020431f8c43100217bc3d08c4b0ee60a6432c81ed03ea1f2c57f87ae989717bc624cc490f41310e041808118651d6e041807d0eb61d643848c430bea17b43d088010ff6195431f877118930dbc1ba8c478f960e043ea4c4582720cd2621c7e31883123c2254c3f80fe01f461ec377187706d40cb4c39877e1fea61bc4810946034a61ac083010217ac3fd88011867163c2ee4c31896a14d2617c05d0df22ddc5aa8b7900160852616c08308f21d02615c08501d6034a614c5571626034c04281a4984f15242a14c25809e02aa611c439087a0e945774c218742101460fc3d9157b2e6c037467f890e141455e853d038a15b2080c0f90d25024e01d805b01b2024c08086910cfd024e0c98092983b19241054c1b8072037c12b841100dd30662c985e0982f15440d44c15973601b2609c043015530460868182981f17d42354abd8a7a2af2606c6070b4e17fa605c1530a0205ca604c20704120c3c1984c078826174a5ddc05317752eb62cd8bac980b154c5a24c038aaa198a600c2c505f92ffe1d783ad0c752d3e1218b4e97fb11fc1f54bfb8aaa06925fcc75d0e5e14ba5fbc30b065d2fd61848b7c8d931b241954bf38bda179a5f8c5eb0bc92fbe03180d297db18443314beb8b1a16825f4c0d1094d2f9e2a9866297cb0a943314be3858a2d8a5f0c5f115a51a962c985e68d0317c433141b9820a054a04ac1b9012a1a043524bdf808e01e25eecb5107992f6e339835a97b30e8c1f44bd7856e16a430485fe97ab121c5ea46958d2a0862300c60b0c012f5628583ee97a7121c1f44bd186722d825e7c30706b52f362a984ea9797142c1f44bc9874613fc1f44bc787460f225e2c02f07952f0e20a807297832be41044bbf8c8a198a582c2b70b5218245828214977b0e8c1f84bbb89ca0f325dccaf904192ede33b806e976b0e741ec4bb38dd6196a5d8cafd0b412e960748078971f0d5c1c7838c971b0e8c1e54b8981de116c0564b8787460f325b3cbaf01592d765ac806a96a30ea41d3863a854f0a9c3314ae580d62d645b0478b815a1184331478996aa19ec035478781f2129a3c2c7090ee51a2603286888f0300745ae477b80ba1e023bcc05d16cd1dde0418b868ccf017c3334775825e2b92080c1ad02011dbe0338ba48ed306b45c4476588e62e323b1c07d171d01be02c806e80d70164035407180b201c2036c05900d9177632a85dc8bb719542ed45d98caa1762299c6570a6514be32b852e8b4318fc2d0421380ba084a04bc07d012d05e603f817887b7017c1ed43d980be0f62049c07d01251086041842087af017c1eb43df80be0f7a1eec05f07b9085e02e82168437017410d421580ba085210cc05d0431052602d81488287016c0a1414580b605120a3c05b028d107e041841e812b01f404a4761891e1122195c6430655137e32084de89bb190426e44db8c82136a211c08308450d6e32c835a8a6b195c29a45318cae14c21b0c65906c10d7e32c835e86bb19641ae44d98c8213623aec7770edd1c9e3bb87268da31ddc36847458eee1d123a7c7750e9d1d063bc8b508ccb1de433246fd8ef21d72376c7790df91bae37686ea8dc31bb437046cf8dda1b3a35ec6ed0d791a8637686a08e7f1d0439f47338e821cca394c7410e511c7e3a0871e8e131d04384469f8e821a7a3acc7690eb11c1e3b487068e8f1da43a3466b8f1619aa3aac78b0ea91b8e37187648ea71b8c3a947158dc61c5239bc7370ec51d4639b87508daf1cdc36b46d58ec21b52354c7610d511aae3bd86aa8cb71e2432d47738f0e196a3b8c7850cb518b63b9862c8ed71dc4316466b8ed618b200ac66b0029199633280148d4f037402c86a6969f) (ReplayFast.packedGroup 6 0x1e5c2aa8cb28ce705dc66089bc869f154c1a78c4110190d3e2a9861d0fea1e941b78085010e09c43398bdb02ee190c3cb87b30272069a137c6510f4a0dbc00a83090cb21fac320826f069e1e34147880c8f1b022c04485ed0bce162c2c98acb0c9a202236bc7b3023a1e5a1a7c08b010e12c425a8c270fe909be32887a5002a023c137428f86122f6a137c7e50fd61fe406680cb0186021401480170112009c3f083c9094e122c1dc826f1532299c115828f05222a7c12d8a8e84df122c1dc8a93067229da0c7ca7506722a3208dc50f15d501ee2c6863f159500fe2478b38802b0e3c3e1879f19b61efc66e87bd0c3a1ee429087bb0cb20dbc32087730e3e1e34045808500f6021c28884b3166a06c426c84db007e04640d08791023a046c0c9818d031e29541a7826f073e1b5c00a4cdd8a4214b4066856c99b714a43e14a098a9e282266cc2910331335e0e6816c995f0bc428d4a4f8116021401480170bda32ba526ca4d0672293a66ac76b19a71c7c26c4cd18aae11a2667c1bf034933362a98b74998f164c2f44cc18bd6331a659c12d034d28262f88a08995f0f342354a718e8e1b2a537c08501120bac6654a07810a021c5034a598232069a28cc54d0a321f8a52bc65b0d420662505c2710ce528260458085093a11a20c7c08914de28240c7819114e128265378085011228f40c68a58940f15440e381a49403107429746d1896a136a30ec08b010e12e62a3813c86ab163c138833b883a17720cbc6cf0e4104f625f8542811f32bc659802502a6159c32c85210f2e1f0c3fa8371061205dc1ae86e1011e187432d408f995e32cc012815314ae14843cb83710f860c242b387f502ee0d7436f869f0dba1aec36d86d1027e0cec0478199032e06c41cc82cd027a0a6c3d282e3048a1e6a09ec11903da0c9c19a87b2811f32bc012815314ae14843e18309027e32cc3cb83710ace1fd40bb835d0db61b4419d86df0d3e0214044813d032a04640478349023a1e6c3f584bd0a3a13ac33085530fca02443d282e30559023e01d8119004a054c290838f010e1ecc19a82450f360d540ff86d50f4a19e4047806b09720e5c1308a0689730224043839902b6282c1478a08827b32bc012815314ae14843e18309027e32cc3cb83710ace1fd40bb835d0db61b4419d8b17071e021c0d8819301b204f453784b90f660cd41cc8ccd048633045004ccd810e1e6c1aa82610daa280433c8665806a01aa25cc08501120d24195879b03da0a443d282e3055104f6659802502a6295c2908797032632bc3e18309027e0dc42b387f502ee0d7436d86d10676084436f8733162e02240438157027a282425c87b302661fac25dc4b50a6112e61a4832b0f3607b4148826305c61e9209eccb3197203643cb8193195e1f0c184813f06e200940a98a570ace1fd40bb835d0db61b4419d8b17071e196403d8017004e00d4121806b0cea19e436a8355063e190c195831d027a12f431d858b0eba12e425d866494af032c1c649bd90221fe406680c3010a021c3f284ab14ad19ce32c8089010e0d844de8672999717cc1564a7d8b8e1f8252bc48f0122295a537c0850112021c5288a7d032629ba664c7590bb5308631b85b497eb11dc6104bdb8cb20dbc5ed46718cb22fd2307c7710ce2183a663c08b01121792662c65917b5330e0ff82ae99830cd465fcae7073132f60bb8b7c997712b42344cb9804a005c3248647027932de04280870aa207040d24cb58f861f641a387b299670094659815315f632bc0428087196a06fc0aa81a70cc22bac3e187eb0fb219041b583090cb2022c044834706961ecc3cd8335066207fc31b87a50bce2f6c4064cb5804a32cc0a98afb0cb2022c0428089010e06840d2812b0cc22bac3e187eb0f660c24320836d068e0d243ec879b07320b8c3d28bdb0bca2032659c085010e05640ae81a08d3b1a743c14cb198861362657c02502a614843e94cad858e078c1164cab8586076c12d822c8c47013c05644f78c4618a427b4ca9829e12f4274850d090e2b725edc27117b507a60f481eb0c75329e31d81eb06d11bce04082b50d19108e23b83a107be1bcc2114ca581f612aa332c05d03aa1992651c479074216b41ef4ca18b5a0f7264fc10316d93276097833499370d9c0c14c9981ee034a64bc5eb0bc13256160829d192707741404c918b1e1682647cc8701a6021c1b44c158886110452043d7982a0f5a646c5e90bda10d2645c0f901d6291a55ec47307fe2af41ee4c8987fe0f72643c0890592034a642ca8b15c6320e2f685e29903044c3294b6d80b62db263fc055006131f62ca863a98f711ec2d383d898f304340a94c7789fe31d624383ee98af120c62b4c7386ce31c6164838c98df0d9c5874c6d854a0c0607680ac85f30c0406382f898d7155c05381a898d3235442a85c9119d14a62948aea98cf07342a68c4e98cb12cc28884da98c704ac1984c538aaa314a630c1330661317e2a6866298bb15342744c5b897e13a262cc5eb0cc5315e1d583ea989f16245f1839887a3014c1e543c7878e00741e84c4b81de02b2621c71f0ee530fe2a384bf09d530e60f68334986b0c341b44b95897e13ba401c30d0665200618683308ff70bc430a47f7897a13b23f8cac705311f9e3b887590bb91f8e25e84ea8fab192433147af861a1e8613d83688f2b))) (q (q (ReplayFast.packedGroup 6 0x372617980d29af302746bc4dc7811a066a6e2c2e10731370e17982df01a5370632889129b7f01340584d3d877e19043b987831a7a1c243a2844d052234926dec4b309b526f61d889bc90eb0df41bb88749b771d146924db98912186a3f8c0910fe136de02680aa9b6b03bc30d4db3918636c66ca891294e329c41954dab8e921d2c367871f1b560caa6d7c34711cd36b611285b49b5718ac26e4da981de02aa6d3c517127d36964888da3868e237a6d0c47d0c2d310e62184de9b3f12cc34e4d9d92f614444b44d9b89162cca6ccc3bf1881365e1d58483086d36561a388e09b270d1c4154d91868e23926c7c855069622aa3e2c6550b1e1f126bac0c7019235d2412c3711049362e3a28c909163171c4a048ad9b1622b41b588b086bf154c1e2835e9b1b18fc4674d8b86e60db44784b1f963e0d826c4c2c10511361e0e380d88e6b1c6439a4d8586e60db447a4d8382ea06926c0c4b30eb935fe26380309afb137c26c832709a935ee1de88bc9af306f40d24d7782ea069a698c3b30879188638f87488c3f34c430f86210bba1ef429a4d318efa1f9c3958d3088af115c3314d75851200bc21e4d73821a06126b8c34711dd35be07c84ac9adb20a41bb88b49ad7354c4694d69988613726b3c5910fcd3596018831b1863132431d4b1d896a30c458e84d89ac701541e64d61923e0d344384d5f962e1cba6aec49b0c2d1f2e32187ca9a5334a40b84c4986da31226adc3470f812ece5d98394812b144408e81b5012a31926acc37b06e620e26abc643023a1a726aac91b068e23a26a9c91f1aa30d1c4764d4f909e04744b147578eba1d5a6a6c6411185352e02a82b08fcf19543f34d49836a2cca6a3c5171279351628b8940832b06d40ca4d4383c60b1c1444d41818e0a2401581829a7f145c28889308f970db43e54d3d8caa163c3f347cb8cb21f2a3e4c511118d1eae1de87aa81b315443e4403b81b200ea54cc65d15312a4e0708a928e03090c3804abd81c22af2654c51d1951303623d8c0c960b09045824b5b856e2d6a59fc371167d340e2f78d02812f00f404b4293880a0a4a675c40519d5328623d8ca09a770b1464c4b0d88e22c323b1c0d70ec52e960218ba495930b1c5644d3980aa0f2a69bc439086e12fc1d284ee9a6b0f2c2744d338b5a199a698c6290a6934be16482829793121c5e44d2d86f2307e0fa8298852f2b1c14b46f58dea000400683d6845f076c1174217983e085a646cc8d0bc51e263c482188f6f0ce43db4d2b8c720d12396c25b0e5934a60dc81729a4f03bc0574667983e199a692c3bf1921348e3d987ff0f2e1f9408e83bf136d34862a684ea9a37171c68d4ce78b8e17044c145c390c2170c49f4b0799ce2c1a68fc8bb1256047441d4ce7880a339a68ec93d1a3717344364d1992be0efc4a84d178b7634562e3893e8a7b045429e4d13880216ac10b86b10d6a2c0437d8147017a0f72609c0e9182534460ee82089a1f18ec5a88d0d8b2e00c2685c3a315a92c361cf8441083d0f060f18b0c80830104204859f078134262f6859908561782683c551150934160ed82329a0709ec1554d0186e60c145654a558b5a295267fc557035133f62a984ee99f712d426c40958dca1cec2bd403b80760252599cb330af533e6296856c8b0b16143314cf7866e31ca374c73f0dd133d661f83c899e7104420b8aa299cb10444f2409583260252506ca0d14220fcc507429387fa339204bc293012d33c61388ab899df037c11f82b70e822db433a800300d533b6200840d144133ae2088419154933a60ec877a904f0aec413480f901e0b3c3eb4a858be6198a541ca8307fe2a12673c41708322aba672c3f71445338e31a850c99c319245694cdf8aa61f8a66ec42d0bc1327e0d78c9e983f004c0028c1e99b712cc59b4cb38a921f52620c4b309b130762f884a6976f17cc30a4b9380ce01942db4b1b8a96198a54ccc1d055d2a4e33c86f707fe2e4a547c2b70ef5199e3338214951b152c0d44a7583aa295615f8214949f2edc3884a4d819e0faa505c5930b6114f629e8652829307941154103835e040c0a449d7898e26f61d9863a8f9f14fc571429f85860a7c0f182828f93069460b87c7820e194a3e2c7710eb217623dfc6df0e6614c23dec7590e611eee0318061039a05aa3dcc657061205dc58d44d58c5213542d0479f86fa1e7a3dac1a50346012c05647a78e121d223cfc0910f331dc4383844e8f0b1e143b047938bea029c15647918a4a30fa352c08b01121a92339c0150f6a021404486730f4e1e4415482e30f251e46339879100291e4e1a487988f231e9c3218a6f0f9e021400b8089004e082c17182ad0bea17bc1cc87c50f9a06c40df81cd0caa1e4c3e3837b091e19bc39d857b0a1e2bac3e94673802a29bc3e7878d0ce61e623c6c08501120b8c0ff82a88ce717243e44015802a19443e9434f810a021c0df81a084df05841cc401584de14a41378a07002a1e943cb8673069e1e941b78a070f2e0c240bb878d141620323c6c54f0bda2d145274673811e032c04580850112009c04387e5012219cc138880d0aba1fd40bb8a4d198e08ca339c0850112021c5288177069f15743fa426f802a0c2404580890ca21e94137861d0fea0d3c3f28673101a09c420e89d717b519ce3288015061209bc1a7861d0fea1e9404280870ce6) (ReplayFast.packedGroup 6 0x296447645db9d06195c29682970aaa191c328858f1bfa18fc3be87550bb6376431f865b0d7a39cc14a862b060a182470988d917c235c2741c2970c8e194431f88d310fe231c6a884b715a222fc5f08e7591aa38ee2e388bc994f0e041c38c631c760a5c3288ca71b2138ee14b86511196329e0bf8647097e329a6efc91706ea227a6e8c1fb040600c26cacda3122135466fe8e3a852f0a5c1c086511c9a34f646783871aa90a5e14b865107020e1c72687c19b5e233214bc6511c9a0e041c382970c1f22346e8887e852f0e1c1c086510f82159c6ca8e4d1cd6183c14b8d5111a50a5e1c3856707020a5c307863f06ea38543c18d710e8a163c69e8da317c218cc7148ddf03ea0d1c2d083bd11b9377e2f887b11b9535c66b888d48c1f0e042b38e15116a247c1bc81f50c1d372e30a8be30c25183e2c7863f0f061d146ef85a0852f38547358d6b096a18fc71b8375059e378433787711a7a1c7c37386bb072a06c46d1855709b206c46f08733096a15c425d852f0c1e05d42eb82970349136626d84d90232167c6e58cfe9b47368c45f4e6b9b22232a71bc5c7121d386e073860b05722d326cac6511c9a230c1c08d951225381e1c388e091cf385431f88e70b1e229c73a897691cf36041bc8e1b11ce220a6c0c7830ee61d743998b8511c91f061c087c091cf1d7439747c19c9a1f04328895b123219444bf8967119a36041c388e69b0312cc2c786550c7e193c6804d798c9e33523e0ce851d06393432887c11af236042888347070e238a6c0c6511af20e1c31f8e151bfa1dcc38f8d91096a136c08c83471c2a399c70981750aae381c59a4d799c2a18fc43f88c711961f2446983751bc234f438f8733166a12ec45f8c65036205d42ab8e368f833a147418e4d0ca20e1c7438d510ca239347418e851d0e37f41c3863f0caa163c3c187450f8207d444e8d8111051f06328817f070e152c7428e831a4a0d1c46f87c30f8235e431c8e6b0a853a1e1c3863f10fe22ac46387c911a60dd432784b30caa163c6588acb077e0c0c6bc88be9b7718fc32a8dba9d0b3a0c726863f0ca2245448f888d116a12cc32a858f06f21e0c3ae838711b13a0e3288e4d1d06244a6bcc17f1af13a0e4618d95870e3652733c8d911da220c4718e6711c9395e72b8c908c4318846484c4d989a1122736c55502fe12fc6bc854306be39b2740c3bf0966334c6924d3d8caa34f270ec02b1c3939ae2a5817f085239aa73fc3050c7e1d742588df29a7f0efc2888d3e94b307d41828a588ebb0c14327875c9b030c143278d809cfb14446cc4e7b877a32c269ec41d1a7939e60288ba69bb7376c6484297811a0a5a73ac3791ce939de16783949ceb2b345c24e7383ea2962738c12d0a4e13aa737c64f096e163c5654e6b9cd63862653cca71a5d39b62148e189cd704a405181a6852f0dd416782969cd30d7c1e18e1899931dc42c78cc89ccf2e143998de09af3155c2b48e291a5e0da401082c91af139963de85d89cc705d45c2413d8aaa05fc09e4e61883a11226ddcdbb0f05397e1b9837510ed376e0f68afe963b10741df8cfb163a1c740ba87591bb60da272ec3bf1a7d396e18284b71cb3193c5654e539a5e0da40158e529caf1cac3a14e5597fe0fc2729c02f099e07a26f0c6551bc139461a588e0994b329407d80d105f9393e263863a9c9b0c346314e4b82320cca307c2cf06ea183a724c4850871390e38d8e4309b5391e56684ba9c8b1cac2984e4382320cc2596c3b90916145c5968cfa9c8338bc02781a69c7f0ee46584e3d83da0a6a71dc375116938e624284369c6f04640d14b0b87722c2a71ac347122938ce0df863c9c6312d420e85170772122c26c84490e0e1c72717c1a3034e03ac0564e2d9bfa22d41ba887e9c57239c28b88dc9c4f22f446685171185384670883470692217265dc0850116030c0668cba9a7f12cc65848b39c4e34fc4594e279c4e256a714c087004e34ba713c9390a26259a459c9570a2a24b239ac735170921e643c83751165232632b86551191389609c83309b1f363c45a4e2398f205a2710c4bd0c75387e70c80311c3b05ec6974e1b913e2e1444e4e1986320c6c0184e17810e02140d34e158cae19544bb4e1391ca237c56888ec9c23215c1a688d89c1f03442b64ac18efa1cac5604e0d8e6a2ad2705c515166938260968b7e9af335e40694a598c861e0c3b88b170d760cac14c808d14b1381e0d881a29bc7195c6f1444b891e02442254bbf8be22efa702c2df04c5380e1bc8df583ea37d2700c8d1119e37fe2de88bc9807191c6014dfd86e60de44464dfb8b2e18ea6d7cdaf123136466c889169a5f34bc1b44df98aaa04b42774be78c8e17c45f34df7882610342008aa29beb1e0c6f9cb170e8a0cac6f985a087a3151c25f83d098cf149463343d189d230fc1d283d09be70edc08c84ee968b151c5a24df18a3a25a26f7c547097e37b602a805109dd31462f98c509bd70b3430b4cd399a61d2243ac4b5104712cc4b2481790ea205c1ba88229bd30dcc1bd837910352d062ab8b409bcf0de43b94de5877e32c26f1c4b519610c861908aca9bc30dd43b94ddf877a243a6eec62f0b61376e1368c329bb337444464dd78ea21be26eac11d1b5632426e9c01b0ecd37461a388829b9f0c14326866a9b9b150431d4cb18c8232c26e5c08d0535)) (q (ReplayFast.packedGroup 6 0xd12743c3e70b613a1616f86189d0708942d940e981d202b273fc167035138760de8e1c9c47388c0d04e73838e305a736c4b509b939a623e84a69cb315540968e169ca7042c0d34e45894e1862715c2af05620b6c1444e29891624fa14ac2710529387e043808906d1387632981a49b4b022c6d242f781a20bda703c2c10bc5378616082809bbf09c41ad42f781920bda6e4c1dd050d36961d280309b47050c00487409b230bac1584bcf86da2f3a469c8d310fd363e1d884349af718e41984d4d8c8635326bcc49d18952a8624383ea953f194c0d14a1f943e2a7c1fc8aa09ad70fdc515416b829a05aa6b0ce390a85208e405882312b13346668863a9abf0b0c2d94a4d874629326adc3a31a61354e60581689aa30c1c5ed4d3d822218ea469c8af04e2234a092c125006134c618783110061334618a8cd09713013c5c44cef912e228428b889a99a30c5c0184c238902129a5dfc05d19dd2cbe245857a963b129c30b4af5821a05a2579c653034d2b360538cd0942704ac19a48e79c4e22e41a38e2b11c122e648789130a2e246237ac05f0de9220612c8255048a284a084c109021618ea43dc1bd01a51fa60d28163034d1ec6087850c8933122c24c47a381360692298c1c501a6026c06c44998772145c555445f9c22363a010c381004110961de894280430e1c010411b95e6308c2128af480433934189850f052e1544010811b0f461e9422f887b11ce18e4274445f8ac2226c44e8513112d00867268313023635ac14b8561052e143c3d888b91c5a154401083030c66157444086631cd607d422f880b038206940d48175023214c46af832a80430a5c28787b10caa22e424c849f1c5a34f40108e6b02ea202c3f4853091730a5c287855110f91fa631f8acc804334bc01083688f630a5c2a8887b0c720c0c27584e90f6204641db88e7101a29c43d9411b82360c4e3f4829706260e1c2a88afb025a070445c88c998f2068a462c17f0a8523062a886628043008464348b9825a05b2453c8a503ea2342447cd6111a507ce0fa81f310a521f60e0858890f70e241c382971c5221ec57587b090f71544733880f8b12158c0e247e9852e149418947a987460fb22ecc58f0bb118862de898a89b313641c48c3689b3158c30c83891b91133e6e8832e8627133c3d484d907020c4a2edc3bf0bb50c4e3198be106260c3418182970aba38546d987e91aa6158431f858f1b2212d4310889d113221f4441462183ea18841df8da48fd3385431f88bf11a622ac46583bf0b1e12d466a864f0ac2231a26cc4cf0f5218cc14b8551101e0a5c2b0838106260c341818e2d052e15744408d531c5a22046d88e150c7e364440581c10fd235c43c1887b0cb60b3c38d86bd09b1220670a863f1196234c46388ab1016163c72c487d877e35e243dc4b50b1e195431f8de30f060ef4447875d1101203e2fb8662899f1eb426747f3915207d446a46218c4233ea3f4ce3712411f5e20b89908f631f5c3d847ad8ac20a5a3d5ce450ef9176e1de8928899f0e0426787ab0ca2176c44d88a7163a22622edc7ab099e194440586570c7e1eb42c785db063e37f43c187e9163a24441c38da28fd3202c32b89570eba381a3d6c961123e254c1ba8de48bb71eac2678651101634f431f85db163a22fc48886491bc2394c39987e88bb7202c4618913128a19241ba85db1ca51eae2678d3d0ca2377c70a895912ca39744a444cf8702133c3d586510cae18fc6fe877d0e56202c3d687e982ea14c23ebcd5b0fad1eb614b8d2f06d22c540108563190d1eae2678d3d0f520e1c6c847a98a520a5a267c381099d1e7646885bb11a9133e3f987e9099e230c43f8d511af6378a267cd3d052e387471485510c8a2efc267863b07121ea43ce887d1172203c2dd887a8f530a5c3228e291c3a34f426783890c7623043d487ad06ea1eac6f148c1852e191469e8e291172203c2ce801b079a39a42b1843c901f0a5c2cb8e1f0146158c0e28d3119fe014c73447e987021fa2405c4b5096e255a3f4c64917c2195c31f86511cda202c3f487d70f46203c25a83751bc22ecc3b8871f1ce522e65a883b31cd121e62dd891c8fe734f43f988c511922304259838110f232c41de88b88fe734f47368b2f0fe539b614b8e291c3a34f432484cf1cd939ce35d81b109b139b6324863b1a7a38a414b83890662192409a85631a622f7473444cf899e008c5a883b1071239a62a88e6708ca02742b180d29ccf127c24c80d29a7b157414b48e78c7239a22edc17515810a5e1c082970ca234f418688e6852f399c14b86510bb60c4c4768381068e247a733c2970bb60c34701c65111a529c60fa837914e232426fac63f1c050a5e14b8afb0702194473385db062637643288e671bfa0a5c2aa858f0caa176c18186390c7e37d2733c2970aaa176c18686390ca21ecc3d88e83119605fc2a185691cda04b469b4e5b9302171c49c4ac18caa2b02709c63b1a1b16546864d818b2e087c2da4ca7878613ba52cc02f0411239e71282968bb70a5c57d8381070e329c14b85550ca2318c74188e702ea176a473cdfd0cae14b431f88e714b207d444e84b71b01239e314858f11ce25b252cc6570a5a37f431f87831cce39fc71a45db8ca2318c6538e831bfa195c14b85550c7e0da41368a590b1e176c0fa88831cb6227252ccdfd114e) (ReplayFast.packedGroup 6 0x2ae2665c0850112332a7aec1bf1eba0e62679c40519e53d761c08f5b85c600527acc0cb002a0e327abca390b3e29023cdc0cb0ca23d643d98c350f363d5c1c6479b8ca21ffc2db82250f36172c3f04f598ca23d643e185b7070608943ec834d0f353d663288337068e3d5c3ec4c358112021c61a4f578ca21ffc1c0801514de29f653e88109eab19443ff85bd0fc13d4e32888089ea300bc016831c9e9f07fc5094f4d805a132c0c18c269e9717d45694f4986ce0ab2681c27b1a063d1e15780ed01553d160ff82aa9e872bfc40080511e2d1d8e2dc8af70bc11a0e34187629e6f3cdc4614f41884e178235fc6bf0dfa180a79fc6330cba02240428e1f055a005279ec38107063cee53780149e73172c45e4f37877e22fa54cc633004e022400b80851c3e2a6400a4f358596121c0694f338a7e15b2797c15b0a1a22ca795c45b078d3c8e08e88be9e3f191432386491e3724b445e8db5823a20f261bc4a31e351fb632486450c8e389c67781f50daf25746a3897a8abf3c7c3f6855f1b6a10042098419081a3c8c2878c371e5e1b5a791c64713d226744f98f2180922e1a36bc6d70a1e3c84791847f1e553cc63238b869e47143c32286470c9218c4286814f02b618f44734f219e4619744cc847f1e413cbe3238077132e267425083c6986f197430986d71e46197445c8c369b6b1b5c08c86450c8e192449688bd023a20f4797865f0cba06f41798db503513cbe7958f2d8cba12043094f2b8a1e3c8c32e8f2181a622e616f86148abf143c79181190c8a192436b8f2b09ae157c4a188bd127a345c08e883d0ac23c84287865f0c8a191c06380c900ee06f45ce8f25035222e404d809d19de0f1c16789da9e43143c791862f1e423a1c0694f218c5e3c822afcf2b0a1e191428b855f0ac225ea2afcf2b0dae3c8c08c865f0c5e191432485bd0b8e23544c58981023a213c0e08589182e157c0778f2101a53cae322864712ba3ca64b18f278b8e24b2792c1bf02e51b5e08c865f0c8a191c3248e170dae1faa791c63100c6019c28647ed9e3e19143238649118e255c08e88430c8a1fb44b487ef0a1e197c3178647116624c40e085bd0b8e16244b5896f186e3c8611185b29e3f3c7c26b8f1c9e3f191478f88670c8a25a42e589309e3f3c7c322850f1e3a192442a811d102a0464430851710d607047904f1f8a1e3c7478f85bf0b9617247914b9d8cbe2e72791c1190c5e191432e8649117a1f8449f8943023a20f479081bd0b6218542d983e717213c8632f81a9174a05ca78fc50f1e3a046432f86450c8e192478f85170832346c467897b130e047442581c1182e16245d2849d078e265a78fc64512793c7632286471e3a257432286470b9624b278ec6450c8e219278dc1cb0b113c66183827106c13c5e13d827f04113c562c985e29e2713fc57b4f1185960522787c10900610a561b78294954f175420e843b154d2f1600d8bc49e1b012c0584f0b890a3062784c4c51b1d3c1e02c805b00be280a76fc0df04ae183476f46b39dde09243594f05897a312e0a7850c81d319841564043808603a217cc04d18950a8615082f89e07014c2744b19988212cc58c4a01896e28026e6cdcd06d13c062c98d8c88ab11540258c4a9dff15542774efd8cbe068a699c2cb045529fe23d8d3294b711fc1f7461f8caa187a529c6410cdd06365298191031a296a529ca53032629fa0f8c86d10aa07d442941ef83de07c446745c38b86218443685c710e5170e2e189431df7172c4c345c38b9a170a777c0371ddd3be612b80729def00dc0364c5f8c8e317a77ac02907953bce0f482809de307a458746b38d660b42777c24900d53bb607d84a89dd704440a94ee98a9a14942c44ee580323b92773c02d003217b41e5435d86120d72772c02d07953b86017802d1dc13b8e07983989dc30c745a84edf856a0b523c5c04f0f150b1e0f182c704553b7624183ab07e13b6e1038ba71db30c2c02883309daf03ec12f80789dab16a453a86b50ea6173a769cc2f07b2003600680130ef538e61d28e389da310b46134ecf829e05c2766c47109293b2e02a820c9d93194444c4ec78446034a762cd31006204841984ec38b2a3b061f285b4876718d42a183b31c713afe24284349d7b089475dc5930b6536866d085e098771284069469b86120dc461d869b16d60d7275cc0551b49332631f8cc89d6f23ac48e834711a12e860738ba0969f0ce45a7469381ea01843494eb581120b1c0694eb3850a0a040f585e09d6303d42bf8c229d5f03bc23e84550156007421a4ead891e1dfa755c2e704193aa62c9875a970b05dc5c24ea7860e0db41ae44df823a137a738c5f305d618523adc5ef0eb537a6594820a832b0ddc0ca4d6d9ab235b25adc33916b536362f585e2918b152c46248178aaa39c206dcde9102d025e06d809698b7151c62d4d138c863632680c6431a012a4e27a8d1288cf18fc59a446588ce19842324769881600e403643d795260ffc58087690022000c1eb4c9f80fe327a752c04716613a8e31f866e9d4307fc1974e9f80a60f2274ec15306220cc274dc1cf1d2d34862928d209cef0dd473b4e9983fe2bfa74bc38501a53a560da85749d27013c02981a09d23178c56485b89d1f381c17d4e8d810a022c2354e8b810e022c2a14d6b99d635ac512415182a22a842864e898296)))) (q (q (q (ReplayFast.packedGroup 6 0x368e2798da30b522dba6d1c6b116020ce40a34b6f857e0ce410c4237846a03d45ef82368e1b1c443868b6f1b453e8e03080f301a53e861ff8403148e15fc5244b0d81f6291c06a80c9148230543b4840b0cea19f43768715161a124c296856f0ad92e6e202825907b22e6c0394f9f9f2e291a3c4c337134a2f6452d83e91482168c5ff8039068228ec121878897330adc15d8a3f173228f27cec14f134a3e74523833f1f2a2ffc56a4f9d829e11cc2388a431f372bdc5224f9999163e5e23a8a4a9f2b375c5214c7f96a231fa7c9c1ad02be28ca7c8c60b14953e3e1a18a3a9f1b16b45254f8b82be29227c4c15d14913e0601b8bf490a328f451c8a3f05520a3412588509de7076c12e822c9c370ae45254dd788f6292a361c0e100dd004660d801114820e746eb80471472292c303824f182100460248ce908e6292c2d380110d860f72008c255147e181c2d38dd700221bdc37c8b010ea2301c122824f02b628ec51c8a330e5a13d46f4c3370289375e6748a4b04aa169c63d8607147e1be43a88c07046a09141278a3b14721cb40ed8de88d8713d43614dd381ce183424b4d9784aa292a674c3ff07f627fc60dc167149130462d38a411eae0fdc63d8dd70b9d2e8612f8dd300f12d3612c8070960b020c03e8a45090616da3afc08119d1084612082bf0b5a11ec10883d30b6e01f43af84011492059c0af8a371466038c0d683390ef11d7e30482bf08f616b4120875f0b5a11ec5bb86af07b2004c52a477b81ce0afc11f83ff14fd1d3e2288a4083a70b3424381d3050a039c0718a47146e160c3a787870cef17c430a41d38c1216a412082b70cee28d40d581af03a51b0e0ad8a328cef19dc51e88270d6a1b8c2ff85d50bae291429f8a8a8cef121c03089a50592321c1b380f10a7a28dc0d68a330312304429b8f791de510de05985a90482209c35a86e30bfa17542eb8a45086e2a2a0e9cf811465002e30482410c3a0adc02e81d30016004c00281d9147a0b24141828905160d9c1698a350d862ddc33b8c7b00de290c4ff80670592121c3498c87148e03c423a8e1b035628da2fec6090b520adc2fe42858c1216a412082b70ef6020403f800b147a28d4582821506ce0b2414586b5050a1b8c2ea85fe8ef70adc02e877b0d1a2d340e981d90e6e0a2c51e85ff18de2c3c2ea83631a5d10de12080bd086e12243898c8b146e06ac7c547138756120c03386090b52090430e82b7134a321c51e81d9104e2c1435886b516be0a3458086e30cea28e42ff85d51b2e11445208c1b13fe2b547c184f3098a28cc752833901fe051221bc6090b5202f415b8a4704aa290c033848307561c4c7c48c87147a209c35a87150dc62e842ff843f0baa10da7c5c53f14691c4e1d584830c122b8c21e843f0baa12545eb87370e253e2616686190c12084429f8a35035606bc51b8a3301e205741348aeb10e52d6e5ad8a328e9f039c5748a4684ab095430582b90b4e11cc3a7875f8ebe180a3a7c60b0b4e0ff43a785d29ea728fc15c860b08e608d407383ff1ea61be433d8c7b000e01ba7a9c5a71ea53e1e16a8393146d309e0ba8c2713fe057c2008a48984f01a420183f907fe29245208a4702ba1404240857f181615b400c802d02220f2c2288c269f0b2b9c11bc23714713e0e2858ad49f03056c51b4f7f8c3a181c3048a47147e3df6162876e9ef716b41ce847b07bd3de604d81a89eef034c24086169eeb3dd451283ff15553dd61f983f9145d23fe32a88fe9e8b17cc1738f4489fb13f431d4ecd8a0a0792118cecd04613dce4e289c1088e26aa0dbc0dd036d3b36682826a94e7244c41c811d116923fe32b865911fd293e2ab8462888311045398445148d11062238441148927e60708a4f1d9927464e8806513f13dc656a801d1dad3cb632481db041527464e8806313f33cb44fc4f6f88e615c41fd849693a30b9c17589d09edb053c295470f88823b342eb870f0dfe10827a9c7370c053cae3238f2a9d9b110476649f98c920bb42f9878f172e02143cd82ae93a318cc32286491ea527364e685a90b5627e24e6c9d10b4e27327b5c04900f13da630e80d29eab175c4c24f53868a117a755c04f1e6139961fe8417133135261bb8d489c0f363c21a8cc59ea218ea661c11303052fee2f58e070c2920be1bb836b105d2ece1ba837710392cfe2048aae9563006c01783cc955306d459f4aa785e209aa540c1390aaa385a53ec36b06123312532c6350b611f3613887cc94a302140448cc28f9b022c0428089010e02445328a51083a05dc3e64a6d810a021c5fd479b802e009c755820a8d4b0dac5d9461d8ca22aa473285550f2e198453e87e50c3a1fd47a987f90f360334061808b010a00a404387e107d60fa4253848b0d4a1474406841d15022ac4536840d03222a9c2738a729ccb29f4554879b019a00a400b83e9097a147469a4a7d955229f42a98f530c8e03340618681095929f62a986510116021423487ff0be229f2556c41d1cca14ba554c6511eaa20347a987f90f363da43ff87eb011600a400b808909fe1f841e68517077a2ab454d85d715513da6066802907d13d563288cc10ffe20442dd8f6710113d4e3cd80cd005215841f447c58c7e1f123c6cc350f1a00523cdcf550f363d4a7b3c08b0112331a7b2c6370b613d8e11282689ec302442274f5f96d6) (ReplayFast.packedGroup 6 0xf3c52045d3924e0acc00f80250056292c15e82b9147a28fc1e0829d14722b64115823505ca097c06989ff0ba6291c2e78adb890e290a56cc92714960af451e83871a85249e0088a3a9247175c51e4895844e16ca388c47508f611e45238a43148a022c3b7470d81c21bbe20b806c8ae32f0c52440099476290c0ea8a550d622c04357847b057e01740058a3701ce291c07084971492057c7c98a3316f20ce4004449781c228ec52181d514aa1ad438a800b146e181c7b740dd81ba01b2038c6b516be1bec33a83d9000e01c211bc25f0b6d05062e78a3881cf018430e80e717c628fa073c48101ea039c524857f095a3ac42f882cd0c29039e2408041148610040738a3f01ea290c525860902822b645ef8a39049617420a0ca431496169c51f806101ea187406981411d6a09741118a3d055228e414688948283290c5258a3f042228ea073c0610c3a2f8a020c0e7075629141d18a41073600740148487001628dc0308141148e119422080e108e210240208c771f26168c11b80f317223e8c5cb807914760acc51e82350ebd08de5238a3f0c1a18644934041948e1024070800b146e29242b8892309261c44377804114722b9c51f860d124e2e2c2c4414181ce0eb401689a5028228cc5ea850b02a60cfc63e414181ce0e8c1d58c11090e13fc2bf8eb10ada2b6c2f8854908d5039e243800b146e018455083e909e613fc2858a491466050451d8a4b0c3a08ec11b8a4701ea3b1c073423788ea08da11dc2b30572327a073c61d00c203d456c8bdf1d6a2e440734237835a016c07085710c0e104c3868496828330cc11b8a47090e002c51b861d0476050415982b7193f3e8c51f41419542168c24383e909e6142c51981ad01c21d7c64f8a3d028228d2619c00b146e121c1f4850b146606b42798aa10b4602fc11d8339028d08ee11d824114722b9c51f4237890e0fa42858a4b001628dc51981ad046e368a5b7c4f307d1038607080e516dd306e12186669823002c09f816c97af07a41444b8b8cc2186a06fc0e301be2dbe51b800b13fd0b5615c82d495bf0fbc5214a93806e28e23a9c753146d2a3e23d847914863c4c52242d58c120b52428cc3107d11d4e0d8874d827e05a2389cbd9148110de033861d01a6321c15982cb058a28f451d8a3f0102076411e821501be2a3c35a84370dc6104420b8bd71482291c2eb8a450e262b5a2e9c61d017e02d415980fb17221dbc23e8a43149629142d383a10ba62e6c4ff45fd87fa18742fd89ff01c205a412c80f700e619d437885fd14722e4465585a317161a562428a448bfb27fc12885ce8bf703cc12f8079009229040238f571472097c161861d049e217c20483f7148e1dbc52145d384be2b6476b804714723d5c127865110d9173e2398037082e1b0c33e87150cf61d4433a86fd0de2038452586070b4e31ec24a85cf17160e7422687030eaa17ec30182bd18651746520839d1821091612f815b84aa28fa008c2bf149500260048b568017004400540e79eae2142005c245046a28ec30e8061134a292c2d480e702ce0124524815b14660ce40058b6f082610043588a4714862c0456f8d0b0b6613cc31a8637028a03fc687400b81ce059c5248a3b02b628cc19c82450092292c2d48235001628e40ea8a750d6a1d4c54985d31486181430383a3148e0f3456a851915b5002e51d8a4b0b520afc122823504c228fc304800a81cf28ec52585a9057e091411a8a410ba2059c524840d0d2a098451f800b8ba61d345af86fd042a039c00585d50bf917465208a3b0b52091411a8609147e098451c8f5714ea1ad43a98c1b081a1742122ca3b149635d451f85a9057e059c0ad8a491466091419c82190d6a1d4c76a8ad91a82291a76ac5a9148210342e88ae71ead35d62d482bf048218240b38a4902b628cc19c82190d6a1d4c60385d3148e103456c8a408d2b28e47ab8ed480230b2c34a8a430c3a01840088101148d1a5603080f10c3a3cd20a3c695028d35063038c069a7b315c5224cd1882230561f583a3148108f62d48a4a81cf08f40738a4701aa01844138a3d190e11fc525821114852e3e52580d1018e11d423d8479148e290c52283e5171e164c7808c8d0ab612b25c7c5671515074e05e8a49058a28fc525850d03a610dc20c89fe96b30d0c51946b38686054c0878d3c8d0b03ec7cf42bb81e627fc01b80f7146e03ec52380d5018e06b415d8a3b0d6611c42398685148a290c11682331dba08d419b84f300d62d640a346b381aa03cc4ff80f7146e0aec51d81ad006e032406389a5171e290c359822d046608d419b806b0cea1a440a3833d09e639525c7c0f7146e03cc4ff81ad0102016407d8a4701aa0ffc77b86750e822c8615e8a4a8d6700bc06483ea8d0b26942388473148a290c7668edc857706b415d870084e70ad414686b3171e09ca0a0c3670a7a019c2438c8701aa26940a08a3f01e627fc342870114751a1656482e5058e32b419e81bb8b5e18ea0a0c3670a7a121c64389a50282291429f8d750ca6177c59041419f4a0d9c29e8487190e0354164805b134a020c238868f0d0a05045248bc909fe290460a83e9073e108401785d50511050606a805b08e2020c06086a906ce02242b881410376062c1c78c9b1a8231cc00c802d0b2633427d2c05b18ae2a8463b8a45005a292464d818b0281)) (q (ReplayFast.packedGroup 6 0x40c52183a10222168c5cd406d890a3cca02dc10314860ffc0868a35005a020c0008a4500da121429f84350cfa15b421f87150ade124a003c05b16d21a3c34483370df6001c11985a30ec9045e088810d146a040c521805f1466016c05d80ff005a007c012802b148e04042408a3701a606b407a89ff022e13cc27a8a490afe15b4296853f148a020c1d086870d121bfc01c8037083e290451c843f1a71045e0868a350206290c02f8a33017603fc5b686f501060fe45228a410a7e2b5a006cc2f001a0f7a086ca4b021a28ec02f8a33035e040c52180bb0b5a11ec08b8143147e084412389fe82870b1408bc11100be28cc0868a3b0672050a088c01f004a035407080e301a5043600f8025021a038406f8a47147e0b0c5b1410d8596292c03f805f146606bc05d8175021a05140818a4301fe00ac119822d066e0c5c0888b7b022e291c27984f5099a2924240857f0ad905160818f948287040c521847b00be28cc03f81af01fe02ec5b4410d82ea040c02f8f650b6218d408b410380be28cc02d810d134a051c0a18a3b028a28d40d780bb00fe292c08182230b46007c0128f7f04890a0623f8a46848b180c24386e301a603543474145822604540dd41038206017c51982450289091e16282c9147e28f406f823f0ebd09160818337005634ca0a1c05f14660ce4081410d821a01044ff410d821a11bc0818337004a00ac0a180c704ae091c51f8b911475050e11a822b048e28ea086c143016e01cc5258a8f0219050e016846f01fe02f402f8a330cea1a445b781428437007c0128be2828f00b40a383ea835700e407089f9092a291421f87ce828f040c19b805f146600ac0688233028b0ce451d4103890e017c51980bb005a00641f483eb09e6168c0818a47028a27fc0058ad901ea28dc03c81ad046a088c0a38a3a828b00b41f484ff035628fc06f802d07d229240a28b010cf2106477c41ab8206291c01683eb07d2007c01281ab01f61dbc5cb8b8e820700b41f585a307d202ec07084ff149201044ff8245028a105451f86971602040c5aa8679147601b4002821a848b00b41f484ff1492051458084150cf2076606f8ef8820706ac1618102828b017c51980ff09e605120d5c2c500be28cc05d80ff003e0094069876f1f46035407b8a4713fe28dc0d68b5716d22c0400086790ddd040e3888a4a816708cc1f8833709e6040a02fca4b00be02cc0bcc2c5147d02ce02f80b3059628ea086c4191491030601c8c14816700b4059847508f6291c7c18a42816702cc06f82848167017c06880c7021a28d405d801f004a02cc05e81ab146e002c69d82cb149627fc51f8a3b047e10dc5218a7f08063e2202fc02d0182017c5e58a4280bf292c0bc8025003e030406980d500be28ec0868a35017616b423d8245146e06ac0ec424581aa002c645823b99d229fc4ff41d980fe1de47698337184d05e601280c100be08ec51d40c180be28ec0a58adb0902291c02f8a3b0502030451e8a4b03b229542d686b50df609141d086948297090451f82431f0a27fa060c46f00be28ec0868a35017603040d58a37090e12040058a4b1486291c4ff85ad19d2306a060c46f00be28ec02e810d146a01fc05d89a501821a345bc86990e6e2ddc525814b090611f45218a470b5a09141ce8a4102f21754606417981fe00b4015828905060d5c0bc852d087617d422b424588de0f643b283fb1f1627fa0a5c10d146a01fc05d846f00be28ec02e8a4b16f22ddc5228487148616b41d083d90296309a11dc241048e28fc7d189fe80bf052c02f411188f608d412289ff07fe169c334405f8222043c01589a50466017c0dd8a4280bf00ac1198a4b0456043451a80bb07a608ec02f89ff050212142408a45148e0f3c7a9428181c2038e2408a4680bf292c23d805f07a608d403f800b046e28dc51f81ab0726038c34686c505a908ee0158a4b0456007c01280d3047627fc12280f5148d08ee012801f01a603540158233149611ec11582350b46043451a807f01762dcc012801f01a606ac51b8c8b19323d4a05dc0bb149502fe2028072817702ec52185d3124e02fc05a82b300560af415c8a3d147e08ec52283a1079e0a04116825f13fe169c5cd4281983208942f585ef05420dfc14043cf948608cc115872d0b4608d411b8a391f0227fa11dc0bb0ba6249c159802b0476282c119423b8ba60af451e85df057228fc05d8927016a0acc01589a5066e0c5c1a1863b1466045451a85b1045a32ac11a825f147227fc01b8ae48177292c01282b3003e02ec522848301a6174c493802d003200ac4d282bd057208ec51e8a3f0bbe34ec1e7822b05ca0a046b286b302d10f3e05d8a450906174c15e8a3d0bbe00b44d2831710a102ee2e98927017602d415980ff0056106c1e7833706862a4c5198a4b057a0ae451e8a3f161e32542f78a39183208b42fd823513fe00dc5ae8b5695272a4c4ff8487004a08ec5254ad9803e009407a8ba295270f3c4938343062e00b45498a47164211fc51e8367022e13241f44a9381760f3c493834314660cdc07f8b57160219e44008a4b0ba6006401582bd147a09ec386820d15250f3e20d85d3124e0acc0168019003e009401589a5046608ac2c98c19046a292c2f485ed0bde0ae41408a3f1c323dfc3b7872d04be18ec5238a3913fe2aec20b803713f2) (ReplayFast.packedGroup 6 0x141427f81d301a5038605a8a47001a290c00489ff0022007c51d84ff14922b7408140c18a16290a05ec0bd147a00345218067190e003456d40bd816a291c03e800d1486004400f8a3b056e00244ff823f01be01643af86f30b461cdc62b8a451496175c30040bb8072102c36140b7835a28da05aca4b001a290c23f807d0022007c51d800913fe08fc21b407d801a290c7cb8a4700fa292c23c8d3c80fb00345218067149611e45228b7108de321c5c78af6801b001c03e80bd016a0034279814480fb007c51d85ab001227fc008823f056e037c020400d801a11dc03e8a44801b004400f8a3b056e00244ff823f01be16ac006407d80fa291c240800913fe02dc1fc8fa10e9e129a05bc011003e28ec15b800913fe08fc06f8a7f149502d6008801f1476002405d40718ef6292a00fc2cb00ca02d45238b71148a01c400f8a4280e302d4523806508fe3da200fc00913fe10141d0801101be00244ff8a4b00e2007a05ac065002218740698487021901f66cb801080e31bec33e8ef880170ad40054011802228fa037c4a9016e2bb2031c489081611044fc839f0d8617e433a86ed0841017603380d300520faa008c00913fe187400885a300ba28ec08b8063028e290a031c00913fe02cc140405d847a0046008800913fe019c52184050fb60044033806500c630841a2801100ce019400489ff1486101451d80630f6e28ca008c00913fe0964525861d002228ec02e82c501a50046008861d1722121c5218f6501c600244ff84050c3a001c4d280e100e228e40ed8c7f1482050401c86fb0cfa1b0a008c61d001227fc0378a3b022e0b0c6558a39002201c4521876f0166291a038c00913fe00dc5fa8a4508fa173c523406f9496187400489ff057e01745cb80d3147a01f44138b5f0cea01bc521847b008101be00489ff19a200244ff80c100dd017615f800913fe11bc0088adb008310143334011801227fc05a807080130024525400b851a0b4a004c00901ce291a004c0411486095451f80f30c0e00245738f6b1472093c2e840098c3a050c51f800b01c2291c7be8235028628fc1308a3904be0024525400b828628fc12f8a3b0022292c30e8143147e056c7d1846f04be28ec02e8261147208d40058a370b5229d4357817916f212047c98487148e125c5244179947616a4582415b82f2050e0208142828f169c5254143948608d452585a70c120ae423d86bf028505167ce81528287037c0058f86828311cc1f98bb4821b365c52140b3890e02cc30e8116816731dc5248415090e01944d28a3f02820fc42858ecd1466076433a8691059602cc51a8087021a034a0a0cc7714921054070839b07460eac5208a4508e2050411a8cad147a292c305870e82830e8c52080390756291463b8a49082a3e444fc4117972204466558a3901ee01a40038111156e28f415d8c0b146504465ac80d501f6291c20b8cab1472094403986750d220cdc15d8b61147a28d465681e305ca31ba086c0690a1e031c118834302dd037601b80d501ba01bc51b824901ee28fa081ca410072105411f8f9113f234f207fca3d193628d205dcb5b13fd02de254854f095902d603180df147e0384523861d00fa2d8a038c61d01be28fc0708a4700fa1dbc5218405016e02d45198b6300ca096451d85ab067201c410c407d81be05e202fc2c300be290c11685a3073a0fe401c8a4b0e220f6437d867d1699017e161822b068628cc19e822d066e168c0328007134a2ffc0dd8a4b0bf61c4430e8f7f13fe1dbc0188259148e00cc07084170e1a2b9433d867d146a1d4438a8c07092a292421f805f1482110424185410869017e27083c680b717bc158401f880a31ea003c1031486375c525807d0222016c0868a350206290c02f8a33017603fc00f8025022e28fc5d58a47000e28dc0d683d713fe3e8c2428a4501062db2003c141046a01f400f810d146a045c51f8bab148e016c0038a3b0176040c52185ad004a002c64c839701ee33a44ff848505ee0bfc6508239148a181437c8a390e6e0a7449185fe828301f400f810d146a045c51f8bab148e040c5218007147616b4088805b00be28cc05d800d035a28dc005823a822f040c5218007147616b403e811100b6017c51980bb003e0094120800d035a28dc005810113fe1dec523407d80b6001c51d8103148601f452585ad058a0b2451f8a3d048209544138a470d6a1bec6518f7b148a2b5c520407d9496043451a853f148a14b402d80071476040c52185ad0846175c1648a3c80b7016c07080df148e086c51f405b8206290c02f8a3309ea292427980071476043451a80bb003e009402d81ad146e002c4ff8a4b00fa04045238ce9048629fa03ec581018e03442b6838502fa074202dc05f1466001c51d83391496017c51980bb01fe2da40818a43000e28ec2d6810d146a00b4040808300fa28f452284850a7e10f42ef85b8800f0b2c5258007022e04440818a4300be28cc07f802b00b627fc1ff81410b460f7437b86fb160219f40a18de90455050e0818a4307fe08d4039414180b627fc0818a43005608b411a8f5319560502003c117000e27fc525805b8206290c2fd815a800f040c521805f146613d452484f3022e04440868a35017603fc015805b000e06b451b858100da291452581170206290c02f802b028608b42fe8f528287))) (q (q (ReplayFast.packedGroup 6 0x41c0c24117809636a2088c0eb009602aa086cbff07d9040e046826d055903fe55c86d90729039e2dd85c110bd001e00380df99ce037c4c340e3921e23741a388bc81c317b466e40df99ce188206ec02f1a120a1a06ac42d17e103160158019041103062f7827b055d02fe2f88ac4816704d405940bd878a33f205dced917ed02e62ca83e50b6102de1858b42816b17d415840b3840a200a041c54d0b110206045848501a501fe7ba840b145501f62f985f5095101ce20e8c4d140101c62b18c3701a5004e032801280d70c1c1bd81f51e3209c460f81910655018e28e87e280bf0df43f8405b85c60e6202ccb67034101064648168806f17bc13d85e6806700c455d83c31dfd00462f685f5052d003e32b800d8c82391a005c5f51599002623285f5151615242364007927a345c4a14005884e000e2f68c188003004451980090e9a000400680f71c3628fa000c00d00023e640088a3300121d4a000c00d018a030c00489ff000e26940008a3b000608d4002833d04a6093451f8a3903b6004c02f8a40800b08d400489ff1692018a001c0111466000c05b800300e619ec36286750de2004451981af146a000451d800500fa28fc0068c8b001e0cf40198a43006e28e40058a3d03c60d9c637805b1a85002e00680d51f22002a01bc00d1916031c06280c3001227fc00389a503b6004c52081410b4608b47a98a4a806700346458011146606bc51a800913fe2694059867f0375003e0068c8b0362000c039867d0e2a19ec3a886c50cea1adc0088a33035e28d40008a3b000a01f451f80d5018e00244ff80071346269c0198a3d001e28e468285a30c1a105c6e98edf180e0e4459a40339936070c639400f83ae09ca001c0011476001403e8a3f002228cc00680d5001227fc02c8b4b0066000c01c803716d2290451c83370081001600389a50102020c03f8a3d148a28d40f1836718de350c32985ef0a72198a000c0111466052c0028a3903aa000433a8b5f0672084a002c14b002228cc00680d5001227fc02c89a3134e02d451f800f071e000433a86790cf601c435486c5146e0b440d681b70e820df403f8a568003052c00680d5001227fc035807300020012038cb5f0d220044519800d001227fc00381c3169e2f4407f400f816a28fc0a580111466003400489ff001e00140d68a37191601cc33e8715017201c452140b9801a004451981ad146e322c0d78a3502960314061800913fe001c4d2867f017202ec5208f91035502ee02a83a3166102e60068011146606b451b8c8b001227fc205841501722902039c00d002228cc0d68a371916035400489ff0ed201cc5208ce9082a290c05ccbc91491001605a8a3f02960044519800d01aa032400489ff00b21d045bc8b4b177e19d4357800509e601cc10a83d50b462b7a007c0111466003406a800913fe020403f80b9147a28d467b800e816b0044519800d01aa00244ff80f7146e06b4380407d802228cc00680f7146e06b407d8a4701aa032400489ff00b21d045a58675000600e40398b6d14820ffc2798bd91485018e1288a388083076c00680c7018a030c00489ff000e08cc2d180311b4a0e8c52287771485004e0ed8c7e802300440a7801300fa28ea009c00d002603dc008800900c60104378800d002603ec523801109e600244ff83ff08e616ac1ee407d80821bc4006801301f6291c00884f3018e00244ff89a502221cb42d18a39006e01f40a4850914861a14644407d801a00244ff80130222168c07d8a4701ee00442798235157a018e0b9850314850106008807d001a00244ff8013008228ec33a80fb148e035406280c3000e269420a80dd0ed228e4520872d03b60d0463f40418cea00244ff8243001a004c07d8a470022035400489ff178629242818a4307fe01ca009c011018228fc0208a3b056e00244ff823f002213cc03186750de22d7c05a85ab042a004c1ed40b5802200244ff840300fb14045244063801227fc51f8041147608fc00680d5017d010600880c10022053c51f800d01aa031c00489ff008219d47778a3903b608ac11a80be80831bc4008814f002213cc00680c70012001c4d28507181607946458ce9046611cc2d183dc8023001c0a980111f1d007e36a83528023004452185ab003e28fc15b800913fe08fc0088a43000e054c7ce800d01aa010200fc0111486001c0a98f9d066e003406a800913fe03ec52383ff068628ec12180730cea2d7c7c682168023001c0a98f9d001a032400489ff002205745ec801f01fa2c347cd401f800e054c00680d50192031400489ff134a1e2456a8a5b173216543598a3a802300340048011191605ca008ca4b1492007c51f82b90021007e004800d01ee05ca008c00913fe105400381531f3a003406a80c9134a182c12980730cea1bf430185a3067e3952006c00d1486121c0068a43001227fc00f8a3b002228cc0338c87147a02ec33a8b5f169d004605e80b5148e01f40068a430022007c51d82b7001227fc11f800702a60cdc05d867516be084c10c80050b463b745de8a451482018c52540bb817a02d4523800d148600244ff8011003e28ec11f80bb0e2502f605a8a47001a290c033800913fe004400f8a3b047e037c6438a3d01c2168c4138b5f0cea02f42818570817b007c51d800d1486019c6438a3d017a28cc0d78a35010e) (ReplayFast.packedGroup 6 0x149405880230a3a143c0f683111652187459388e912f6253c4b488a3127a212c33d848b0122061c22787030e161cac35e8b85053225cc13682710a8e26142e2850108623a5a0c3c84b076e0fdc2778547030e25cc25b8b8502ee1cbc4d487b90e4e13da33ec18d0a4e000432c861d107a171474b85690c0624d233dc8e90c9e25a2339c36f06e220822e2c2ef0ce5087e003821f05e218f40b38268845f19d4630863902660cd4117867709dd08be33a818d0a3a04cc6308b47094e0cd45938661041200741f58f65045d125e24b85c50cf3260c2e5893e8b8b17142df893c892f218443685bd10dd08be5948335045e043c24b861504b919de02a8c08892f2b9c24b81688ceb2d1c09985051ce20972339c1c9073106360998b29066a2c9c0c680c30f1a023c5ef816e831b04cc19a8c610c7213b402a817d09d6154c3308d21168e129c0c686370b62001a334c36f06e22072300c93b17b6224a270c2c90805063602a87fb0412201c62881c9184500060998b29164e19cc0008c670a4a1eea000cc61168e0c4431c8133066a2c9c270860109da13bc77f8cfd0a3a151c0c386690a0a080c058890711ee23e441988890776122c0488a6700022bc40c64669968e2c9c3164601964e04cc5a386010a0a18b648388590b9623da300c601168e2c9c483460182660cd402a83b709c22c9c594867318c22d1c0f683110c72129c44487d11d7200c447b83ad0a1623e4419848b0122113c2de86670e0a24243a283a11922242a285c1331652155457d8e2f037e06a40f1cc7903c513865938b471205129e1878c60879f0dec30042438aaa13c210fc233018e03441618e4480c316bc3168bd30cd203d4030804500f23b5c10f861d09c208a632e861480c318b45e980610cd2090c07a85830cee308a030c61d17a60f9c27a8bd30a1618b45e9866901ea0f9c0b6851f094e17c403083cf0c2901863168bd307ce19a407a8079002e018411480d28cd30f9c030861901e6097c16183cf00f2053c00b804509fe32640b64667921a171c47b462d890e16a403b82230c5919964c288b1131918b60308f688b53194412e45a78d7a0a5212ec25d12863bec439425d9a3634742e488608457068414b86528177011c0ed825d1e5a01e411585a7018601842d4830b17fe02ea310c3f7167d11be573846f0731180e25b82528c03137c08e84148b4f076c023825d045601e40638ef3018601842d3453b8a7612146c745ff90c625542e4894e8bfb18fc320895c8bf72aec27745f9877e1e622f3c8e3122a0d2c43345d387be13b2007c371001d174631d84cd899a132c01845cf91d221b41a5891a8b5b205441c834b105516a6023820a8b4f076c2d8820b0b2a02ea2d1c9210b0323bc1a588728afb0dc41b688288ae301dc0e580fc8a83128c30b4539930225bc288896284f317bc2cd82790bc514160ff83348a030d94661443b88763afc0a7859913ae178c1b18e0689eb018403b8ec6845701e4063822a89c301840228f0e8977166421985e8886310c42a186350bd1125e1cb82c5071a0c2c1a241898312068224ac1a10352152c3294189951a0622249c0fb0959120e330887c88fb3a6c1cc41958afa065223dc6390982130c6e88c5488f318dc2d9447780ee098a23ac15d0b7101ee325807a832f065c36844738dbe1ccc25d400f82ee003a04bc0970d82207a238c4bd00c614741d583df074613a2237c0f117bd07de35581f688af005c77a44419542338a21ec177096a1efc1ae443b95c6363c286443783f2080401840d781ae1992214ca530e7619041dc848b0a2e05e42bd81930f31108e436891b069a233a210cee507f5107e6098262882b065c195440f9656137a201c6330c722f5a087c10f02a50fee0c1854287eb0db43374073891601ca1f8c48f00e50fae28e8bd287bf048c0988030847b164c11e428783b20a1a1eec6471c410f6e2148f4c87b317ac6d043d78bea32ca1e7c0f317410eb62a98ca687571474782419d8be63642088c19d02210e862f58c18873f0184752439d8c8233521cdc6491a450e462f98e2a86a7190c3ae433d9726372a17bc37b1ba90b561bd8c4685a70c546fd42d187460eb427742bb95ee342c23442b781d6309215ac54f0b110ace028820c80ff01fc7ba840307f60fd4511407f80fe0acc207840714510ace5518415144101fe03f8aa485431964352429d8266018a14dc5730a5e122420d8a4e851b17cc60142879e960a5a142c6410d390a0677581b909d509ce2a88c4e84b304b40b942558a4a314a129c1770f5509461848cbc849f0ddc3c1424d86fa1e0a03fc07f155d092625f8def1781091e46a824591de0d1c490424388fe018476b80171a7502ee05d8ec4848315a4069423f86fa0244563829a847b30642f485ef159108ee31f8641125508e62a984e8845b161c3c3421b9ea22ffa10bc30706da0caa10ac17f1a5d084e1658232842305dc1ae41e3808605a20ecc5ed15a5075632c83090ed9074e28b83bd1af906ee1de8178836f09c462441af835a1a9a0d5c58d0c9618b20c8c515167106160c2881b06d620620c2c37506de20b20bec0671ab505e63208c4282bb2ffc1f4415b85960e320a5c05317b905260d2804b0345051e028804d034d042e0858d7e828b153409984eb0c7213042618dd10665050e2f98b448283)) (q (ReplayFast.packedGroup 6 0x9c4376457382da152c1e383590ace1574459852b0d5e27b462c44f9912e1a143c18cb102f21d1425984d503ea22da257c64918b10d66328868f02da08ec342893d06b21524496894309f215742b38939116624c459a84b30cde06c434e8cb10e760edc2b98489095e250437a889704e2181c66446f582322bb46358f1e8d571b041eb88ac86b30f1c0b68295094a24a44a186af1272123c1ac86ab15550d662b3852a852b15740b641dd891e2aaa0b6c651125a01940b68359052a17c40ee86f5116615ac3f08e970e03128417a861a8deb143c26bc49d0a9e2e0a1ecc557013a38720eec93509ae0d6414a816d07b223dc37a84b50cd20e0c44b883d11ba05dc18481dd128209c43df836083bb01941c180151a121bdc1978331025e048476286a903ba363237bc637061e2c3c6c646f5927a225c45e86a503ea1bda26bc93506b20a540b684d70be20f6411d88f719c21bd449e8939096a17c43428ea30ee6378c39d8733076e0a6a26bca0900ca17c424e856305c2185a1ecc359052a05b40328a6f05d617c440381c91aba3a5a0b6c92d11ee0f6449a806506b20a542f88ce111ee1c0c360870104761a14385850f1c4e33bc45983070ad61c340fa87e11272196c3c186cf0e8a239c195814f0232135c0b68c910b4221ec6a2858b17f51c366a389368e1712d42f886c10d0a24e46f1877d0ee60edc395873f05351c0e47b829506b202d41ecc935001e20f205acf4b13a202d43c981dd07b20a26164828887b301947a589d119961e4c31785f107b209d461d86168e030a5437e83588dff192405f46fd893a17c430946fb8b263a4237cc49d0be23d2c4e886168def065c10b46f586de0db443b46ef86da209214ac651125a0a541ac823b0dee24d447b838311ba1bbc44b8065127a08ec30e825d000e1be473a830717b619942e285ed1e163a5a377c93511ee1a14377865f0cb61b8437a835c8df30e0c36a88dd112e1be421e883c8df30e0c46e830919c217b45ed89408def13e447b46f582ea05dc41e80a7199d1bbe27c86851e9620f40bb800c89f30dbc1b68371112e22f427c883c8a632c5c10b44f98c923d2a14ac92d126a23dc377835904761a1425a893d0cca0974003890f06d61dc43b9865b0d761c7c37089430dea237411284f9112e0b3c14a81ed0b3e07d426e88bd08f2392a27cc225121e0dac34287730e5212d423c85b70a620f4c5a18345126222cc09f84f88deb0dac18486f517b6225c1a381ff117914c603287e10d0a158c1c5867b0a6220f237ac30915720d745ed826d02ee225c41e86f38bea029c15746f1844a02da377c23b06b223dc2f6868504ba001c5058ebb0b263064642822504da243c1b5865b0dc21bb655c88dc8b4f169c3a546e385923acc29d8ef08dbf14bc3de835486b319441ac469997e21a646c6435986b224a22ecc36f1bbd1696368861286b3176411d88f706b224f42d283830dbe1b8c49988db061239c45ed88908dc724b425a8941083a14bc3988e710eb21b8a2d2c935127a08ec376892d0d0a12d44a0893f0b1e1bbc2d283831ce2237444b83090eae0d52377c58f15591bb62f587fb092d1b7e2c983a115c616c21acc93511ee176449e86df125a0d6425a8941083a14bc3f08731067a1d642f986e386aa225a1acc23b121e12d4342836b128224fc2c7841d0fce1f1456083590b4a2b2a36fc5d90db301942f586130d2a33045f146d180ca2f8a2ecc651125224b44a1893504761b4447b893d077e1a1436c890f0dbe1762224c7710f8a1c1c22446df86de0db412e8e750daa225a36cc3bf04761a141b585d98efa1dc43aa87070cca10742ec84498c0e112236ac1ff05c60cd4137826a8da3194400386c594163aec571823c8d87143c6f146c186de0dac445447d80ca3a5c177847c8d7f151c3238c588d6f1adc1b38ed08d6f17b421685e48d6b046440046b38a922bb2357c92d0bb624f2355c56711651aa60328bac8d4f316400346a59b6a24b234bc51d187d1a4609084cf80ca133a342c6970d0a194448746858ca2019434883870d4a1a5c32a8685117a19241868c35065e0cc402888dd06962504430812103f6374426685990c751a9632b865112691a662cc8ebe8d2f0e0434846958bd61852348c6590d1f194447b43b18a922dd21d3c2770aae029c34783a70762303a347c06500620d9c729468d8be22bba344c657159d1a1e1e18238824b019409a81248d0b0c7c071467f81f62e42032c65100c9063e1de818e8cfb0dc432c828482c7058c1cc44a7894e0cca33dc37104a519ce1b8843c8a5b316414b450b8bde178a1fcc3f9150d14062a38b9489ef14b421a44a78c7213ba227c6570f0502d605380b488630dac1ae4067827235ec77f40658fbe019c03287fd0b7a16dc402439f8c82367a10fc5f30fa906362c985b8830f070c3d140b18bde1e543d040238c8e318419a818d0c3a18e431b83110a4e008c6e8839f07d6019413485b505e2001a011c4a716520634293852518c218e41d6821f08620cd410185050a16008c30e80010ce602c431f8e5b089e171c4aa83bb030d113e0c6851d0a4e19f4498443198c218dc17886150cc20b442d841878a4e122c22781870862213a227c8a908630e14178863d020218620c3c6590f3d02c60008505031a149c19a820318c218e41d6850b0ce6) (ReplayFast.packedGroup 6 0x194238447b80ca11ea21bc065086d0f7e03283de84e7019413946e780ca370a0a2c0650289020603280808217019408546b580ca3432355c0651c2501c603280708d4b019463f403380ca00ca34ec0651eed1a3e0328b9c8cdf019474b466b80ca3a6a315c0651d8917e6032887a8ae701946d244d980ca13622a2c0651a61134e0328e66890701946e2445580ca3742224c0651c310e560328c9886b3019464342f980ca319a170c0651855071603281c484770194614410180ca04020eec06505c106ce032877481a70194069403180ca00c20c3c065157500360c382f9001a06cc324805f12720a1c41e81b506ee0c342b5823b0d0a196c37580650be20e246478395094237aa0d9c18705f2003411d8685089206cc1ac866b19de196c3508939125220f40ee81b50122134c0cd444985f2061c006823b0d0a06cc1ac866b0cde1cec49c8e9510790d6610f85670ab1061e02f824106b200342f882f919c222cc11d8685030e24e21acc2f9047624f41ac8449116e0dcc3764449896624a4459868508aa37921acc93d05f222cc0d9835912621a142598de512510d661bb883c862717cc19e42f98a52243c17c88bd0ae6017a17cc2f9127a003402f86490ac202fc41e86af126212cc1898649017e24a438e870706b219842a289350892225c048844d083a1b644a04449986a3a6419e849686b31d1c3248c591bb625020eec05f0d6a0772189c6b509b90be649e800d00be32dc0e0855d06b2158417c845510ea24a4357855104761a140ee8cb10232143c60b8589011a12242fc42f983821544324812b095e087c4608803182e0c4c17c850f09050d6603280bf0df218bc01083890ac6363406983671629077611d86850d5e35a2006c00d0ca224b20d9ce4d00bd0036328800c82bb1664727400d921e00340ae805f04761a1441e893906ee294c37381b306b2250c0da8e77112e3a6412e41b38d0a061e41e8377036a2cd201dc5bb127d003601d823b0d0a159c00686610aae154449e890f128624a43578939126a06cc12e81dd0b761e1449f841b083a30644a0400d921e057402f800d0022061a1acc5731c4d061e0c3805e801b057401d856704761a1449e890f128624a43578939126a123c25a825d036607743b985f90e3e023426e81191aee00320eec37306ea22f47a78cee83671abc12e8de306e60dd445e8f4f112d05b6354875a82bb158401dc68502da00ec459890f107a24e41bb8a53036a1cec2ba403b926200ec2a7805f02da24f411d868509660d644a1890f0d5e20f412785bb0e3624fc26e815d1e3505b601d85570aa205b201dc931007606cc459805f04761a14259890f107a0ddc34e81190d4a200445e41b3807605b402f8011121e061e2b98ce1117905b629588b3094a0f1c4a189290d5e077449c403b80be08ec49e818702da24c4259862b0d0a00ec4878941107a22f42c7824f06a6112201dc065096610fc2b786850c920c3461a8aed0cd619bc32d86e70d7a250c487883d112e0b3c73b81b103660e2401d869d0a1e399c2c4403b823200ec71e83328cd72ecc41a837d111518ae2f686630c920902303c8bd0ae70d1c224c38711b905b60c3893d02da0d662ae823b0d0a24d44a1890f12521abc4a0883d083a0ddc224416d82da0d620c3c065127a017c0c3853f0cba18cc70f83891cce180428785730626029c2ae811a8c030194407457380ca399c0e0856301a62d0404e8c1708d210ac5dd453f95da07640104187830e0d6227cc90f08ab0dcc45e435980be09061c380e2830f019402f8649186a198c0b685f70ac60e240e280d302563de20b6c05f000e057618686490ac60574505405f8ca224b40b6856702da0d6402f818701aa15242f882410faa1574347823b0d0a11544988939128220f445e84b30b1e0c1c08e8c650e2e19ac327838311b911560b6835900be157445985490be21f5434781870dde08ec342892f1a3e367a0c3c16d0ace05b402f854906b209042f88663030e02d43ea855d0d1e08ec459852b08aa250445e889704e207d44ec8dc91391115645d83070c0109060b6856702da0d6402f84550dfa1a3c35585f10a9208ec34288b3126212cc34e8f1f0cc5035603285f119820354315829504ea1e3c591824088ab05b4347805f06b217c411d80b519c20a5444b89411aa222f214ac5f1085a03541648eb280bf24b40b68567052a15cc29f84f906b21a3c11d8e7108aa19a4459823b0d0a249441d892f1276224c25982710d3a017c08c8c391a3d15ce29f84f9078e0d640b685eb1982159c315855d116614ac2b9860712521abc44b883d012229a2303cd27015e03b430b457380ca330462887871b8914fe0b6856702da0d6427c81870aba1a3c11d893d08ab0e0c3428931128215cc46e84b30b1e1c7c184864f0ed5061e032854b0bd6330462c862f0ad2178474b853f05ea070c77e8187034a115430b44f98d1e05b411d84f9052a24f42b386850c0e1bd61b5837110691bb634286078c0e1e0a315c06501a2032412046078e3615ce49489311cfa24e227cc68f02da0a5449e86ed0ae6159c360823b11661abc27c457382da159c14a88b30ae61bb434786c104761a143c18941112e181c1858bdb0c56390a376c16d06b20a542a585f30cc6159c1e388b30a561abc4f646078d0a1df45b5890f1282))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c1ef46078aa613040c383df078a13c2300c5970c6a16541ef84ea8bf70ddc0c245dd9e0613aa2d3c6610c2914f61128479168514d6112852d8b6616dc2ca8bd286bf04b41af44ef897e13ba12cc1c104b1049e0938030862f0c5c744452787c616d2277c6471bde2ee225cc655120912c635a8e82882b12cc08e841509b5042e08584af82421aaa222c4c70d55073e0e782ef07310d86247879e85ff0bc43fd86190be21e1a0a2c52502890a662f88b80851f029c2ab81a484e717c467040b38166029c17f424185c6146a117c1c7140e09ca081c309016309c4058400d809a082a000c00d168e0002071c5eb045d000603d8381088a20f4120889711ee24f403d8001001a2f9c49480e3117a180414789410706040c46e428f860e02441b7858f04e20a6414786b906c21d540ba81770bba24d420d84b882072f9c47b863f0bd62d1449a86c5020624fc498858d0c9a12dc3dc44458482225c47b893d00f6000400686470aaa2f9c62c89291282008c45e860104e22f3c147c58f0db61b743a286bb0eb2168469684450bb909563aa835484830004738807a8207191c25e8ef10d31038e006802300f502c620e84b702ee2c7c29a407b80f6243c30380b100f724f4000800d04aa0a3c45e88f7048218fc32386850206225c03d883d0efa196c5b586bd0d9e01ac4a085eb168a3014117407b912e23dc45e83070482243c342855515f624c4071834d10c2066c49f858d00f612c46fa419b825a1bac1128c531dfe2f242db4103917a24e447b82410c7e243c3f086850be60a3441e865b0d420d3443082e7067a066c2a3893502ee30f408187ca833724fc07188bd121e18fc3428939107a1df43958ca912622e1449a84bf0c7e196c350877d16d61e0c0da83070b1a37cc0f6832703360234154826d179d0a3e12a893d0002003448789390c7e0a3c41e81b511ee0904342877d16d6149c2878b34851f23dc2aa828d167a12bc44b88dd051e250212ac00d127a158412a89310aba20f449a88f7096e18fc342867a88c30a3432385550a590d761c4807084831b041468460845f1b8c34c4001801a2d1c000400b85de0b740694001801a0904011893d0d0a18fc000877d16d6002c41e838311ba22f43f0834910c217141c0866f11ee0d740bb85691269008e0998023045d0006120800b001a000441e837b1179000633a8669000109062778aeb0b4e090429e45a7816214f62778aeb00161184277800d0d0a24f431f88f7128620f43be8b6b0a4e038c45e853d126a05dc753453d8c8e12fc2a38c3f18b6048c09883fb0b7615cc169893e8a4f04cc61f893502ee0d7459488dc89df00342778527121d13be006852709de18fc287800b001a20f41bb8525127206d43428b3489df0034293893c894f383c1c6447d89de129c26184c1040a07f4018446785ae0b940694461905e1bd447843a7818e074201dc56b01a5002e01d838100150bfe2aa8c3f09d6130c579403b8016003401d813d825a04f20e2c3831eb219ba0d3c09d0ac619ba09ec5550c8e198c09e8555097e130c0df8a9e827b155477f846116fd00ee005800d0aaa191c331803b0bee04b42aa81bf034604f425f84c30ca504f62aa81bf0352385c32386631dfe2f14773804f0c461aa42e2863b045e0e0c18e40b38aaa30fc27584f109861304381403b801a04b4005800d0aaa191c33181bf03520a941cc40338ac611f2005c00b15d6149c00640119c2e034c0e28b9f0bf5002e4a1890f0066002c006807d0166004414b853d15f624f431f8897126224d41ba84b70d12106c60c803a8167250c4878033001a01f42aa812d1c2e191c34280b30a1e314c1218639098613045e286a507960ccc0278d131cbe06a40d889291d5a24e2059c033001a01f4342893d0c7e02cc72f8929007e24e2059c00b01632c9c006407d825a15540e08525035216245c482428067250c487800d001601f42aa812d1c2e02c400880a718d6069c0de817b127a00cc059850f18a6090c26083c5074e1bcc1568389086e0bfa059cc6b03621a1449c88bd06e6119a019c555014e069c0bd8e170166200c0fe803281630034005807d0aaa04b470b8afb0c8e02c409e850f18a6090c31c84c309820edc5e283cb0d4a013c0608929127224d449883f1128104f6006807d15f61a1449e863f125224e449a8931091e383439a803f083a05d41b989410f5e22f2058c55502fe04f42b480b11a6d01f609685550c8e070433185250b123de42b1807c8a7b10b409e400b801a2d1c005406d9dc20f2a005c7e10dda0034342870b115a344c49e812d1286396c0058929091e00fc3bf850f0362314c12184c10a7a3a4c1e5400b8dda1c2c47b893d121e0974003800b0c6a3a0c071400b9286003457d812d000e155462984ef1792002c1db8a0b0c02225c33282cf0b4e3242005cc6b014e2ba43f4806d00150d7e1af80328e1700342aa813904ba001c23d84eb09de2f247b28e248e070f2c37cc04f15e51bbe0538af28c03180445e46c18d8223c41ba88868ddb095400646eb8c6a3a0a23ac6350c7211d2300c1f5112d09562aa8255025a070429e81a280bf15ac337400d80be0e0400645fb8aa21802006c651001902be07680ae801b24b4328890f0ca2017c006824080cb01942fd45d180ca1742266c0650999174e03285d288e3) (q (ReplayFast.packedGroup 6 0x14405483e70926192406283e30d6a1aac23284fd098a142454581710bda149a085c06f039e008c324800102160cbc0a581fb04060ebc1f4410b839e01bc1f2875d0a8901be0118159039e01bc08583978e02017a17ac2f500bd034606884928217008c037810b000d01be32480170052030c0668c35002a3cec03783cd0445042e0e783971eca0cc4028810b03c2076c2da410b8c920cb40854751986a00542fa8cba872f3d9419741598706056429081ce82b3056425281cf0ea20e5c3c682dd05de209c40f8023105a07ec101882f075e206c00043af8c9213f41d7862a905f073c2a283e101a520b61978267061e08ca413c3970f1a073c40f83e5104e07ec101862a904f1e3419a8825865e04bc2a2481f82b2129401183c704451fee1e387fa8fcf13fc0e74751872e1f9c3a842eb85d60cd23f3c3970f1a008c0ac84a5039e1f9c19a833104060f1c000854507ca0a4a3f3c78d039e19241358051065a07ec085439782b20972175c1fb0fcd05660e7881f05e20bac412839717ee05647674825903e05f617a82eb039e184402f405380a605f240fc3990392308c30c481d8b1203ec5f684810951034606880c905f51f8e3f1887090372c1c5e383e987d210642068413144520666b58ceb19d9203e2c984459862111401847fd88160ffc54e47fb894a088a3f4c59307b91dae0958f248e8311fc3e843e987d210242088a2e8d53250c494848f1271073e01181ce8c7b014c04583a50e81184661a80148b6f35ec27645a985e21a522c2c07f00011266559895512c612644c0452781ee3a3a237c5e30bca022c35443e99556105c51241cf839e0fa417fc63d15ce11bc28d83990c32120417f43e9839e0fa4553832f17ee194431c8649092e3c4423c43e9839e149c1f482f103f616141c187e68b0b0bc47b1876a8a4f19443f481cd0a5616a21f4c1cf07d2014473883970412009c08043e98a4e19240e783990ff6201c2c283e900a231dc1f1822287d3073c4038e7900a216dc2438209005e0fa22c2c6110b091fee328852a88a7114c734463d866a01140b0863d0fe116a659485a88b8326344a085c113111d5e23787fa8b533a740b74527870634a21f1ca5907990566594830b1db605641a243018c9230d418685d084470a4c00041cf839e0cbc19a812f0446058477180790ca20e6412f83008447073c5fb8651066a04bc197830f0446072412e826b04ce1e3416e8b910c5608cc1f18f648447073c5fb86510ffa09720e7c5a9040607ec0ff82230a362b9c0e687e90242073c29380290065149e06781c4844716a432885270002088c0b080bb06620c0623c80068447072429582030c3a001c180875704d2088c06983e30fb62c1a3abc2dd04b6034c1f185b68a4f32fc328852b0b5205c42938269068634a2293c6510b520b74177825b000e080c295861d06021d5c35a81710a4e2fba402c47f09251ff63c680330a5634a23fdc335008a05843f8cee300f11fa6198810f02d10fce50d83f314391f9e109826880a7014c02a83348fc7218c20e88688fc309c444d47df9096241c474867312e51f6e24087d08fab122c4aa47d189261f3e6b783988f47058465f4391897e1e8c1d2854285db0bb405583908f8b046414246298c5213723dec089010a0aba3ddc55305391ee60de8f788f6f147425e8238886305dc21847af825a387c1ef831904ee1eae0a083688f4712fc6b0479580a234423c7c2af1b120ac2201cc45027219dc03342ed8be6031c176840305551e26248894a85870b0c119409b8136034a1cdc64507351e1e292822e8d230c3434847018be21c0212cc52504b107161c081c48a7f155c29f468d8b2e2252270c49d0d1911ee540847a867f0d8c270410f867e043a129c65904a51dee32b8190873732e41cd42498c8e092207fc36b01fd06ae31f81aa8ef317bc68147778c86373a3bac6371d8215123b6c2d704c9138e31d8b5109c63a7a3b5c78d05e21da631e8101870a040430c43ad82b614b2093c639075a0c3c09380bd0a890c062a28300899f01042ab84ce8ecb04b42aa81a28ebf1d7c418837711e51d7e1b58371106d01060df8040899f06fc71185c501590c06315802b099d0a8e15183008d231a44400475d840632723abc173020a05c23a9c61d1b02061a118c23104d1120e2b5805f0386120a335c5630cd6120a3a8c26b04d20b2c682474f865e0cd409a8544824b151409283308dbb1b74155474d8cf630fa0f1c55515f604b40df81a903c6068a149ccf3052628842048a288e97147425e85530d0e0f7c03141b782ee06da3a0c545024e0cc226bc52509ad1cde30e833c8e57157432947298a3e08ba20ac37b08291c562e2805e8627187418947138d6a16ca388c1c909051c3e028880080e30e2c2a6852500e11c3602181a88e170b94381c07704d51bd62fc81a88de7187430986d10c29054626481508a6314c43c146ed85c62122371c1b5165d1b766db82ac8943128424d80d284871534323812d038214941218589150a2e240d446c586f6355a2fdc6e71646034a0c2c1850bf60dc41be88848d83006405644b98cb212e235eceb30bc9020e29281cd01050fae16883ea8cf712fc2a383fb020e150a33ac04f035119a62f586128c9b1774018413b97fe16c2093c13b024d188e09782088c0f154c30384eb09d2) (ReplayFast.packedGroup 6 0x2c4786842102660024081838b0aba1c041cb4103800204642ae8209030a1b5408181ab10ea137438b8b6b087316f421c4421816204bc00484210a6607fc2f782ab04ea0e32210c6510841120e4b4895d18ca25ea21cc909109a25d410888ea808f011c4aa4251824a241c42588e904a225ca210c0070dee120c19740b1965202c2181c5fd0d56000408688b317ba082417f8302883f06144a78985120e212c4b983b502ee107430f43978ac61b9c06984a30ae102c632880b0828b246c4c2890711d229f445140b18e8202c40a285fd0d561414004818500020f1c1048397116614ac19a81ed1b922a6c28484d5076b16bc4c243978aba02c2181c985120e228c4b4898304e20f5454b4145897e151c210850081631d0400485050ca202c40a2818502061b540d5887511fe176c4598cb0828b141400481850e82194405881030daa06ac38083c7000205140f682eb0e861d245b587550e3e149c37c8b0b12da227467888fc8207253c4c28907109623a44b988a3020625a20a2c505066618e431b830f0622158c109843907de0ed4018807500ae02bc13140b18e821414328870100121b5447f8185028a0e5c000863f016207b412a83bb129a20fc4a381b51c15095620f85bd0e8624244c4897512a2095445240b18a0a00240c28333060616f44848989109a25ac4ba8951016222923a0c6510ea21d043a78499878e0004459852b094a12623a8c529000e1d3e28286f709060cca3a0c50506621bdc394cb47000d0e5e4a78907109623a44bd8973114602441cb4701901a1e5c3e987a50fca1f343fa46fb8ada3d7c3be43b38b7a25f213bc54b02fe0da41d982770ba11be646b88e9110623941aa88ec83570494470895912ae257c4ae88fb0df2202c18486e103551be64708961113633c447d441f8b4232442c68988808b107c02246d58312223441c88d91222245447a89170206247a355c6590caa242a354c92110f2246a34dc917001e244a315c6171d5e17822b6c37706d620ca029ce1700a503062f185e50b3210d2025c7790096030224dc0170935127640c8000893700a41e68e8c890717ac30986490906038c24e849b0ad9120e3158433090518ae10181fb198218aa23bc47701a5140e0958a1303821d74281467b8b2619de0ad85b2839f04cc28e833503f6073a001c5ed00062bdc37d463d8ace038a2dbc5ed1589102e61a83890bd62bfc309864918b21284186800918c617ac30985591676159c29585b71a5104ee2cc813a87c317b460243d187a21d320c4c18907c222320f5c7ab03d605060a08d2e87c306241f043f9941a2a0c20583f88c43164c6418ac90b65184623f8eec8acb1be402944998932082455544219c7210821bac3750ac9175e52d86128b6f2b9c30a45af920e09c445145278a4e23e2067cbff019e3952281cc17054602b4021850280a70c4402986531c5d0dd61b7837511e91596444836b1119149e48888df113233c44a9450992c21f8447d4503818e08c227ec92106d6243226ac77102f232c43a384d4898b010c73f44838b32325a232c5950b69111603b8172885701dc0e5817087c7144c4ae43e186ee20821d7cdf70c422aac1fe8aa4872f05dc34d42ab9e8e0aaa104c2090446257217fc7831b160bfa196cc910cc90b0e13582c304cd0bfe4b089531cba25b2175c2090b7a32444c442a98bda1782111c3b9077a253a104c3bb077a25120f0cab30d51073e19886370c7213ac2db86610c7a17820c4c37d06ea20e20bec5d70cc9058e1e8867a81bb17dc5a24053861a151406e805282b321d4142414b8fbe2572092c6570cb22402029c63700a61512085c7eb0ff214443f740d192c623bc4278979087a2432029c42b17e5011e1df8962808b0aa415885ef17ad0026004804517ee1e8c5944045808a0bfc00440458012011436a8756808b002402980bb008e18440e78521008a0cc42a28ec3000d0116022800881532ffc286405380120cd4022c04502c21fc43088715039d00260298b3d0011014e00481cf0e5200240e78053015229bc24140a980a600240e781bf004604ac3b5816918d6140c3fd406f8e9e07f4102812480a7014c5b2800880a7014c0e7861109060022029c00918c6014c000861100de034419686770152088a037c32d061a0c4400481cf05ba0bbc10181bf02d2062406982a30aca155c54f4053942600260048561039d014645185c7115100260e785210706073c0ac800900a20e5c61a8ccb002901460be800980de008c0ac81cf0012052c0858c570e82014419a833100a61194026854507c20bac604809f0cdd01460f08051170e058c00041e18296073c197830f00a604bc315800107c21f440b1c16307d1042e0ac8009029601bc0e7810b0662014c00087db09fe0fa20a5c089010a30d400a80e90ea1042e0e7806f07ce0024011814b00a22e1c3e8832d00a2042c1f28649036608240f0800109fa0fa20a5c1cf07ca2092085c64904d6014419681fb088a16bc134400980de008c0ac8805075e00241988053000202a63f383e880130564011806f100a0ebc0048c57021602a4028814a875f005c042808b02972e1c232410b98ae073c197830f00a604bc31583e109261194076866e801301bc0118159039e19241f383e50926042c41280a900a20cb40a581fd101e2f74004414b865a))) (q (q (ReplayFast.packedGroup 6 0x23a2107c913123624644888d3f1229080e42b881510ba10c443441ff807a164c2f785e3058e1d8a0fdc009075a06ea0f5c03d04b9076633d81ba81ff03fc4a6415b9b3a257209cc5fd02b604e20ebc89d0122251a0adc15b028904e648d813910b9073e476834b123d06ee01e849682b70d2c2df88ea828300f42e1413b90b2235c1a588f4827316fc48e412f90d6219c288886481ff14444a340d190d2219440a8857087a216201ec03d01a20c3461a86491d321a44631875d100200bc2ca813b0602050206ecbff08c90346328803d01a21bc409740d1825e159c01e800901a206ec63140d1801204bc0ec81d701fe04cc08c818501a206ac06e40ff80120614092812f0a0a07640eb81cf0bfa196c370813902b606ac07f415b8a0a04bc01e80090b26056c7b385b907ce0f9464681eb061e0c443ba8de108aa01d413541eb8c920ccc6188454839f1414004812f03b2075c0c281cf097a147407f84ed066a18fc1db81ed0f061d1419641d98ac204ba0ebc56b071a031c45c8c1d1d0906ee31b867681ff212c4c388a3076a25ec48d890711d206d416780fe825f04bc29a803c8357171c00041858ada20e41b888f482b31d7c128412f80120eb401e41218c9e12cc2c7839c80cf019c1c983f8816f148c5754067943e1ff41f9403d8ca202dc1c380b7061a3a8401e80b70c92019c2f886630a922f841868c35024220040a0802f0d21048605b8067007a2f9c37f840a80cf02dc1868ea1007a048403380b70f5a19240ec4121816e3a6403380b7061a30d4324869106620574727856703d5019e05b830d18c602dc1868ea100ce02dc186800903120bfc09086a906620cbc08c8b0902ea04bc32a85c0825f17f43b9871f0906083c0ca81d71301048603380b7061a30d43488331005e15740a0406780ce19240ec803c80cf02dc74c803d0c920ec401e80b7061a0cc408c8009031219242db8121025e195c4598066825f25d44bc85bb12e504863248ccd007902de01e80b704e6001a05fc90d11522f6c4c640b7807a001c2f880b703fe3a847a282e707ae18dc18782890c560ac205bc03d000e17c43248159071602fc59282ed016e2fdc12d861b04ea1282067c5f1198217ea05fc00702b2061401e82ed06160e2c3248121025e2fdc0fd80cf017e2f74000852b075e187425041859652056600381590c92002401e85f1164a06ac17f818483570024638803d0ac217c4324838d17e2031c16f861708a631620c2c5fd028a0614175800082b306ac08c8007007a056414a86ab04aa0bfc0048185116617f41818001037605120d5c00904aa0bfc003803d02b20a5418185fd028a0f6c0c2852b116600040d583bd03da080c6e483cd04250c0e2fe86ab11f6238448985090df5084e3558a9b09aa14220d5c03d0a920ccc31c830f1d1615a4109854500ea05cc1318e05072905660d5811904aa0bfc00485fd02b106ae17f825500120614003874f035621d40a58125116639ec00041ab8356244a17fc00705db2f9c01e42eb824a18fc32d86e10871095600386ff0079037648d8907109625cc4bd80dd0fba2aa20acc1590ada095447a4159824a1e0c0ac877284eb1e5c3f587d3001e1fd212ac69b107108b62de800084230ef400041d78b7625f20acc71b0e6605640eb820f9082210c632884683af075c007896518ca25c20ebc957170a25620acc8fb11fa31944814139909e2434477821112f1037648388e9086225ca029c4b50d1100f601e8e4d00a5019e0ac895f12ba16ec4b14053807a3d3c328803d167a0024029825503da019c00085fd028a1aac1ba81d680cf04e412a81ed041e014c355800906ea019c2fe88b301620bfc0a24067807a318c18886390256014c0338a810aaa13ac72084c518f2194c0b48569045a0374373861884ab284c01e420f807a2cf4281803c80a700f47a7803d025600f4107833106220cd4101856700a6198432486391de211ba09cc03d02721554031420f807a192410785eb16363d3c071420f84aa083c328849884ab00f42a886490aba23042f7812b00a70cc419a820300a5083e01e8649188a04e40338a8108f615540ff820306623b941e585651de212ea0fbc48d0f1100f610785670ca207dc107803d061a3a8457f81fb03da00240c48255070e2c241098c790aba14ac2fe83c7016222cc4f78a9514f20bfc19c88e884ab07dc107803d0aba09541c3840a84ab083c2ae81f70931083e328820f03ee15643308649000e2b84309420f807a2bfc1868ea103f620040a086490d4d07de593803c820726144c183b51acd02c610486ae808b18fc5d8403d82063a8401e80b1067e3d1201ec1031d4218dc29985ef0a16294455b827502063a8431c81ff007a192402282e50075040e01e85670205075e57e82ea8207040c0eb803d0162192431e86510012000420f85bd1312257c4ba89511c6225f20ebc5610079040e0998b29007a02c4324863d0ca20004004841f1872040c2de891c820718fc35582550776226447c88df12a609c437d40b1807a1484003403d8ca21084058812f007a07fc750830f05da001a01ec0b1026610840978119001206147868103001208d4324831f116614ac00083c7041229a430f83370616083c1a8830315361b4c01e81d7052207da30fc2090bfa051435581790b5f16f44af4103800e) (ReplayFast.packedGroup 6 0x1b9c03b81690686098a16bc12d043e140210ac31504290ad62928607043a0c541c5834509a60ad2132c26504ce01dc60042b58a4a055415a42c9844a1bac74183170b2e0d7a05fc54d0a4a087c62e84f109820f7c0ed8d2b02ae01c462e84c1017e317c75d85f684b315340e0812d0e1a0962163c089010a0ab2113c54f0a4a18042d982270c0d073e11082d704d1015e10080568197029c065855701920f6408f81ce819717d457d80cb00750aa6110876c854f191c7a542a38bde300a02bc07500ad060617385f50716128430b40b5870e02d209bc2a304c60894233812d062e0e1c0598181014215a409b41818aaa04b435a818085473964112831700ea1ad42aa812d070e02cc0c0c3eb0b7103862aa812d0f7102962b1838b013f134c0698467013e15c202bc0a502620f1402b40cb8aae021c01480cb019a3a340c083cc802b038400a429d890e16c2070c1c30bda2c44139866e802b0e0400a85ed0aae0e045ba839916220b1414e80e1023e0aa4213868e853b17b45888273047503860708652852b0b8c5b242778ca6047c67f411b82363d2416c84d2828b19641fa41418282051432942738bda3d02128cc5904a20e32129c58d0eed035606a80e10c6a1ada124c5f50a9e198c317875a843f2f14765414b8c6a052a10ac21d1685084e1df84dc82670894099420f8c8e17ac5a280e2840b0e0417883831e761da20b1c52502c61e42101c1f50122297a0ddc4b7037507fe69481fd81ea12a20fdc54707210546016815083d7164c64141df89821a1a0ecc485087500462a8801083ab195c5fc41cf9c2e1bd2037c06f177106ee1b88252836706943e381a883433064663865d1de106561dd800083133d444de4185808606820c0c0170bf23a4a0b9c1290ce905be240858882d712f428e85d2829714ec2f041378aaa006409b8af2828f155470441458d82361a0a0c1c70aa21ed209dc1731eda05a209cc165098904be0a7816f189601245264041898a0102095c58b03a9049e0b5803081af1a0c06b410389921ec431d40dd928a024444d40d18242040a025c04b03d606ec1898bf7061600f43468623066101362c98c830b26013431d406f807a19245e0404d8a76331a025c04d061a318c025856700dd031628e87f6817f000440c8bfd07d20002025c009009a0c3461a864901ba012c197817f0a960da40ef81470ba213342ae88c50bbe0a1c13b82148097013461a804b01a2081406e81fd099a0c343248801095e06ea025c04b01ba013401e8649031203142a481270d0215742e785e71002046405f81cf0caa084c2e48539073d049e02680dd007a092457f40c58096062406e804d061a00f406881ed161205d409c85fd0aba031440081190b5a173c0e781270caa0654107412792b625346dd897e818b04bc438886310da2194740886680970374026830d0c9203143d085ef03020ec402582050255012e0258802818b013406e830d007a192406285eb0b86164c7a1812682732c9c02640c5809a00f406880c50e1e04aa099c5930ec504ae026803d1e2e11ba093cdcd198d02fe4388655017d04864a78973083a261206ec04d1c9a01ba05fc86510ce04bc1cf406f8c92013418681bb00de02fc01e87ab058e30d406880dd0365034657f804c817f2004026406f809a00f457f8801061a1e543d5404d807a0344026827304b90136037856701a201bc2a5804d017e087c0f540bf807a04840ec814b075a04e4355812f017e2162090c55d00dd02fe42b886310da219c432887106120efc090406f801201ba026cc63025606fc19a83110732125402682a280df0344324806f04e602fc2f98d07094e15ac1c680c7058a2c7205fc0d100de09cc01e80bf030a129c57d85fd028a049c48b88f51222244c446891f096a107436f41278bfa0dd447f87710efa1d645b5852702760d2c37c40bf81a201bc139864901c501be068812b0266155c70b80bf0dde00b403740bf826603440a08125007a0dd409385fd040605143be8b6b0276172448688ef061202fa09dc85710b221744298cf110e1049e09585571c2e00f40938333018a2bcc0518ba70e2504ce0688141030a00f409981fb03fe04ec49041ff807a160401e829483f717f4092887310b22174431886510d621b41b583bf0f0a19ec3f14133826603440a08185025600f457d8a810aaa07fc23e83b703f60a54092890d11de25e427e8987131a25bc184863f1cdd0a562e485ce83f721cc431886b10d2219c1f88870826700f40a585fd04060514099812502820dd40a585fd0ee21d64101877d16d6149c37c803d069607ea101c67b028107ee42b885910a633c433d88708297052c0684185825600f432485510382305c0d1872b06220ccc15380c4829700f420141339242172442e40d183f604cc0a5856701a1052e2b58f3b0e22017a068c13303f600f42b08185071a031c162820301a2052c13ac5cb0001084e7288912840715ac3dd829d0cc22c720acc1e9051104ce0048133007a168a099c03d0266217409dc5c9123504ce01e81fb028219ec355813b026617f410981850cb61b842b38202826707ec0a0867b0ace00f4099863f0b9d04ce0c286ab007a04ec09985c902b104ce01e886d0c7e1df45b5820302661a5a12ac5bd121d09462f980c705b60b2436e82ad08ba185a109c34b0b92)) (q (ReplayFast.packedGroup 6 0x2612067c38b019e088c58c41458ace190c3288051114613bc4b483790a2a0e0c35f89850caa088409682d88277087c3288051130d03463288051119e194402880d110d9038e183864317b5034610f86510c8601444518973130e0de409d85150dae25a43238215070e1d2c29e80e301a104ee02888a30716195c1bc814512ba12d412a884b04c215ac06985f900ee1f1409d4261896a14d44b489830c96336c1ea8b2d0e4a1c9c58c894f0e321cf41db829a84ab12d432b86c4828b014445183830cae0de4321822108c22bec483853512d2260c25b8b37028a1c92110c0511236212c5f381b51b36253a10fc5cd043d050e0a18ca8843f087c328805110d906364258afb12b904361128133031a1974243810c843f0e0c3288e2d00a2344c467821f070e08944838659060e196c3708ebb076a0d6a10fc605000d08761d1850c833716440cd41fb8ae611a2028c6510096194402881fb1e7221520fdc65100a218fc1c18275070e097442c86d9060e223c10e8bdb03f508761898496841f1b6412e41fd859a0a820fdc853069a22320fcc95f023a21320f4c11d10c90786183863f17b507660d88dc6834319147a54143897a0b4c238411186d60db445a410d844a04cc0c685ef15ee11d40d040bd979a0f2c27640578fb20dcc3d940518c3a014402b8529007a02f4120837f01c102f602880570a5200f471680bd007a015c2948051070e043445a836b115d014602b8051022200041c58563072e1b9c06980ef00ee15847b183ef05320f1c149411180ae1584000852900a23ca42e38001077a14a44b785130a52378c2ae897880af0e0c02b410d86da199a070c0e110fe0dbc45740e186f20db44444057807a194407080570a7a04446ff837304a9015e01e805101c2194408680570a6a1c7408887470b1a16841918dfe81c319440ec80e10a7a00041c3803d0b7a0ef44be88d11212145c32c814281c30764070865100a224b41c5856b0dce034c03b8f630b5d07660ec821103c1076602880e10ca222cc01e81d90a6a00042de88d10db2262432a814283c301440ecc651125a14d42d7410d821a0ef427c419b89660c841cf40e18ca20384028819b04223c9a092c4370249066e212896283072bdc15d846a825f166422040e18ca200f4097818301c1015e0cd810d03b2015c62088c683b30c941b98c651229066e46683731231060e01e8e3706e638ea0a8c4d50c4a189c66985a0825f04bc0288f271cb600f431f81510ee21e0c3a3871b02e235f471d41718a2e00020a8c5c70d0904be4c0894300a2258c28b803d11aa04bc0a1c63f02f20c9c26a412f8cb20e1c4864111923a0dcc468410d92260dcc46140e192420dcc46a4057919a1f24461401f803e1ac2028c38300a201c40288057014a0144292856300ae191c035813101c2087411083df030e034c62e842b07520d0427140e180a21534292856300ae01ac05f846704d102fe0b081fd0b1101ae2b18d21098613041c584370e16034a02bc05100ae0ad402880570262149401e85610ac601940008c7500d602fc10e8221041a1c0c06940bf807a0994134821f03fa0eba035c00118ea01ac132867f04be2c1a035c03d043e098424e40658a9a14942b18647007a08941c580d3039601dc05f881d04c5015e292838b0ac6034c0e5844480a30e0c0288be701c10146035805700a20384173810d07160e1c032814f042a1474654803b051201dc074811102e10196028806501c201ac0008651007a35b431f814305bd0436173869481c301ac39440db83c226043ea8942816707a4155406b80d6015e02880bd168e0144059800700ae089418b871281672d1c00380db168e019401e8d6d000218fc1128387062e1aac0c1877101c21d1c05980c5021a0eec19681ed024b099c03a871281b72d1c02885ef000e191c01e813318321a5c28e81d8817b0b9c5db40b3968e089418b83b7065a07b4133807507961ad41d185b880a301445f38b47016601ac00340b3968e001c11283170962014437580bc80a301945a3803d00a204c405980070716036c10a856b00760834373870281b700f406d8b47000202cc31f82df007a2d1c00080b3000e0144323854709de15a41f7838707a20594272826b17da0a4a059c05100d714d410a83ab07ca0f7a028c001168e00f406d863f00a2001c03580b305bd038e1c380e280d70e1c2808ee5097e151c1078e3907f501460288535067a19840314051968e0e1c1128317030603840928001007a036c31f87710f061df435d8b1716d601442e386671d7a213c46a806b0cc904364a38955129a25240f0877a81c31a5c28081fb0ad22f640c640b3842a12f428e80c502a204ba032c19b054e066c0968555016607e41008065030e0f2c40b83a905a20a346d6800681670e1c0cd828d026e0aa407084a5000204b42aa86470166043477282d704d6059c54f410d825a2bec2aa86471bf218e4261810d0ca60a4c0b381a285af3b945f28af281c30384164c56901a504de112813683370e0c0cd8b470592001c2f886f2833700f45a38e2d15f6066c16b82db0c7e000437582df8b7a0b7a0cdc2eb007a2d1c7168afb0c7e00042de819b05bf0b7c4ba895112d6122c3bd42eb968e04b416c8007044a099214dc5f105350b7e1d9893885b704b410f8efe85b30e2c2b480d30bf2) (ReplayFast.packedGroup 6 0x10604a8041045e14940684041812a08bc072896b01fe257c18f8983114e254400988eb060a02542a8850f1b321c84367832b0232010207fc7870129039604a86430ab6113c4ba40d18e3608bc28f80d0812b260c072895f114a002446883790c8602544be88a71a32369c0a840e5812a028e00981e2812b02540098809002902564528989052e242404981e11305024e00488d080eb0d24009809480bb004c6d940599056047447040398692231a01ac013118e38d4471401f8f3a233a002c2f105ba0bbc0df800101fe00140928133151200d400f840507fa284200fca87082e283a002c039000a2bac178801f046e001a01cc005006b0bc41778075003e0b8c11b8035007201641c085690ca501660df82dd05c6044403a801f046e0bc4177803900b2155c015802d02262afc049865d0bda0172049c2dd05c6044403a801f046e0bc417781bf01fe00e402c802d1806028a02cc165037e04e402186610cbe154429b809300b200ac016817b022a1af402ec59d0c75016624a822b06ce179201cc1bf0072059402c403995d6001a01ac2dd00020bc417781bf01fe01d400f800b037e021c01480cd14da0d3c11d83c902ca0eba00fc25f05ba0bbc0df82e3090e0172002c2ef05c6001424381c4800b0b7417782e300263d74002803b0235001617782f105ba06fc00080ff03160b8c11a838f02d2043400281af006a00e4202841714d627cc551819f0f1500161c781bf00020bc416e82ef01fe004c7ae800b02d204340968129023e001400f829315620b0c35a829c803f28a45188013046a1cb450b85ab06720afc00f8218800b0e3c0c581bf0222000417882dd05de03fc0098f5d001605a408681ad16a61a8c072812d1e0e0b8c09b8a2d144e30b415f82bd142a286455b83c1052600141e3413787fa0002086c10d140a0ff4501410d882e101453d40ff8da2281c07f405d80ba002c23c80871eba04345614133890e002a092c0131eb9046e0a981b90032133a088c08b090a002a086c157175e055c0c240ff810e033411d84aa81b3002c23b40d583e203540f781f310fd035643681ef1145033e00988dd10c20d2445e40cb8026117a05fc0ff128902d6009804b08bd028e2ab8469149e028c1e640a780263ada04ac0a70f8600543e181a70aba029c04a8d86814f15740e385570f8617d405381a501b2092408d40b38166035447740b391d2171c46e40378f4218dc01b40a595ee296c3d48462813f07d45f54095804223a2049c365190101ee0638be880cf00ac00c820c8027187400980518ca2012a009c65100a2004c1c1842280cb2be4059401380ca1584009406580f61944028897b00ce19440288013127a01940c0894f031606342b38b2d12e501ee328805112f6212c1c1891b036a233c6898d6d002624f4049894f012a257436b80b100f502563288051127a253c24580948127019c0c0806480cf004c2b0806680f7103c371406780260e0c03d806700a2233c48d8373029e261c4bd894f091e344c032828b066e24f4252809f031a13446a38223078e27ac53b81790f32024c599409f80a224f4467891b06e6253c68981b5012a257405883c713d610a204ac13b024a25ca03dc01300ca01ec1c3838b0ace032a03dc0510706019c00982150e9625744678d13130e212c08e891b12f6212c0da893d0dae12442bd873b0dca136c313821e80cf1484009c0130ca2019403d8051127a17cc173809512360e2c2b18071019e0cf434e83ef013e0b842518077078e019a04ac065048201ee009865100a2233c4b4897b1a2601941c1891b06e602544a780a5130a19543b9871f0e7e01ec28a8b0b0dc62574146884a814b1b64009409580a2004c328896900ca17cc4bd83831236233c17380b510962f9c4ae8db9012901ae0888d85115d004e03280a5021a14a4120801300a225a44ae84b3127a0f8c0a2894f119e246c1b98e3e8027043403280a50c8e1534292806b0246158c05f84671ec6158c2338c7504d2073c135849d01a6004c1a0842a821b194408680a509310436032810d0aaa04b45a38007044a0c5c09b8201086e1ad41688dac824b195c3bf410d80a202945a38d13070624f44c3896912f607dc28a8007070e043411040a580ca029403281330bea155c05381830336001c11285b5062e1654092419b82660684032413380ca17d402883830ca2344c49e897b12d214544c3849103360e1c09982218972087e4258d491235066e3288006819f0e2c1cb40b781e63daa032c0cf00ca0e0c028852908450196067856100a2033c032819b016e233c0288969043e08844ae893d0a26192c1ea838b0ac60e5c069809d01622c6210fc0511146001c1c3810d120e038e0718984828b19640a2419b819e01f4032c05100ca19444678969109624f40cd895d043e088629a8982843f144c08e84b309b61c5c3918b36833701c4067406580a2019405b88cf12d2212c49e895d09660474289867d028b0e1c48340b78a52033a032c0cf016e089c03240b7819e02dc00341438d5a02bc6df826a81a324fc4b5895f16162542067c0010ca201444bd80d1019d04ee3238547028503463288051119e0d341c1891a819f194402888cf01a21944028886d0ace04ec0a285690a6a0fbc328852b1166190c02888a312d2260c4ae837907aa192c4fb80cf0336)))) (q (q (q (ReplayFast.packedGroup 6 0x16f4012410580a20172081c0510702032a059c0b311d903f6066886c81d701440bc408181d607241c08f670b260e14040866e81e309f423740ef920e07d445740eb8ca21b64003409d83862c4c04e827681b30e142694005800a2d92064c51712b1031e3238af903720acc276405f80a2017402f805111860e0c4708349040a219202fc1d700a2230c1bc8d4d0efa2dac02f838112c20144461837911f6023e1838dde80bf017c00988e080bf0e0404787eb00be031c064805112c6230c1458337069221944ae85bb0082054456480d8811f01441c08963019a219446188fb1a9a0c1c5ed896105161fac04780410b762572047c3850b261e046498c830bd23afc2e2808e81d3158c1ac40e7839a1494041848103fd033e08e81970655013678a865d0099033602882350ca2033c06685cb119d033611a8651019e004c1a485cb11d1031613488811ce2039c0d640bd92d2180c4b940ab8ad20772054c1e910a9026643480130266239204ac8d5029e06b201cc0cd0072219a047c3850591022601283bd00b901fe17880a680db15744bd4065917e20a4048887e809f18fc32d402d8f420c6c0b640278aba0502012c19b119d006600c82a30059006632384bd005a009403680270ace09e400c801300fe1474027810500fe014418e81e1025e18ea027c51d0032191c009802d00da01fc25e80bc804f009400c8647002600b4036807f0bde3d9c60c859304f200c4084851d0e9602540814025802601b4016864700fe00947b3827902d50096009802d00da191c03f802507ba00642f78051097a14743db80c500ca041418e40258b26166c28e816b011e110200cc1e7005a004c03680510036006418e87e90c8e00941288006804b191c01685ef00a2198c13c802700be0ba40128099009d00963238013005a01b4012807f80a2054a012c02d00a2191c2f78663004e09e40128030804f005c013406d805a0f842b3802d04f617bc2b580c0805b079c57d8051002601b41c08cb500a201b41c0802d00fe0b94065402d80da00b403fc389007500b6016807f0ac202a405580890cc217cc0e7806302ae03f2044c02d00da022402780a9029a02ac323807f00a2004c15886630416139c03b8c0a8157147403680890c0e00b40548051018e013c03f8561002612f406284e902ae198407e82b1094a082c19e8230815300b40368089009e147430384bd0a1a2e3425e851d00da0224016864709d2174c0748363015101fe03683810ac20e9c01d80f7005a01b4044804f0a3a0e042b08b3b0c8e03c40008025006202ac33080e905620cfc3528bff00fd02ae28e84bd00c613a40aa821c809f147425e801d0bba05ac3308d4a805b01b41c0806d010a02240168025015500b6042801d009e05aa012c51d005a00940b540ab810a147403680890c0e02ac0778001035e00c407583a307d103ae28e806d011a021404481af0c0e15842b38e1500a235b405580ef022603ac0008013097a01fc58184e71815044e0288d130ac212f43238a8509d2036c1db87990229022628e84bd003600bc18c80bd0ace1eba036c51d097a191c044811300da021408b801b0056079403285530d021c4c003411780261474089806d010a014425e8647035e181c09180c50ba6045c10d85848247021428e8607035e01443238ee1009e0adc1ef8126822712f4323815880db147404480510026191c15782ad00da031466f81ea811317d4044406d824604c428e856100a2004c25e864715f22b9c089800104160b9c252806d07d107ae02a806c8113014400984bd0c8e19842ee806d09d1009e013808883c305346b980310ae600dc0474113897a154c2fa81130f1e32ec3cd82c681130214044866101d21ef4171820a83af195c2b38958801b076c0064105820a110408441cf88b21292012c0251dc9072e2898dbc8377072c24f8ee8834300f40d041b980aa01ba012c02b004a181c5d441af810a181c60940cd8026238a064c0c9019a017a0d6c65110e5069e009882a825f164c09741a18026179a0cfc0131b5d066e0098d5481a303e4068418d802638420c2c0131cd502a626380a88303004c473417980261f020b1c651119905763218de682a73d440ae41518ad6164c66381eb1e2a159c78484350cba3312040c081047a1a2a0a7c013069223ba0a2c651120504ee0eb8842826f12944da4125802621c40928e0281bb03740488f2282670d24465412987720002092c34911d9047e02c88aa8237247c1a3801311d904560098d948227077c32640b381662392088c0131a650436009824681ff141c77540e587320b1417d40df91aa0db448640d18b06308a04ac3a519ea2b8a049cd4f11a9010602080131d6e19e401e886e8083024c4c58e710081024e68a898280830344003804117ce2542020c0931306037c04a897d1c52010206fc65907022422020c64301be2294020879f1099037e1dd893e812b00244c188a7114a004c47588d1060a0104426837d0702037c4a8809501ca058c4ba40e58082213400488d1070224243218561037625aa06fc0d1127e135c06f40d18702242432c80091306229c452801311d623441828643008221341be81f90d91025621f895f03f234641958dab0d9a168438f862880eb0a4416a4041914a01041bc80928083024c04a8041038e01d443780050731) (ReplayFast.packedGroup 6 0x19144fe808b13c500a600680330c5e191401489fd13c600bc045c0070c1216c42d9807f017627b44e4859f130d00be0198228805300a46ee80330cba18540924029979231dc27f848717a600bc0148001001a14b405d8097174a022a04bc4f500190236019806113b5022e32e8033056219143248013019a3c7442b886d01aa04440c74079800200340b3816100f10226323865d022632dc22b839a80ff00343238f20801b19740198615001901e64f689b700d3144c2af40618c8a191c324808880ab1914323855f007713cc459400d80020154006803304c6191c0308069132e00ec4ce8d6307460ff44cc4069807604e4030c03b082e029c01d841702a6191c006805500660e8c6b1826280ab191412e404380860b3c08640438c8a1924021891a801b00ec019800d132a277c20b8000801b00ec00686090c1a27ea006c00d0076095c323800102aa101420b89f313d22e1c1e38eab00aa27ec21f89b300c22712006c03b0c8e2674306800d046a00040aa83fd132e26641e38eab170e10fc4c7805513422644030c2b9012d003601d899d0c1a197c32e8649035a092c4c88f2d001a0154236898f132e111c091403b807600cc322826b04b9010e0fa88b480771914324803b00d2265c000804308fe0184098404380860002034c12500aa3cc46ee403b8076192410380330c5e191400980cb169203142d98040807719143238649007600cc1cc80f900263cfc03481db059608cc6ee847f01a501a6019826880c300cc28d87ce80770094108805c8067191408d80330c5e191432485b31bba00ec030825d13a2081c06a899080c303cc03c801d00c100ee32e862f00762bdc2f080330cbe1914323825f04b626844c8806903060f1c058899680d300cc01d8af713361914755829f132e264c2cf8f5480670004208807f0cbe00ec32e806903063aac57b89e708c60234019862f0c8a17844f8808b053e04244e989d102f9022e03f865f0076197403480a50c5e16ca034c647078e01fc03480010116184420b80a782aa27a2045c03b00fe187432e833d0bad00ce03f803b0c5e00cc56a8a5b005e16cc0098766806700ec03f8af70cbe1974019814d030500ce04580330c8a09744e88ec88117191404589d104b9022e3238645087e0f1c324820701ba023406a8f7280ff033400080430c8e0f1c21f80330002105c20289f308b6035c4d8404380d202b2019c001007618bc3238649051600cc3c0820715ce358c12d85b307da02b2019c28b0076022c05b804300fe029c56a8d0b14b60074084898f132e1874000803b0c8a191c206899f0a5635e401980fa821300ec0538d0b0c8e00ec3228001083204242bf852a821310444f640a780fe00040538b89015b02b46728998815b0fdc2028996814f26c4202898e80ff18bc322825f00fe16d400386450c920bc44e680a680ff097c01d862f0b66296a021c0b701160a2c01d865f0cba050408480ad04be010c0a789cf0c5e191432489f30b6a16ac03f8006815b0424045814105160004056899d02a710144f94109811602dc0a0828b0002042473280ad81da00ec32f865d15ee3aac23180ad003a2f4a084c03b0cbe19740218109029f2bdc0a6ceab08c5042612f80010c5e191432485b5000e0bc408480a68283000401d865f0c8e19744d98127135e0f1c0c1846913620e941ff83cd0092263a093c409000102de045828b016e037600086450c9203544d589c5174a1f5a05bc28b000200ec31786450c9202dc6ee85b301aa342c7b88126816f191424b408b8c8a02dc04580dd02a6377424b40dd851602dc045862f0c8a097424b8669078216ca045c0b7011a0a2c000803b0cbe191c32e814d0282053c0c183c701ba0554045899682ab104409cc40913390376323865f00761974046828b016e05340a0814f03060f1c57b80010c8a0824145865f0c8a191c32489e913ce104c22189ed0272059441f80dd136d053e000865f0c8e19744f98409082e27940a789988283000401d862f0c8a191c0a9814113ca1044206899913ea097c29585b5000e13841044153858218743b7414d8002101404680010cbe191c32e83f707fa05344f4899d029f0f1c5d48ab1009207ea0a6c00108020fdc1e9808d0076197c31786450c8e19240a08997138227b412f852b02ca161c2da89cb136e06a44df85ab032619b20a0c2c10c5e191c32e83c7156211442f08282816f0234000803b0cbe18bc32286470cba05041e38183029a10140a780b704be05462da89cd0081053e4c982911321050604680010076197c32e8141029e060c1fb814c829f191432380b0829b270c14889d48283270414889d2824719142ff403b8282048c322803b05ea097201dc2c50282048c177803a8283004c09186331c3e3d6c54c4127932210444e041238246197439b812682671914324860e82630094097c5c7021903ee31780fb1abe0bf2093c6490c8a043432286490356009207bc0f703a1049632280068247191408dc0070c8a046c1788496823719143248025045a029a050c2f30195022e20b89e8806f00dc328800100a2171c4c682050249021e2de8040806f01447018651023500b613d85ef01420abc1008087006e022c016408784f617bc05082af0402021c09140a1810a0284016812382f605b208bc0510219044e2a7849a8213)) (q (ReplayFast.packedGroup 6 0x19440654049811202342f58e490be6198430e86d1000201c4028856b090e14b4532808700d2194400d803700920452034c38305e234ca024c00d077610740348e3100e6122c4ab88c7113a01240fa8a9080d3058c450806903ea395a046c61d0b4902262f8873680fb194405a40718dfa0224294800d0db200dc03e855d0036014445f88990ac2251c038801311f20c1c25b858f0cae237c1a986db0bb101c6294807d011a014445f87e5070224441a3807111bd0236294807d128a003436c803700a222fc044889903ea023441f85db05ed0236294807d00a2003c45f40898a5201f40288e710dfa045203ec55d0a5210fc2b180890bd601f40a580c11ce20e040464089811214a4006855d003610fc01b858f083a1584411852f0e5e1cc43a2871b0e0e1d6419d8001016216f42268e61192201042098291062633ec44d409d845a0102044c529001a00041dd805118be17cc0448e2d0aba006c2f58037083a158421f86571a26090c3b98ad10e1212dc09d844c8113317c2f98563038a030c335407d8bd610fc2ae80510d3203a4050854080eb364c41c406d819a218a034c96714022532031c34711ad0086010800c806f00dc006405382ee010e2b4801a8053140400d400f8382003c01488070dda0972014c31f0aa2003c044810d004f06ac006402580263762007c31f0382004c2a8800d196e003c2b0855d070201f400d80a500ba0454012835d0b1205bc0ff4025877e37f4361400f801a003c65b818d00260c7c00085bd008200a4097400f996e07042a888490aba003c05e8026802b144c000400d81920034029884a801f158c1c2809d01a50036007897b001a15844b4400d8702241c007806d003605dc02888cf060e00544518379001a257408e80010a26072c06787170e422dac350807518910036007806d003612dc1c0890702ee25ec0c58025002a01443ff800d0f7e01a2007c0250702241c32c8051119e0054451837901c6261c689800f02ba09342a9869f162e00042488043032225a2021c37900c6159c08c801b042e05dc66c87ca804b004c02888cf11d20d24436805310961ffc38a80dc802b0e0400a897b048203f200ac051119e241c32c80c501c6344c0128053015a212c4a7801500850096483801b004a212c0bb8051119e0c1c32c80c51a262df2012c01b120e196402888cf018a344c01987730e6603540908ab512d2006401240d58102035206ec051119e0e0406289070706253c0788659070623a4071898700a2344c4ae86730036157406e806c81e3038c0288d13002a039c4bd40e3840a03f2021c04312b903760ad803e81ab016c07e40bd81da06ca029c0c9002623a402888cf06920014436402592ba17f40294015930e253c32c835703160dc400a802508361d34287803e804b19641b887730e12123c225878511460edc62d850f1666033406481b100b621b200ac9870cb2253c1b887730e66196c350848f003602f40bb8b85002a1e7c0124015876e005404880258032228a00ac199023237c43fb400f801e212c012890700a2233c45187ff0026032400a80e2801f257402888cf023a228c1bc856f0bfa03543c1871b090603241c08907001e035e2b3801a81ab1964483802580a20e0401240c980a20092062c36d120d02ee32881a1006902de2ae801a800f001c0c440ad800e1aca053c007101d01be003806e814b001c29f4099800e0a1a04bc00715d902360038ef08117001c4604089800e2a12043c00703c901fe003866280f3001c31d4069930a233c4258907036e228a030c82b0c9e210a02ac549003501260038ded00dd00ce0038f4a803719440248033003606147198098809325e400085c712e500ae24680008053158426c83ac8037194400d80510309006e00980010ca225cc2e3865112f200a40288651003600ac42288e512e62564182811d009225c402a889f000203241de84df079e026439081ed00b61a840ec819c80ab04740fa832b0d961b343a3871f03a60002024c65111ca0c144228959023a00042e583bd10d20bc434a897714e2090444f402b805219444b9802b0ca217cc3fa8001067a021a015c65100a202646578651108a00ac4b8889f03ea00042d489770b1e2f9c4a483bb091616843d38f60808710a4000402980a200a2019c03d005500be01e80cd035900ae0668868803700ac066801b007a216c1bb88128057002400dc01b06f600a632888ca80371944422400d8a4a181c2cd802b003617b40dd827301e2034a003c00d00661914323865d005e185c014804300922e1c6ee8006805300bc00080290a1e0034019865f080e01841cc8b8302c201544dc40438066197401786170c8a19244f489f113b6010c305851b021900be00980010052003432286470c9203d4017807f08fe022c0c0808d00c201740348079011226dc4df8157072626ec06988d906720b2c4e5408b805e11fc00680f5002600cc79f866e805f0004014850f001a00cc32286470c6200bc04580610732146c797402f801a18bc322802f01760542017c001005200cc04b802f0802277204bc001005210044e1408b800200a420089e4808700a400680330c8a191c3248055030209bc4db402f802600a401986450c8e197432483c71e560ac43f6851b0532010c09940298066197430a8029001a057c00680330c5e) (ReplayFast.packedGroup 6 0x2840168d590c86195403a87730e6601dc1a388df1402014405b80ab02f101de02880a1005a35643218655122201dc05b8179018a00fa03bc02d00a202846ac86430caa1dcc3998a008037004c01b801b0caa00b405b80eb00a202846ac86430ee61c7c03b8089004101de02880a11b62319402dc0d70175006e02d8077005a03ac02880a11ab2006c02e405b805a01440508d590c8600dc03b841d00b501de028811480b715844058688809f01c402d8051009e22bc031c8f50026018a038c1030c59016e040805a80df036c038406b80aa025a022c1ab021900f6024802700220c7c1c0810c8063195c06b4019928a047441f401180a20282000c51d03ce00340d584bd00d600f400083b7032a08e42748955022a0bc42d340018032079c034861d097a011401b87e90002154c0ef85dd08921882000c06b007a12f400c81e7018e00340d58afb0286004446a89550fe622a44278203012200c4530800114c500460f380690b260e8474380b909ee02bc008404583ce003432a801900d600f402f8049008901ae0f3804904b9017e04280e080af0144086804d800a0252003c35700a2038421f83070706002405b805106ae003403481f50ac60cac36586c70eb22dac1aa835b006e09b40038cc6808f0364041404390fe0d5c00f404180d600b47164033804e2482010c07b107100760458162803704a40374017807a18b2007c0570036003c09a8800801f198400d8017001e02f40a48389008617e2007c02d004238b400e800f0036003431f8657006a1dcc399873f006606c40bc80c50ae900ce3308e630291007606b8e4d005a003c14b85eb0cc2006c00e80770042003402f8e2d15f615ac27b80330082331c1ac8367037a0522019c63f0cae1e0c3a285bb008d006e00d8e1f005a003c14b80570bd601a42c98077009a09fc03c80a7030e126200dc0211c9a00b4007829700ae19847168069001a18fc7b3844906c60d94663801b083610bc3448cf915f600ca023c8d5008e027a010c00f01320124007802d002600840f184988117029446a40218042004c7ae871480ef003c04c4021805a003c1078296802312f42ee8d34801f0144016808b00420e0471680b7001a01dc0198389001e22fc4618f371bc602b4287871b0ac6084c08c801080ef00b412c405f8702017a010c02d0bda0082038c0c50e69017e016805100e1015e02f8056803702d4060801a80bf026c0168c030066195c02f804100a235340098049070200343be80771c01026e0168051010901de129807711b102161c08e2c80ef003402085bb1ae1017e0458c0300a23534016829707023064716841b00be1a24019c4b50066202a02fc02d01160a5c0248c191806030c06b849880af02c403f403380be226a016c0130066015c03b876500ae2bec1c0800d005a163c02880a10c7e02f405480ba80ef015c57d8381005a0144050800d00ee163c028863f019e010a03bce59071217e202bc38100ee0e24006802d0caa014405080490c7e034405e80b101ae010c04281a5036217e43fc805702162cd2042c085013501de028807681a3003408a86550c7e107406889211232370425a83bf0ec21e1438287450e363494194821281a3067c20e810d06e6195431f81950f09033e01a80a98caa12dc054841d019e0dcc34440cf896e2364182864f03a902a646f89110c9e3402016c037005a040a03bc00f014101be0b88de2802b00541cf400b80162222030c2110019002e04888f8801307342948009007a033c03781191a9a09040058561016e0e0425a80a9023a20cc4218383002a047c0308563038a01dc0b4813f01fe043c27d807902561c92054c009007a0282005c0090a3601bc3f585630015002603780cf001214a406680a91029033e0028119009239cc0e38551073201fc07682a501c901be08c80130a321534292828119ad01162c7804503561fca018c00d0356012412e861d007a00c417c810c806312040248493094a12b407a8031097a09741e2801900de09aa018c481009212b407a84a508b60f1422883c30aa635bc0068e5b04ba06ac06784890c3a342c4b78753018a034c00d80d11b022bd401840d392de195c2a980d31b061cd2069c03d11aa003431f884f06f62ce2068c0af0c3a006c0838d810061033e5a380688197230c1a488e081930654006409d813a278469389ac800f001c27b400188260002062c5150001006e2a1801a818710b400d40c18866006a05ec17f003502d6265801a8163152c00d40af8a8e006a056c63f089d019e03380de815706d475640a1801a012473a404f9d5201a200fc01f009e0a2c310404f915e0dbc32c8037009e0e0c45583090bb22dac689877c809f22d414588d3115e0dbc32c804f15720282027c6e1009e0032052c48f117d028600988aa813b0124028882900ca22d40da80af01ee329452e408d8aee1ba473b4089823a0c7c02e406d811201b445f4089863e0e0408a4087962e0cac03ec1f5001901b601e806c80f70d1c0d340498ca20122039c081073101c6012887e80d30104116800c80930034024809c80cf01ac73880e0809301240338f3d02020e62033c049176e187403e80490c320224038805101a201a47b1826b04d2019c0ed82b31aa501a603d86928093187402480ab0ad21b9c03e40498c3a014402486e703ba))) (q (q (ReplayFast.packedGroup 5 0x35b400a4017802e018426e40179b8212cc25a805a801f004c0078049004e0912007c019001e005c457401980a222d445580411a9a19643be867116d605d455c826d003200141478793036207f200cc87f06ae012400f800480170474010400980aa01fa003c0510301001600c80090cb2001c00e80511a9a00142be87830e36002c45f80291185006600c801d000e15bc01d800a803300740028007004a002432c856f001601442be80191a9a00fa00cc4f3128a02fc00c839e800b006c01580cd000a218a015c01b07060024003801d004a01446a6835700560384005802d01960014432402d8cb2144401f402b80360a54024805118d2001c0058051003a3534004865906da1e0c38d80cd10c62194014ce7d001900960058049003a258c25980070ade13cc29c805111aa002432c80250d8a213a005c049001625bc028881100361c5404a400b80a200746a68007001200a44ab88c7128e0db40054029802200740668029003600ac3f5871510c900ae0038009003a0db40288d4d001500a600d87e50e2a218a012c04900ad007600e800100a200e400d801d00020094421800900a2231c1b686430cb21df45b587ef0b8a19bc0298ea6804b000400e801b004a033414a8866804b028c00d401d803600740a38025025a00a42aa81bf180605cc6368b64804b007400d80070092155409681bf034605d42b7806e803b004402880090afa001c02486590c8615bc06d80c51671002e32c8171007d001e024802712aa2604004805111aa002c45480070035002e024802700a2002c086401b804e01d2005c049004e260402882410129002601e801d11f2006c4448051115e012448680710026235c1a388f500160514004856111fa039c01584b711f604a426e871d0e0e3d84019400b80a222bc00988d7068e23d400d888911f2002c0388025005a00ce0028832805b22bc32180ef047d0096024890d0036014407088af0c86007447c800b0ee61c2400988d7068e23d444482cd16ca20cc225841d00e600da00ec051115e01c400e801311ae0d1c00288f4803b002c028801b009202dc4868889028a23e445788330c8603241b0400b80a20074457806300e20014024801d121a23e432b80b7028a123c00d888900a2002c6938dbf01de271a005c01d003620cc0058049121a23e432b80b7005a051200ec3810cae02dc007801b00920144012887f11aa22d40328163003a0b3c04e40258cae02dc0288179001e008400d802500ea01b401981b5091e0232019c049006500b624781368037013c00d8049004e243200dc381006e006c009800100a201d4016803480eb012408b402d80a2) (ReplayFast.packedGroup 3 0xbc1c080668013001c1c08009109e2434002896300962354005806b02ee11cc753400b92c62434004804b0126003446a86590c821fcc2984009800e012c02640078016003c0088d591b8220e418f8a73000e2234321801311b20c1400480870499002632b8031016e02ec48c851100fa1052003c007002a17bc32b800900090056008800b063e003c5398dc11ab2190c3b9871f002d002e082800f0022190c00385d5000a004c1a3802100b202cc32b824f0e360184736400780a20284028805d00a2001c25984b501ae00d2003c00f0016014401b8655001e35b414280150ac2001a00ac051006a014401b8655001e)) (q (ReplayFast.packedGroup 2 0x12400280070aa6025c001803700120004006861d0cce06ac0238043130222a44b787f3018a002c13887430d721b1c39c8d2d1922085c09e8127109e064c2bc400b96d6000c01b8009000a001c2a9809700be01240478042800700140038553012e01a40008381000500260118007801a06ac02480070012) (ReplayFast.packedGroup 0 0x65100a2012400680450702))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26681 : (runProg 6 (evenMask 217) (s26681,get4 s26681 0) p26681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h60 h64 h76 h94 h100 h114 h119 h123 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s26681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4695,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z902,Z6732,Z902,Z902⟩,(R u52 Z1826 52),(R Z2849 u63 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5210 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z7383,Z1070,Z1070⟩,(R u111 (R u71 Z2012 71) 111),Z3373⟩,⟨⟨(R u1 Z389 1),(R Z5564 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1234,(R u111 Z2222 111),Z3670⟩,⟨⟨Z644,(R Z5850 u60 60),Z644,Z644⟩,(R u127 (R u95 Z1583 95) 127),(R u111 Z2487 111),Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4935 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z6856,Z948,Z948⟩,Z1894,(R u57 Z2936 57)⟩,⟨⟨Z290,(R Z5296 u60 60),Z290,Z290⟩,⟨Z1106,Z7713,Z1106,Z1106⟩,Z2072,Z3458⟩,⟨⟨(R u76 Z469 76),(R Z5650 u60 60),(R u76 Z469 76),(R u76 Z469 76)⟩,(R u28 Z1291 28),(R u76 Z2278 76),Z3715⟩,⟨⟨(R Z699 u94 94),(R Z6026 u119 119),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u1 Z1672 1),(R Z2585 u54 54),Z4235⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5019 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z977 52),Z6893,(R u52 Z977 52),(R u52 Z977 52)⟩,Z1925,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z317 7),Z5374,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u71 Z1158 71),(R u121 Z2117 121),Z3546⟩,⟨⟨(R Z514 u12 12),(R (R Z5703 u60 60) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1381,Z2339,Z3763⟩,⟨⟨(R u76 Z797 76),Z6370,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1735,(R u52 Z2672 52),(R Z4362 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5136 u60 60) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z6954,Z1008,Z1008⟩,Z1969,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),(R Z5471 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1217,Z2164,Z3596⟩,⟨⟨(R u76 Z583 76),(R Z5784 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1472,(R u127 (R u111 Z2433 111) 127),Z3823⟩,⟨⟨(R u65 Z847 65),Z6515,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1802,(R (R Z2766 u119 119) u125 125),(R (R Z4508 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4704 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u114 114),Z6767,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u52 Z1830 52),(R u52 Z2885 52)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5233 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z7470,Z1075,Z1075⟩,Z2030,Z3385⟩,⟨⟨(R u65 Z421 65),(R Z5579 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1248 57),Z2230,Z3677⟩,⟨⟨(R Z651 u79 79),(R Z5864 u60 60),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u127 (R u95 Z1594 95) 127),(R Z2506 u128 128),Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4950 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z6864,Z961,Z961⟩,Z1902,(R u57 Z2945 57)⟩,⟨⟨Z294,(R Z5310 u60 60),Z294,Z294⟩,⟨(R Z1123 u94 94),Z7804,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2079 u100 100),Z3472⟩,⟨⟨(R u76 Z477 76),(R (R Z5661 u60 60) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1305,(R u76 Z2287 76),Z3722⟩,⟨⟨(R Z704 u94 94),Z6037,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u65 Z1695 65),(R u52 Z2620 52),Z4262⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5042 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z6897,Z982,Z982⟩,(R (R Z1945 u46 46) u54 54),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z322 71),Z5393,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u121 Z2125 121),Z3566⟩,⟨⟨Z519,(R Z5730 u60 60),Z519,Z519⟩,(R u28 Z1396 28),(R u126 Z2382 126),Z3782⟩,⟨⟨(R u76 Z801 76),Z6386,(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1760 u100 100),(R u52 Z2679 52),(R Z4400 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5170 u60 60),Z141,Z141⟩,⟨(R (R Z1021 u92 92) u116 116),Z7012,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z1974,Z3322⟩,⟨⟨(R u71 Z361 71),(R (R Z5497 u60 60) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,Z2183,Z3618⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5805 u60 60) u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R (R Z1498 u94 94) u125 125),(R u127 (R u111 Z2441 111) 127),Z3830⟩,⟨⟨(R u65 Z854 65),Z6610,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1813 u100 100),(R (R Z2771 u119 119) u125 125),(R Z4582 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4724 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z6788,Z917,Z917⟩,(R u52 Z1834 52),Z2920⟩,⟨⟨Z267,(R Z5250 u100 100),Z267,Z267⟩,⟨Z1082,Z7552,Z1082,Z1082⟩,Z2047,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z5606 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1271 121),Z2243,Z3691⟩,⟨⟨Z657,Z5974,Z657,Z657⟩,(R u28 Z1617 28),(R u57 Z2518 57),Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4973 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R Z6877 u119 119),Z968,Z968⟩,Z1911,(R u121 Z2952 121)⟩,⟨⟨Z298,(R Z5340 u100 100),Z298,Z298⟩,⟨(R Z1128 u94 94),Z7833,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2083,Z3503⟩,⟨⟨(R u76 Z481 76),(R (R Z5678 u60 60) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1337 u92 92) u94 94),(R (R Z2318 u46 46) u47 47),Z3738⟩,⟨⟨Z758,Z6074,Z758,Z758⟩,(R u65 Z1703 65),(R (R (R Z2660 u116 116) u119 119) u123 123),(R Z4306 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5067 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z986 52),Z6920,(R u52 Z986 52),(R u52 Z986 52)⟩,Z1951,(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z5410 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1203,Z2136,Z3575⟩,⟨⟨Z535,(R Z5745 u60 60),Z535,Z535⟩,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R u126 Z2390 126),Z3799⟩,⟨⟨(R Z808 u79 79),(R Z6446 u119 119),(R Z808 u79 79),(R Z808 u79 79)⟩,(R (R Z1764 u100 100) u114 114),(R (R u52 Z2690 52) u60 60),(R Z4414 u60 60)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5188 u60 60),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1032,Z7070,Z1032,Z1032⟩,(R u7 Z1981 7),Z3335⟩,⟨⟨(R u71 Z365 71),(R Z5509 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1226,Z2188,Z3642⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5821 u60 60),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u62 Z1510 62),Z2472,Z3840⟩,⟨⟨Z877,(R Z6626 u119 119),Z877,Z877⟩,Z1817,(R u126 Z2812 126),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z6822,Z942,Z942⟩,(R u52 Z1838 52),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩,⟨⟨Z285,(R Z5266 u60 60),Z285,Z285⟩,⟨(R Z1101 u54 54),Z7662,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2058,Z3446⟩,⟨⟨Z440,(R Z5636 u60 60),Z440,Z440⟩,(R u121 Z1279 121),Z2269,Z3708⟩,⟨⟨(R Z677 u46 46),Z6002,(R Z677 u46 46),(R Z677 u46 46)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2550 121),Z4136⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4989 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z6887,Z973,Z973⟩,Z1921,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z308 7),(R Z5355 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1139 7),(R u57 Z2100 57),Z3527⟩,⟨⟨Z485,(R (R Z5691 u60 60) u100 100),Z485,Z485⟩,(R u28 Z1349 28),Z2330,Z3758⟩,⟨⟨(R Z780 u12 12),Z6150,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1723,(R (R Z2665 u119 119) u123 123),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5113 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z6934,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,Z1962,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z5441 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1210,(R Z2157 u46 46),Z3589⟩,⟨⟨(R u76 Z576 76),(R Z5766 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1464,Z2396,Z3806⟩,⟨⟨(R u1 Z823 1),Z6478,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1788,(R Z2740 u54 54),(R Z4464 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5200,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1056,Z7268,Z1056,Z1056⟩,(R u7 Z1993 7),Z3355⟩,⟨⟨(R u71 Z369 71),(R Z5540 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1230,(R Z2211 u47 47),Z3649⟩,⟨⟨Z625,(R Z5835 u60 60),Z625,Z625⟩,(R u62 Z1518 62),(R (R Z2479 u47 47) u64 64),Z3866⟩,⟨⟨Z891,(R Z6650 u119 119),Z891,Z891⟩,Z1822,Z2826,(R Z4668 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4699,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z6757,Z904,Z904⟩,Z1827,(R Z2850 u63 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5220 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z7461,Z1072,Z1072⟩,(R u71 Z2016 71),Z3375⟩,⟨⟨(R u1 Z398 1),(R Z5570 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2224,Z3671⟩,⟨⟨(R Z646 u79 79),(R (R Z5855 u60 60) u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,(R u127 (R u95 Z1586 95) 127),(R u111 Z2489 111),Z3876⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4939,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z6858,Z950,Z950⟩,Z1897,(R u57 Z2939 57)⟩,⟨⟨Z291,(R (R Z5301 u60 60) u114 114),Z291,Z291⟩,⟨Z1114,Z7798,Z1114,Z1114⟩,Z2076,Z3469⟩,⟨⟨(R u76 Z470 76),(R Z5656 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u28 Z1299 28),Z2280,Z3716⟩,⟨⟨(R Z701 u94 94),Z6029,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u65 Z1689 65),Z2613,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5027 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z6894,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1928,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z5380 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u71 Z1161 71),(R u121 Z2119 121),Z3547⟩,⟨⟨(R Z515 u12 12),(R (R Z5705 u60 60) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u95 Z1384 95),(R Z2346 u125 125),Z3775⟩,⟨⟨Z798,Z6374,Z798,Z798⟩,Z1743,(R u52 Z2673 52),(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5146 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),Z6955,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1971,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5479 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1219,Z2171,Z3613⟩,⟨⟨(R u76 Z585 76),(R Z5786 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u95 Z1484 95),(R u127 (R u111 Z2435 111) 127),Z3824⟩,⟨⟨(R u65 Z849 65),Z6518,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1803,(R (R Z2767 u119 119) u125 125),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4714 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u114 114),Z6768,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1831,Z2888⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5235 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z7479,Z1076,Z1076⟩,Z2041,Z3386⟩,⟨⟨(R u65 Z422 65),(R Z5582 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1265 121),(R u111 Z2233 111),Z3679⟩,⟨⟨Z652,(R Z5866 u60 60),Z652,Z652⟩,(R u127 (R u95 Z1597 95) 127),Z2507,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4964 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z6865,Z964,Z964⟩,Z1903,(R u57 Z2947 57)⟩,⟨⟨Z295,(R Z5325 u60 60),Z295,Z295⟩,⟨(R Z1124 u94 94),Z7808,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2080,Z3489⟩,⟨⟨(R u76 Z478 76),(R (R Z5666 u100 100) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1313,(R Z2289 u100 100),Z3733⟩,⟨⟨(R u7 Z707 7),Z6046,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1698 65),(R u52 Z2623 52),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u60 60) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 Z983 52),(R Z6900 u119 119),(R u52 Z983 52),(R u52 Z983 52)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3032 57)⟩,⟨⟨(R u71 Z325 71),(R Z5395 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u121 Z2126 121),Z3568⟩,⟨⟨(R u76 Z522 76),(R Z5732 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u28 Z1399 28),(R u126 Z2384 126),Z3783⟩,⟨⟨(R u76 Z802 76),Z6418,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z1761 u100 100) u114 114),(R u52 Z2682 52),Z4403⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5176 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1022 u92 92) u116 116),Z7017,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z1975,Z3325⟩,⟨⟨(R u71 Z362 71),(R Z5501 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,Z2185,Z3619⟩,⟨⟨(R u76 Z594 76),(R Z5809 u60 60),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u62 Z1504 62),(R u127 (R u111 Z2444 111) 127),Z3833⟩,⟨⟨(R u65 Z856 65),Z6611,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1814 u100 100),(R u126 Z2800 126),(R Z4584 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4913,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z6807,Z938,Z938⟩,(R u52 Z1835 52),(R (R (R Z2925 u116 116) u119 119) u128 128)⟩,⟨⟨Z268,(R (R Z5252 u100 100) u114 114),Z268,Z268⟩,⟨Z1088,Z7607,Z1088,Z1088⟩,Z2052,Z3425⟩,⟨⟨(R u65 Z430 65),(R Z5615 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1274 121),Z2244,Z3694⟩,⟨⟨Z663,Z5982,Z663,Z663⟩,(R u28 Z1623 28),(R u121 Z2544 121),Z4068⟩⟩,⟨⟨⟨Z35,(R Z4977 u60 60),Z35,Z35⟩,⟨Z969,Z6884,Z969,Z969⟩,Z1914,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),Z5344,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R u57 Z2086 57),Z3505⟩,⟨⟨(R u76 Z482 76),(R Z5683 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,(R Z1339 u94 94),(R (R Z2319 u46 46) u47 47),Z3739⟩,⟨⟨Z761,Z6082,Z761,Z761⟩,(R u65 Z1704 65),(R (R (R Z2661 u116 116) u119 119) u123 123),(R Z4308 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5071 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),Z6924,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1952,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5413 u60 60),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1205,Z2140,Z3582⟩,⟨⟨(R Z545 u79 79),(R Z5748 u60 60),(R Z545 u79 79),(R Z545 u79 79)⟩,(R (R u28 (R Z1419 u12 12) 28) u60 60),(R u126 Z2391 126),Z3800⟩,⟨⟨Z811,Z6462,Z811,Z811⟩,Z1765,(R (R u52 Z2691 52) u60 60),(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5190 u60 60),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,Z7158,Z1044,Z1044⟩,(R u7 Z1984 7),Z3341⟩,⟨⟨(R u71 Z366 71),(R Z5515 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,Z2189,Z3644⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5826 u60 60) u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u62 Z1513 62),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3841⟩,⟨⟨Z879,Z6634,Z879,Z879⟩,Z1819,(R u126 Z2813 126),(R Z4642 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z6831,Z943,Z943⟩,Z1871,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z287,(R Z5275 u60 60),Z287,Z287⟩,⟨(R Z1102 u54 54),Z7663,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2059,Z3451⟩,⟨⟨Z447,(R (R Z5641 u60 60) u114 114),Z447,Z447⟩,(R u121 Z1280 121),Z2271,Z3710⟩,⟨⟨(R Z678 u46 46),Z6006,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1659,(R u121 Z2551 121),(R Z4184 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4996 u100 100) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z974 52),Z6888,(R u52 Z974 52),(R u52 Z974 52)⟩,Z1922,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z5357 u100 100) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1141 7),(R u57 Z2102 57),Z3531⟩,⟨⟨Z486,(R (R Z5694 u100 100) u114 114),Z486,Z486⟩,(R Z1367 u31 31),(R u111 Z2332 111),Z3759⟩,⟨⟨(R Z783 u12 12),Z6202,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1724,(R u52 Z2667 52),Z4336⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5119,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,Z6938,Z997,Z997⟩,Z1963,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z5446 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1212,(R Z2159 u46 46),Z3593⟩,⟨⟨(R u76 Z577 76),(R Z5772 u60 60),(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1469 u31 31),(R u111 Z2428 111),Z3808⟩,⟨⟨(R u65 Z840 65),Z6502,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1789,(R Z2741 u54 54),(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z194,Z5203,Z194,Z194⟩,⟨Z1058,Z7273,Z1058,Z1058⟩,(R u7 Z1996 7),Z3357⟩,⟨⟨(R u71 Z370 71),(R Z5549 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1231,(R Z2212 u47 47),Z3651⟩,⟨⟨Z631,(R (R Z5841 u60 60) u114 114),Z631,Z631⟩,(R u62 Z1519 62),(R (R Z2480 u46 46) u64 64),Z3868⟩,⟨⟨Z892,(R Z6686 u119 119),Z892,Z892⟩,Z1823,(R Z2846 u63 63),(R Z4675 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4702 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z6759,Z907,Z907⟩,(R u52 Z1828 52),Z2878⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5222,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z7463,Z1073,Z1073⟩,(R u111 (R u71 Z2018 71) 111),Z3382⟩,⟨⟨(R u65 Z415 65),(R Z5573 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1239 57),(R u111 Z2226 111),Z3674⟩,⟨⟨(R Z647 u79 79),(R (R Z5858 u60 60) u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,(R u127 (R u95 Z1588 95) 127),Z2491,Z3877⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4940 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z6859,Z952,Z952⟩,Z1898,(R u57 Z2942 57)⟩,⟨⟨Z292,(R Z5305 u60 60),Z292,Z292⟩,⟨Z1118,Z7799,Z1118,Z1118⟩,(R Z2077 u100 100),Z3470⟩,⟨⟨Z472,(R (R Z5657 u100 100) u114 114),Z472,Z472⟩,(R u28 Z1300 28),(R u76 Z2281 76),Z3718⟩,⟨⟨(R Z702 u94 94),Z6030,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u65 Z1692 65),(R u52 Z2618 52),(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5034 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u28 Z979 28) 52),Z6895,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z1931,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z319 71),Z5382,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u95 (R u71 Z1163 71) 95),(R u121 Z2121 121),Z3550⟩,⟨⟨(R Z517 u12 12),(R Z5715 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,(R (R Z1391 u92 92) u123 123),(R u126 Z2377 126),Z3778⟩,⟨⟨Z799,Z6382,Z799,Z799⟩,Z1756,(R u52 Z2676 52),Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5155 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6976,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z1972,Z3317⟩,⟨⟨(R u7 Z343 7),(R Z5486 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1220,Z2177,Z3614⟩,⟨⟨(R u76 Z587 76),(R Z5794 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u95 Z1485 95),(R u111 Z2438 111),Z3825⟩,⟨⟨(R u65 Z851 65),Z6602,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1805,(R (R Z2769 u119 119) u125 125),(R Z4548 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4716 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u114 114),Z6785,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u52 Z1832 52),(R u52 Z2897 52)⟩,⟨⟨Z247,(R Z5245 u60 60),Z247,Z247⟩,⟨Z1077,Z7493,Z1077,Z1077⟩,Z2042,Z3388⟩,⟨⟨(R u65 Z424 65),(R Z5584 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1268 121),(R Z2239 u123 123),Z3689⟩,⟨⟨Z653,(R Z5869 u60 60),Z653,Z653⟩,(R u95 (R Z1600 u79 79) 95),(R u57 Z2509 57),Z3914⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z6868 u119 119),Z966,Z966⟩,Z1905,(R u57 Z2948 57)⟩,⟨⟨Z296,(R Z5328 u100 100),Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z7814 u119 119),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2081 u100 100),Z3498⟩,⟨⟨(R u76 Z479 76),(R (R Z5670 u60 60) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1322,Z2295,Z3735⟩,⟨⟨(R u7 Z710 7),Z6059,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1700 65),Z2632,Z4274⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5049 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z984 28),Z6901,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R Z5401 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1182,(R u121 Z2128 121),Z3569⟩,⟨⟨(R u76 Z523 76),(R Z5736 u60 60),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u28 Z1405 28),(R u126 Z2386 126),Z3793⟩,⟨⟨(R u76 Z803 76),Z6422,(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z1762 u100 100) u114 114),(R u52 Z2685 52),Z4408⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5181 u60 60) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,Z7022,Z1023,Z1023⟩,Z1976,Z3326⟩,⟨⟨(R u71 Z363 71),(R Z5504 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1224,Z2186,Z3620⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5812 u60 60),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u62 Z1507 62),(R u111 (R Z2449 u79 79) 111),Z3835⟩,⟨⟨Z864,Z6614,Z864,Z864⟩,(R Z1815 u100 100),(R u126 Z2806 126),(R Z4614 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4919 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z6811,Z940,Z940⟩,Z1836,(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,⟨⟨Z269,(R Z5253 u100 100),Z269,Z269⟩,⟨(R Z1098 u54 54),Z7608,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2053,Z3427⟩,⟨⟨(R u65 Z431 65),(R Z5623 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1276 121),Z2247,Z3696⟩,⟨⟨(R Z675 u46 46),Z5986,(R Z675 u46 46),(R Z675 u46 46)⟩,(R (R Z1630 u31 31) u64 64),(R u121 Z2547 121),Z4103⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4979 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z6885,Z970,Z970⟩,Z1919,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z305 7),(R Z5350 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R u57 Z2089 57),Z3506⟩,⟨⟨Z483,(R (R Z5685 u60 60) u100 100),Z483,Z483⟩,(R (R Z1340 u92 92) u94 94),(R Z2320 u46 46),Z3741⟩,⟨⟨Z774,Z6083,Z774,Z774⟩,Z1706,(R (R Z2663 u116 116) u123 123),Z4316⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5086 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z6926,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,Z1954,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z334,(R Z5415 u60 60),Z334,Z334⟩,Z1207,Z2145,Z3585⟩,⟨⟨(R u76 Z573 76),(R Z5750 u60 60),(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R u126 Z2393 126),Z3801⟩,⟨⟨(R u1 Z814 1),Z6466,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1773,Z2719,Z4451⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5195,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1053,Z7207,Z1053,Z1053⟩,(R u7 Z1987 7),Z3351⟩,⟨⟨(R u71 Z367 71),(R Z5519 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2198,Z3645⟩,⟨⟨Z599,(R Z5830 u60 60),Z599,Z599⟩,(R u62 Z1515 62),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3854⟩,⟨⟨Z882,Z6638,Z882,Z882⟩,Z1820,(R u126 Z2818 126),(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4925 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z6832,Z945,Z945⟩,Z1879,(R u57 Z2933 57)⟩,⟨⟨Z288,(R Z5283 u60 60),Z288,Z288⟩,⟨Z1103,Z7705,Z1103,Z1103⟩,Z2070,Z3455⟩,⟨⟨Z459,(R Z5645 u60 60),Z459,Z459⟩,Z1282,(R u76 Z2272 76),Z3712⟩,⟨⟨Z689,Z6010,Z689,Z689⟩,(R u1 Z1663 1),(R Z2556 u114 114),Z4190⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5000 u60 60) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z975 28),Z6889,(R u28 Z975 28),(R u28 Z975 28)⟩,Z1923,Z2965⟩,⟨⟨(R u7 Z315 7),(R (R Z5361 u60 60) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),(R u121 Z2112 121),Z3534⟩,⟨⟨Z491,(R (R (R Z5696 u60 60) u100 100) u114 114),Z491,Z491⟩,(R u95 Z1378 95),(R u111 Z2334 111),Z3760⟩,⟨⟨(R u76 Z795 76),Z6245,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1726,(R u52 Z2669 52),Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5125 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z6941,Z999,Z999⟩,Z1965,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5452 u60 60) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1213,(R Z2161 u46 46),Z3594⟩,⟨⟨(R u76 Z579 76),(R (R Z5777 u60 60) u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1470 u31 31),(R u127 (R u111 Z2430 111) 127),Z3818⟩,⟨⟨(R u65 Z843 65),Z6506,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1790,(R Z2744 u54 54),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5205,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,Z7295,Z1062,Z1062⟩,(R u71 Z2007 71),Z3359⟩,⟨⟨Z386,(R Z5557 u60 60),Z386,Z386⟩,Z1232,Z2217,Z3661⟩,⟨⟨Z632,(R Z5845 u60 60),Z632,Z632⟩,(R u62 Z1520 62),(R u111 Z2482 111),Z3873⟩,⟨⟨Z895,(R Z6698 u119 119),Z895,Z895⟩,(R u52 Z1824 52),(R Z2847 u63 63),(R (R Z4686 u60 60) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4703 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u114 114),Z6764,(R Z912 u114 114),(R Z912 u114 114)⟩,Z1829,(R u52 Z2884 52)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5223 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z7469,Z1074,Z1074⟩,(R u111 (R u71 Z2021 71) 111),Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z5575 u60 60) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1242 57),(R u111 Z2228 111),Z3675⟩,⟨⟨Z650,(R (R Z5860 u60 60) u114 114),Z650,Z650⟩,(R u127 (R u95 Z1592 95) 127),Z2498,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z6863,Z958,Z958⟩,Z1900,(R u57 Z2943 57)⟩,⟨⟨Z293,(R Z5308 u60 60),Z293,Z293⟩,⟨Z1121,Z7803,Z1121,Z1121⟩,(R Z2078 u100 100),Z3471⟩,⟨⟨Z476,(R Z5660 u100 100),Z476,Z476⟩,(R u28 Z1302 28),(R u76 Z2284 76),Z3719⟩,⟨⟨(R Z703 u94 94),Z6031,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u65 Z1694 65),(R u52 Z2619 52),Z4260⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5040 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z980 52),Z6896,(R u52 Z980 52),(R u52 Z980 52)⟩,Z1937,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),(R Z5388 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),(R u121 Z2123 121),Z3563⟩,⟨⟨(R Z518 u12 12),(R Z5723 u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u28 Z1395 28),(R u126 Z2380 126),Z3780⟩,⟨⟨Z800,Z6383,Z800,Z800⟩,(R (R Z1759 u100 100) u114 114),(R u52 Z2678 52),Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5163 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z7011,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z1973,Z3318⟩,⟨⟨(R u7 Z344 7),(R Z5492 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,Z2180,Z3615⟩,⟨⟨(R u76 Z590 76),(R Z5800 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,(R u95 Z1487 95),(R u127 (R u111 Z2439 111) 127),Z3829⟩,⟨⟨(R u65 Z853 65),Z6606,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1808,(R Z2770 u125 125),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4722 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u114 114),Z6786,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1833,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z261,(R Z5249 u100 100),Z261,Z261⟩,⟨Z1079,Z7541,Z1079,Z1079⟩,Z2044,Z3390⟩,⟨⟨(R u65 Z427 65),(R (R Z5596 u60 60) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1270 121),Z2242,Z3690⟩,⟨⟨Z654,Z5954,Z654,Z654⟩,Z1606,(R u57 Z2512 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4967 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,Z6874,Z967,Z967⟩,Z1909,(R u121 Z2951 121)⟩,⟨⟨Z297,(R Z5338 u60 60),Z297,Z297⟩,⟨(R Z1127 u94 94),Z7823,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2082 u100 100),Z3501⟩,⟨⟨(R u76 Z480 76),(R (R Z5674 u100 100) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R Z1336 u92 92) u94 94),(R (R Z2316 u46 46) u47 47),Z3737⟩,⟨⟨(R u7 Z716 7),Z6070,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1701 65),Z2655,Z4295⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5054 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z6919,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z5406 u60 60) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1197,Z2131,Z3570⟩,⟨⟨(R u76 Z529 76),(R (R Z5741 u60 60) u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R u28 (R Z1417 u12 12) 28) u60 60),(R u126 Z2388 126),Z3795⟩,⟨⟨Z804,Z6430,Z804,Z804⟩,(R Z1763 u114 114),(R u52 Z2689 52),Z4412⟩⟩,⟨⟨⟨Z164,(R Z5185 u60 60),Z164,Z164⟩,⟨Z1028,Z7056,Z1028,Z1028⟩,Z1977,Z3331⟩,⟨⟨(R u71 Z364 71),(R Z5506 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1225,Z2187,Z3635⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5814 u60 60),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u62 Z1509 62),Z2454,Z3837⟩,⟨⟨Z875,Z6615,Z875,Z875⟩,(R Z1816 u100 100),(R u126 Z2807 126),(R Z4616 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4921,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z6813,Z941,Z941⟩,(R u52 Z1837 52),(R (R Z2928 u119 119) u128 128)⟩,⟨⟨Z270,(R (R Z5256 u60 60) u100 100),Z270,Z270⟩,⟨(R Z1100 u54 54),Z7660,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2055,Z3428⟩,⟨⟨Z436,(R Z5630 u60 60),Z436,Z436⟩,(R u121 Z1277 121),Z2253,Z3707⟩,⟨⟨(R Z676 u46 46),Z5998,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u95 Z1640 95),(R u121 Z2548 121),(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4985 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z972 28),Z6886,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1920,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z306 7),(R Z5354 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),(R u57 Z2095 57),Z3517⟩,⟨⟨Z484,(R (R Z5687 u100 100) u114 114),Z484,Z484⟩,Z1341,(R u111 Z2325 111),Z3756⟩,⟨⟨(R Z779 u12 12),Z6138,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1712,(R (R (R Z2664 u116 116) u119 119) u123 123),(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z5100 u60 60),Z87,Z87⟩,⟨(R u52 Z989 52),Z6927,(R u52 Z989 52),(R u52 Z989 52)⟩,Z1955,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z5429 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1209,Z2151,Z3586⟩,⟨⟨(R u76 Z574 76),(R Z5759 u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1447,(R u126 Z2394 126),Z3805⟩,⟨⟨(R u1 Z817 1),Z6469,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1787,Z2735,(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5196 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1054,Z7267,Z1054,Z1054⟩,(R u7 Z1990 7),Z3353⟩,⟨⟨(R u71 Z368 71),(R (R Z5530 u60 60) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1229,(R Z2210 u47 47),Z3647⟩,⟨⟨Z609,(R Z5833 u60 60),Z609,Z609⟩,(R u62 Z1516 62),(R (R (R Z2478 u46 46) u47 47) u64 64),Z3861⟩,⟨⟨Z885,Z6639,Z885,Z885⟩,(R u52 Z1821 52),(R Z2821 u114 114),Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4932,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z6834,Z947,Z947⟩,Z1893,(R u57 Z2935 57)⟩,⟨⟨Z289,(R Z5290 u60 60),Z289,Z289⟩,⟨Z1105,Z7707,Z1105,Z1105⟩,Z2071,Z3456⟩,⟨⟨(R u76 Z467 76),(R Z5648 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1288,(R u76 Z2275 76),Z3713⟩,⟨⟨Z696,Z6014,Z696,Z696⟩,(R u1 Z1666 1),(R u52 Z2576 52),Z4196⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5010 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z6890,Z976,Z976⟩,Z1924,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z316 7),(R Z5371 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u121 Z2115 121),Z3545⟩,⟨⟨Z493,(R (R Z5700 u60 60) u100 100),Z493,Z493⟩,(R u95 Z1379 95),(R u111 Z2336 111),Z3762⟩,⟨⟨(R u76 Z796 76),Z6318,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1729,(R u52 Z2670 52),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5132 u100 100) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z6951,Z1002,Z1002⟩,Z1966,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z340 7),(R Z5462 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1215,(R Z2162 u46 46),Z3595⟩,⟨⟨(R u76 Z581 76),(R Z5781 u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1471 u31 31),(R u111 Z2432 111),Z3821⟩,⟨⟨(R u65 Z845 65),Z6514,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1791,Z2764,(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5206 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z7299,Z1067,Z1067⟩,(R u71 Z2010 71),Z3372⟩,⟨⟨Z387,Z5562,Z387,Z387⟩,Z1233,(R u111 Z2220 111),Z3663⟩,⟨⟨Z635,(R Z5848 u60 60),Z635,Z635⟩,(R u95 Z1580 95),(R u111 Z2485 111),Z3874⟩,⟨⟨Z901,Z6713,Z901,Z901⟩,Z1825,Z2848,(R (R Z4688 u60 60) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26681 ok26681)
