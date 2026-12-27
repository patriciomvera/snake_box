import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 1482917) (lf 8486457122796149047324) (lf 1482917) (lf 1482917)) (node (lf 121510062301387) (lf 1008922871206674504) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143526599) (lf 8560226106682844512324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 810731504870522904) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 9150639029324633423974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1957999)) (node (node (lf 117108525670533) (lf 16644104312) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421721) (lf 9150639001836842729524) (lf 3691421721) (lf 3691421721)) (node (lf 66526426767385) (lf 8560181037701221892104) (lf 66526426767385) (lf 66526426767385)) (lf 8121147447)) (node (node (lf 981886983818403978) (lf 123155503644696) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1468229559387742274) (lf 8265105217603160948794) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1843297) (lf 6272640665065582018582) (lf 1843297) (lf 1843297)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 7822230229749414133804) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 1117019159478976584) (lf 14027448523) (lf 14027448523)) (lf 66528037642313)) (node (node (lf 1695879) (lf 11543830572) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 837768491569725492) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 972859991139221526) (lf 52232775721031) (lf 52232775721031)) (lf 62129856913489)) (node (node (lf 118207768879251) (lf 1117009265149542484) (lf 118207768879251) (lf 118207768879251)) (node (lf 102816351084699) (lf 963870381587365942) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454570648) (lf 7969660049559096819724) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8121032793)) (node (node (lf 88521223348365) (lf 8486457120597125791768) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 15033172040) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890896033) (lf 7969759136447480545306) (lf 123709890896033) (lf 123709890896033)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3441003) (lf 4630814725) (lf 4630814725)) (node (lf 7181131819) (lf 7527109346167288709164) (lf 7181131819) (lf 7181131819)) (node (lf 1513262256791060552) (lf 9150639015030982262860) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 109412288176133265261412394)) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 981883680853655604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 1044949471014486096) (lf 122609976631495) (lf 122609976631495)) (lf 1085498367919587536)) (node (node (lf 1677893641) (lf 6641530511643681980440) (lf 1677893641) (lf 1677893641)) (node (lf 12819316918) (lf 8265105215404137693238) (lf 12819316918) (lf 12819316918)) (node (lf 999920078253867210) (lf 7453250294686092181516) (lf 999920078253867210) (lf 999920078253867210)) (lf 16577716415)) (node (node (lf 123705863938193) (lf 774704902646890524) (lf 123705863938193) (lf 123705863938193)) (node (lf 99135754527527676485861384) (lf 126458065109076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772442819) (lf 7453340380972290916390) (lf 15772442819) (lf 15772442819)) (lf 3391803))) (node (node (node (lf 145137145552900) (lf 3408249) (lf 145137145552900) (lf 145137145552900)) (node (lf 33538124898317) (lf 1053936877918814252) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (lf 7584194667)) (node (node (lf 46732801187861) (lf 13691314252) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 8855392017465150701620) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 7969669054559328321544) (lf 48934106603545) (lf 48934106603545)) (lf 811059)) (node (node (lf 7969714099905612644488) (lf 8633886957998994522136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7969714097152671875092) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478226456714) (lf 128657893703776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 57731273482279) (lf 7453376411968333201450) (lf 57731273482279) (lf 57731273482279)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8855419025868775440412) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301381) (lf 1117009263874179144) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143297191) (lf 8781560015069509140550) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 83571943997464) (lf 112710479093893) (lf 112710479093893)) (node (lf 516145) (lf 8855473077860397006892) (lf 516145) (lf 516145)) (node (lf 119311307530389) (lf 972852294557827080) (lf 119311307530389) (lf 119311307530389)) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 116557561364552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171527438237720) (lf 9150422830154240180278) (lf 171527438237720) (lf 171527438237720)) (node (lf 119311441764505) (lf 5534689831825006821388) (lf 119311441764505) (lf 119311441764505)) (lf 2040055)) (node (node (lf 18143888236557) (lf 136349643374616) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 8634058113476532584506) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332287299617) (lf 7674728322658879438870) (lf 53332287299617) (lf 53332287299617)) (lf 3375389))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 15637815461) (lf 100067101294636) (lf 15637815461) (lf 15637815461)) (node (lf 13893198023) (lf 8634031101774372962380) (lf 13893198023) (lf 13893198023)) (lf 1621361844068098120)) (node (node (lf 11879456909) (lf 1080958477629521964) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 909818392448942118) (lf 52232641372183) (lf 52232641372183)) (lf 62129454063665)) (node (node (lf 963853893275631750) (lf 1080983766396960858) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816283967642) (lf 1116992771199664182) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844703002698) (lf 6272586616372495335436) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 136905708339416)) (node (node (lf 720662262378037388) (lf 9150548914451132366872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852101) (lf 16643981384) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976714698912) (lf 7453232291282698944544) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 9150422824656682041388) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178595533) (lf 8486466160781729382484) (lf 132505178595533) (lf 132505178595533)) (lf 131407546245291)) (node (node (lf 12013707411) (lf 100064618414134) (lf 12013707411) (lf 12013707411)) (node (lf 4094074917) (lf 1080962874132201524) (lf 4094074917) (lf 4094074917)) (node (lf 122609976533143) (lf 5460866824533992112136) (lf 122609976533143) (lf 122609976533143)) (lf 1085497268139327664)) (node (node (lf 5972893705) (lf 8633778871607937433624) (lf 5972893705) (lf 5972893705)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 999919527894007962) (lf 8560199054298754662412) (lf 999919527894007962) (lf 999919527894007962)) (lf 16510599358)) (node (node (lf 123156108116120) (lf 98966515908636) (lf 123156108116120) (lf 123156108116120)) (node (lf 1486246156249423938) (lf 119861129461846) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 15638225061) (lf 7453376409769309945894) (lf 15638225061) (lf 15638225061)) (lf 3522875))) (node (node (node (lf 145140366901257) (lf 3506553) (lf 145140366901257) (lf 145140366901257)) (node (lf 90673421238059478307651620) (lf 7896125292435443646508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 9150666042126304673878) (lf 14430150867) (lf 14430150867)) (lf 7584194605)) (node (node (lf 99516071190675) (lf 14362402902) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 9150548929844295155764) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 7674566185375712411656) (lf 66526426882121) (lf 66526426882121)) (lf 2023635)) (node (node (lf 972865490711117960) (lf 819738699897421848) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13758931139) (lf 136351925076026) (lf 13758931139) (lf 13758931139)) (node (lf 192420978090070) (lf 7674728321559367811092) (lf 192420978090070) (lf 192420978090070)) (lf 3244301)) (node (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 131956831289446) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 7969903260431649685546) (lf 57731273252903) (lf 57731273252903)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 8855473069064303984668) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 1080981565829988424) (lf 121509793800333) (lf 121509793800333)) (node (lf 8781695141208057757862) (lf 8560262136579375169606) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 1053925885017407512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 909355) (lf 9150666019036560490540) (lf 909355) (lf 909355)) (node (lf 119311307415701) (lf 720652914447876108) (lf 119311307415701) (lf 119311307415701)) (lf 132507192058063)) (node (node (lf 7822230220957885309060) (lf 136348770959432) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638576115739) (lf 117659958689846) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 6124985642184786214924) (lf 136904298930389) (lf 136904298930389)) (lf 2023655)) (node (node (lf 33537319477269) (lf 1008889885857742872) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035945575865442438) (lf 9150620990736868098106) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1585320401054597152) (lf 8560262110191096102934) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342116) (lf 7896026213243641315372) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (lf 16175145191)) (node (node (lf 14026940553) (lf 12080701492) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 123157382692916) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 972881981371777086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9150503894947532996662) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350219) (lf 7674539165976971395084) (lf 122610379350219) (lf 122610379350219)) (lf 1007675)) (node (node (lf 990879889489035404) (lf 8855446045267516456984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166948361) (lf 123158993305676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181492323) (lf 7969930276531855818784) (lf 7181492323) (lf 7181492323)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 117659287601196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 9150566961834990714964) (lf 132505178579089) (lf 132505178579089)) (lf 131407411765419)) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 8043699249423435006004) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 5682263782215928414216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958515)) (node (node (lf 88520954929289) (lf 774702703623634968) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235326147) (lf 8855473083357955145782) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 7010456383720266088468) (lf 14832853149) (lf 14832853149)) (lf 3227907)) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 131955757547606) (lf 129206509478091) (lf 129206509478091)) (node (lf 15637979301) (lf 7969903258232626429990) (lf 15637979301) (lf 15637979301)) (lf 3547567))) (node (node (node (lf 1155211) (lf 3391869) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8855473103149164445786) (lf 14698602707) (lf 14698602707)) (lf 15906726093)) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 7674593206973476683784) (lf 66526963769429) (lf 66526963769429)) (lf 1728691)) (node (node (lf 1270064576834273307) (lf 8855256894083166552088) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 13758931077) (lf 8633995063081749282874) (lf 13758931077) (lf 13758931077)) (node (lf 15101321435) (lf 8560181044298291658772) (lf 15101321435) (lf 15101321435)) (lf 3227925)) (node (node (lf 12148056227) (lf 136349911810076) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 136355548954736) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798886) (lf 8560262121186212380714) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 9150666010240467468316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 1117012562409111624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 8560262138778398425162) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 85771235688476) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8486322028001467220020) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 1044912087619141644) (lf 972894631594852500) (lf 972894631594852500)) (lf 16040911055)) (node (node (lf 1252047977019793426) (lf 1117004867103031372) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 94905178115550791936065562) (lf 128655075131446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570708) (lf 7231790286609372577804) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16577781943)) (node (node (lf 10478020867438799912972) (lf 8265060162915189489688) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 57729259987013) (lf 13690830920) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025179297) (lf 7305631313796454940698) (lf 123710025179297) (lf 123710025179297)) (lf 3293473))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 127555161325704) (lf 8855256905078282829868) (lf 127555161325704) (lf 127555161325704)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (lf 2040041)) (node (node (lf 7674638256168252833928) (lf 981883684142137396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 972886379418288198) (lf 122610110881943) (lf 122610110881943)) (lf 132507192074417)) (node (node (lf 1677910025) (lf 1080992562758418538) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (lf 1941725)) (node (node (lf 1297089471455658008) (lf 9150638986443679940632) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 57729796874249) (lf 136353133035596) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859747) (lf 7969930278730879074340) (lf 1859747) (lf 1859747)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 128654404042796) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080978823360118928) (lf 8855491114249139077204) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 1080966174479351866) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 9150503893848021368884) (lf 12148048020) (lf 12148048020)) (node (lf 1777753) (lf 8559955857719852957704) (lf 1777753) (lf 1777753)) (lf 974899)) (node (node (lf 119307817394325) (lf 810731500642664472) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161633475) (lf 112162668904506) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 7969687075554907602964) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 15235063971) (lf 837755297430192156) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 128657491050586) (lf 129206509461699) (lf 129206509461699)) (node (lf 129757540286628) (lf 7969930279830390702118) (lf 129757540286628) (lf 129757540286628)) (lf 3211591))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (lf 16175177901)) (node (node (lf 99516071190661) (lf 15704580202) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 9150593965840568942644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865689) (lf 7969876220142187741192) (lf 66526426865689) (lf 66526426865689)) (lf 958517)) (node (node (lf 120409073885339) (lf 112160387203096) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 8265096210403906191418) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967070935) (lf 7969930269934786052116) (lf 14967070935) (lf 14967070935)) (lf 3227927)) (node (node (lf 12148121765) (lf 1080949679992668188) (lf 12148121765) (lf 12148121765)) (node (lf 12249124497688531386380) (lf 1080976068271767624) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 135805726957799) (lf 7969885260326791331908) (lf 135805726957799) (lf 135805726957799)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 1351813) (lf 8634031075386093895708) (lf 1351813) (lf 1351813)) (node (lf 130306155323595) (lf 1035944469373550664) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526567) (lf 8560262135479863541828) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479126669) (lf 819738704125280280) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 8634085127377715462188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 9150666050922397696102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623157) (lf 9150666023434607001652) (lf 8120623157) (lf 8120623157)) (node (lf 103971162662587912732344344) (lf 7969930263337716285448) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7986798679)) (node (node (lf 981886983751221386) (lf 126454038577176) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 118211393151171) (lf 8855401027962940342330) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690018385) (lf 7453232285785140805654) (lf 53332690018385) (lf 53332690018385)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 8633886968994110799916) (lf 15637815463) (lf 15637815463)) (node (lf 14027448519) (lf 1080992560946430024) (lf 14027448519) (lf 14027448519)) (lf 1621357445551800392)) (node (node (lf 113259362467974) (lf 11543863340) (lf 113259362467974) (lf 113259362467974)) (node (lf 16174686353) (lf 8264979113515059462196) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 972865488697360416) (lf 52232775720983) (lf 52232775720983)) (lf 62129856913457)) (node (node (lf 118209782161559) (lf 1008923973335646294) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466155454634) (lf 1008906378532159542) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454554264) (lf 8191020978444014092300) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 13872496543863466164312)) (node (node (lf 121506840682645) (lf 8634031073187070640152) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745223) (lf 15435874376) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709622460577) (lf 7969786158045244817434) (lf 123709622460577) (lf 123709622460577)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 8486340038001930223660) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1513271052884082760) (lf 9150666036628746534988) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 109412288167125515646877738)) (node (node (lf 5570256915) (lf 1116991672963498036) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 1008905279020531764) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 999917872787210328) (lf 122609976631447) (lf 122609976631447)) (lf 1085498367919587504)) (node (node (lf 5972893717) (lf 85772107743256) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 8486466144289054965814) (lf 1597507) (lf 1597507)) (node (lf 999920078253867162) (lf 7969876222341210996748) (lf 999920078253867162) (lf 999920078253867162)) (lf 16040845503)) (node (node (lf 123705863905425) (lf 7822194192156302082076) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 15772442787) (lf 7305793449980110340134) (lf 15772442787) (lf 15772442787)) (lf 3440955))) (node (node (node (lf 1188989885655097348) (lf 3424633) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 59926403964941) (lf 1080958476085690412) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (lf 7315742797)) (node (node (lf 46732801122309) (lf 13691347020) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691307031) (lf 9150539922645040398388) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348809) (lf 5903651732698609958920) (lf 53332287348809) (lf 53332287348809)) (lf 679987)) (node (node (lf 972865490711134356) (lf 8855247886883911794712) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 97926090784102505085681668) (lf 126456320278586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 7453232284685629177876) (lf 53332690034775) (lf 53332690034775)) (lf 3326217)) (node (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 8634058123378647646346) (lf 131956428636256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61029942616135) (lf 7969885246033140170794) (lf 61029942616135) (lf 61029942616135)) (lf 3408201)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 9150566931048665137180) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323589) (lf 981902372551442504) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805189808295) (lf 7969930297422576746566) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 112711552835717) (lf 112711552835717)) (node (lf 909361) (lf 9150620983040286703660) (lf 909361) (lf 909361)) (node (lf 117112149942421) (lf 666609718516678668) (lf 117112149942421) (lf 117112149942421)) (lf 16175194347)) (node (node (lf 7822230220957885309074) (lf 117656804573256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 171531867439128) (lf 12214403126) (lf 171531867439128) (lf 171531867439128)) (node (lf 136904298930391) (lf 5682263784414951669772) (lf 136904298930391) (lf 136904298930391)) (lf 16712130791)) (node (node (lf 33537319477275) (lf 918817891968155672) (lf 33537319477275) (lf 33537319477275)) (node (lf 963883583311200390) (lf 9150566947541339553850) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1585320401457315920) (lf 7674737329858134196246) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 819749695013699628) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 8855392030659290234956) (lf 14966972619) (lf 14966972619)) (lf 16175145191)) (node (node (lf 14026940557) (lf 1080958477897957420) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 972868787232243750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13577312605488510992464)) (node (node (lf 7896026202252887867526) (lf 1080983766665396314) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 8265060179407863906358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844703002650) (lf 7010456379322219577356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16712007896)) (node (node (lf 990879889489084564) (lf 8855419023669752184856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976446263456) (lf 7453250305681208459296) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 11543314476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353743) (lf 8634040113371674230868) (lf 132506252353743) (lf 132506252353743)) (lf 130307900137643)) (node (node (lf 14161191059) (lf 981884783653765174) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 1116991671688036404) (lf 4094074901) (lf 4094074901)) (node (lf 135804116066455) (lf 5682227753418909384712) (lf 135804116066455) (lf 135804116066455)) (lf 974965)) (node (node (lf 88520954929301) (lf 9150287705672744402968) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 6272568606372032331796) (lf 15101305051) (lf 15101305051)) (lf 15973728446)) (node (node (lf 123156108116112) (lf 810733699665920028) (lf 123156108116112) (lf 123156108116112)) (node (lf 1486246157188948034) (lf 123159664394326) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 15906660549) (lf 7674737338654227218470) (lf 15906660549) (lf 15906660549)) (lf 3162431))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 8265060173910305767468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 8634085152666482901082) (lf 14698586323) (lf 14698586323)) (lf 7315497005)) (node (node (lf 117108257235091) (lf 14362435670) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 8265123228703135580212) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 7231871349203642138632) (lf 48934106505241) (lf 48934106505241)) (lf 2023603)) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1116994970222919738) (lf 14295802051) (lf 14295802051)) (node (lf 192420910940246) (lf 7969876226739257507860) (lf 192420910940246) (lf 192420910940246)) (lf 3260685)) (node (node (lf 1315075282931302404) (lf 126454307012636) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 59928820162635) (lf 136354877866086) (lf 59928820162635) (lf 59928820162635)) (node (lf 56631493189671) (lf 8191264189316566958122) (lf 56631493189671) (lf 56631493189671)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 9150620974244193681436) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1117010363385823304) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076843046387410583718) (lf 7969930299621600002122) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 1116976279532273688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516135) (lf 100067638165556) (lf 516135) (lf 516135)) (node (lf 121510330671253) (lf 936825696159399948) (lf 121510330671253) (lf 121510330671253)) (lf 16175194319)) (node (node (lf 1237015) (lf 1053954472319729740) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 119858981978166) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 6272559594774731063308) (lf 123709622493337) (lf 123709622493337)) (lf 2023639)) (node (node (lf 10478020867438799962132) (lf 1035911484024619032) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489704943750) (lf 8855491099955487916090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212121) (lf 6272613645666841002010) (lf 123710025212121) (lf 123710025212121)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 8043600165833586163756) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040845519) (lf 8855419052257054507084) (lf 16040845519) (lf 16040845519)) (lf 16712016103)) (node (node (lf 11879587985) (lf 12080734260) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 891820486613844036) (lf 119311441748167) (lf 119311441748167)) (lf 132507192107217)) (node (node (lf 1677910037) (lf 1080990363735162982) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 7896161326730020814902) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350171) (lf 7969687071156861091852) (lf 122610379350171) (lf 122610379350171)) (lf 1007725)) (node (node (lf 1318945) (lf 9150593950447406153752) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 126457528238156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892579) (lf 7453232293481722200100) (lf 1892579) (lf 1892579)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 119858310889516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353681) (lf 9150593983432754987092) (lf 132506252353681) (lf 132506252353681)) (lf 129207851638955)) (node (node (lf 12013756563) (lf 12483387450) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 8265060178308352278580) (lf 12148162724) (lf 12148162724)) (node (lf 9076770979996205891734) (lf 5903624711100845686792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007735)) (node (node (lf 119307817394327) (lf 7822194189957278826520) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 7231817312605183361044) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 11208532131) (lf 100066027552796) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 136353804124246) (lf 120410282221763) (lf 120410282221763)) (node (lf 129757943185604) (lf 8191264187117543702566) (lf 129757943185604) (lf 129757943185604)) (lf 3195205))) (node (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 7896161321232462676012) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8855491117547673960538) (lf 14430134467) (lf 14430134467)) (lf 15906726061)) (node (node (lf 86321931657349) (lf 15033524320) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 8486511179185817124916) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 7453250292487068925960) (lf 53332287332377) (lf 53332287332377)) (lf 135255098540210)) (node (node (lf 1270064576834265106) (lf 102264782405656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14295801989) (lf 8855355991966666555450) (lf 14295801989) (lf 14295801989)) (node (lf 123710025162959) (lf 7674755343157132083220) (lf 123710025162959) (lf 123710025162959)) (lf 3293461)) (node (node (lf 1351843) (lf 954848888547246108) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 954875276826345544) (lf 59928551710733) (lf 59928551710733)) (node (lf 108203214755541699262988326) (lf 7969903271426765963326) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 98967589650476) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 1080987063388209224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 8781695125257353756746) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 1080949681804935196) (lf 1187975) (lf 1187975)) (node (lf 167133284016172) (lf 8855256909476329340980) (lf 167133284016172) (lf 167133284016172)) (node (lf 990909030104334484) (lf 936830094608564244) (lf 990909030104334484) (lf 990909030104334484)) (lf 1080995317913796814)) (node (node (lf 1252047979033067543) (lf 963886877818667092) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911276715) (lf 131953610063926) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008925627905638552) (lf 7305577262904345001996) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 16577650871)) (node (node (lf 88521223397525) (lf 8855355973274968883224) (lf 88521223397525) (lf 88521223397525)) (node (lf 40136939708425) (lf 14227767368) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025113761) (lf 7969714100451206758426) (lf 123710025113761) (lf 123710025113761)) (lf 3326241))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 8855473095452583051340) (lf 62127843418185) (lf 62127843418185)) (lf 1925227)) (node (node (lf 1204243) (lf 1008905281637974068) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 918833285130944564) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 936859781019861066) (lf 135804250415303) (lf 135804250415303)) (lf 132507191877809)) (node (node (lf 48929945346057) (lf 1117021359777448042) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 8855392018564662329398) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 7969714092754625363980) (lf 122610245066907) (lf 122610245066907)) (lf 1933532)) (node (node (lf 158336117121048) (lf 9150666008041444212760) (lf 158336117121048) (lf 158336117121048)) (node (lf 57730333745161) (lf 117661971955796) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772475619) (lf 8560262117887677497380) (lf 15772475619) (lf 15772475619)) (lf 3227961))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 131952938975276) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 9150639019429028773972) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1062978719843958954)) (node (node (lf 29139004497941) (lf 1116994971498381370) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (lf 1007715)) (node (node (lf 119307280490633) (lf 7896017195049270280216) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235375299) (lf 116560715481146) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 6272613642368306118676) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 11476983971) (lf 8633913981795782049820) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 131956025983066) (lf 129207314768067) (lf 129207314768067)) (node (lf 129757942939812) (lf 7453277332776530870314) (lf 129757942939812) (lf 129757942939812)) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 8855401020266358947884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 9150639026026098540640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1941709)) (node (node (lf 117108257235077) (lf 15704612970) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 8855473082258443518004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 8560172030501967134728) (lf 66526963769417) (lf 66526963769417)) (lf 2023543)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468220762355195970) (lf 8634031091878768312378) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070927) (lf 8560226080294565445652) (lf 14967070927) (lf 14967070927)) (lf 3277079)) (node (node (lf 11611185285) (lf 1116978477548503068) (lf 11611185285) (lf 11611185285)) (node (lf 12249124496039062568972) (lf 1117004865827602504) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407277777095) (lf 8560181070686570725444) (lf 131407277777095) (lf 131407277777095)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793849541) (lf 1053958868151468104) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726941383) (lf 7674755370644922777670) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 10201653272) (lf 112711552868493) (lf 112711552868493)) (node (lf 401451) (lf 9150593961442522431532) (lf 401451) (lf 401451)) (node (lf 12544308436063486509076) (lf 9150666053121420951658) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7584211047)) (node (node (lf 117110136283269) (lf 112159514787912) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623129) (lf 102266795671606) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 8560226073697495678984) (lf 123709622509781) (lf 123709622509781)) (lf 7986798647)) (node (node (lf 1286173) (lf 128653061865496) (lf 1286173) (lf 1286173)) (node (lf 127007486173379) (lf 9150548933142830039098) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690018337) (lf 7453250300183650320406) (lf 53332690018337) (lf 53332690018337)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 8855247897879028072492) (lf 15637733513) (lf 15637733513)) (node (lf 14966989007) (lf 1117021358502264904) (lf 14966989007) (lf 14966989007)) (lf 1621361843598311496)) (node (node (lf 9731940489) (lf 918828891312324652) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 9150422829054728552500) (lf 131953275011216) (lf 131953275011216)) (node (lf 48934106488855) (lf 972867687720615972) (lf 48934106488855) (lf 48934106488855)) (lf 62129856716849)) (node (node (lf 118209782145171) (lf 1008923973604081750) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155454618) (lf 1035927976699035702) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (lf 16712122600)) (node (node (lf 121506840682637) (lf 9150539907251877609496) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 15704342600) (lf 48933166964745) (lf 48933166964745)) (node (lf 1013431976714764496) (lf 7969849208440028119066) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 8633913990591875072044) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513271053890756680) (lf 8043744303011894837332) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 131407546245347)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 1035926877187407924) (lf 3557187621) (lf 3557187621)) (node (lf 118211661586583) (lf 1044953869060997208) (lf 118211661586583) (lf 118211661586583)) (lf 1085498367919390896)) (node (node (lf 2214797321) (lf 702645109585575960) (lf 2214797321) (lf 2214797321)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253801626) (lf 7674737324360576057356) (lf 999920078253801626) (lf 999920078253801626)) (lf 16510730462)) (node (node (lf 88521156264080) (lf 8486276978811053899804) (lf 88521156264080) (lf 88521156264080)) (node (lf 58829979623499) (lf 131955623329876) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906709731) (lf 7453367402570055188518) (lf 15906709731) (lf 15906709731)) (lf 3473723))) (node (node (node (lf 145140366778372) (lf 3449251) (lf 145140366778372) (lf 145140366778372)) (node (lf 26941055082509) (lf 1116987273641525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9150621006130030886998) (lf 6107603027) (lf 6107603027)) (lf 7315742765)) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8265105214304626065460) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7231844327605877866504) (lf 66526963769431) (lf 66526963769431)) (lf 111830139851395718072385586)) (node (node (lf 972861642219094152) (lf 9150395792063801491480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953832472922519257092) (lf 128655343566906) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1576312652513886294) (lf 7453250299084138692628) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 117658213859356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61029942616103) (lf 8560181056392919564330) (lf 61029942616103) (lf 61029942616103)) (lf 3457353)))) (node (node (node (node (lf 1161964990027153412) (lf 3424599) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1368103) (lf 8486511165991677591580) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1008923970718318664) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 8560226107782356140102) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 963853892201398296) (lf 112711552966797) (lf 112711552966797)) (node (lf 352295) (lf 8855491092258906521644) (lf 352295) (lf 352295)) (node (lf 121510599237829) (lf 666609718919331852) (lf 121510599237829) (lf 121510599237829)) (lf 132507192090831)) (node (node (lf 7822230218758660702340) (lf 123154362794056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 5903624713299868942348) (lf 123709622509721) (lf 123709622509721)) (lf 16712130775)) (node (node (lf 15944730714125) (lf 954846689523990552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 8486511182484352008250) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1585320401457315872) (lf 7969885235038023893014) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 7527091331768779194412) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (lf 16712016103)) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 936842188833816618) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13577312605488510992432)) (node (node (lf 963870386017198214) (lf 1117012563684425818) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124085) (lf 8633995060882726027318) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844702937114) (lf 7231817308207136849932) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1007723)) (node (node (lf 990879889489084556) (lf 9150566928849641881624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120437257) (lf 117661435084876) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013430876934635680) (lf 7969759139746015428640) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 112161729380396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353741) (lf 9150548947436481200212) (lf 132506252353741) (lf 132506252353741)) (lf 131407411962059)) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 7822338320538517733428) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 5903588682303826657288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958563)) (node (node (lf 84122774184073) (lf 6641602569237720039448) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 8634085132875273601078) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 7969669061156398088212) (lf 14832853205) (lf 14832853205)) (lf 135255903944894)) (node (node (lf 123156108083344) (lf 8486313007608072929308) (lf 123156108083344) (lf 123156108083344)) (node (lf 113813212455107) (lf 126458199326806) (lf 113813212455107) (lf 113813212455107)) (node (lf 15235326117) (lf 7969885243834116915238) (lf 15235326117) (lf 15235326117)) (lf 3309887))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307602444) (lf 8633995055385167888428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 8855446081551400173658) (lf 14295916739) (lf 14295916739)) (lf 16175177963)) (node (node (lf 99516339626131) (lf 14630838362) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 8634058110177997701172) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 7305658325498614562824) (lf 66526426882073) (lf 66526426882073)) (lf 1859795)) (node (node (lf 50031738724379) (lf 7896026202248525037592) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867589) (lf 7822338323837052616762) (lf 14295867589) (lf 14295867589)) (node (lf 123710025195735) (lf 8560172037099036901396) (lf 123710025195735) (lf 123710025195735)) (lf 3178773)) (node (node (lf 1315079680977813508) (lf 128653330300956) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388921869) (lf 131957099724906) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808136231) (lf 8560199070791429079082) (lf 61029808136231) (lf 61029808136231)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 8855491083462813499420) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132676) (lf 1008926169741606984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 8191291228506517274698) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 10470088732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 909351) (lf 7896026217641687826484) (lf 909351) (lf 909351)) (node (lf 990910679573217476) (lf 936825696562053132) (lf 990910679573217476) (lf 990910679573217476)) (lf 16040943847)) (node (node (lf 47832447000599) (lf 1080976069815566412) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762026649) (lf 6493920523659648335884) (lf 136903762026649) (lf 136903762026649)) (lf 2023607)) (node (node (lf 10478020867438799962124) (lf 1080947480969412632) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535120453701) (lf 9150639005135377612858) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025212065) (lf 7010483408616565243930) (lf 123710025212065) (lf 123710025212065)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 8264961094718503436332) (lf 127554490237064) (lf 127554490237064)) (node (lf 8781650092566125297862) (lf 9150566957436944203852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712081641)) (node (node (lf 14027071633) (lf 98965106786356) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 936856482887630916) (lf 119311441748119) (lf 119311441748119)) (lf 132507192107185)) (node (node (lf 18143619768329) (lf 1117019160754192486) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 8043735279319965663286) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 6272613637970259607564) (lf 121510733439179) (lf 121510733439179)) (lf 892989)) (node (node (lf 53328528777241) (lf 8855473066865280729112) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 128656551526476) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925347) (lf 7453250307880231714852) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 8855473099850629562452) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1071986469458690250)) (node (node (lf 14161240211) (lf 981886982677020730) (lf 14161240211) (lf 14161240211)) (node (lf 12148162708) (lf 8633995059783214399540) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061472918) (lf 6272559592575707807752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974947)) (node (node (lf 119307280507017) (lf 8633850929201975492632) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 7305604288900155785236) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 123159932829786) (lf 129206375243971) (lf 129206375243971)) (node (lf 129757943185572) (lf 8560199068592405823526) (lf 129757943185572) (lf 129757943185572)) (lf 3227973))) (node (node (node (lf 1400971) (lf 3441021) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 8634031084182186917932) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 9150639022727563657306) (lf 14430134419) (lf 14430134419)) (lf 1974509)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 8634085131775761973300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 991349)) (node (node (lf 102814874558611) (lf 8633913979596758794264) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 9150503897146556252218) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321431) (lf 7969903248337021779988) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 11611185315) (lf 1035913683047874588) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 981896874993221704) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118569510) (lf 7453376426261984362564) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 810742495758942252) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 1117015860944044104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 8560262142076933308496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695889) (lf 1116978478823964700) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 9150404814656219037748) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573102740) (lf 972858891627593748) (lf 990910679573102740) (lf 990910679573102740)) (lf 1974385)) (node (node (lf 1252047979033059346) (lf 1008922873824018516) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015911276699) (lf 136351656640566) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843240088) (lf 7453151215494289850380) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2039929)) (node (node (lf 88521223397517) (lf 9150503878454858579992) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852103) (lf 14362001480) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 7453232287984164061210) (lf 123709890961617) (lf 123709890961617)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 3959791659) (lf 102266124582956) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (lf 109412288176133265261609034)) (node (node (lf 1543675923) (lf 1008905281906409524) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 954862082686779444) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 972891876573773904) (lf 119311441649815) (lf 119311441649815)) (lf 132507057660081)) (node (node (lf 5972893719) (lf 1117024658312331376) (lf 5972893719) (lf 5972893719)) (node (lf 174826577150006) (lf 9150539923744552026166) (lf 174826577150006) (lf 174826577150006)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (lf 16577847519)) (node (node (lf 88521223381137) (lf 6641602571436743295004) (lf 88521223381137) (lf 88521223381137)) (node (lf 99135754527527676485877828) (lf 119860995244116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15504007363) (lf 7453250308979743342630) (lf 15504007363) (lf 15504007363)) (lf 3277113))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 136350985551916) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898670224) (lf 9150666041026793046100) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1071985919098699946)) (node (node (lf 46731190542357) (lf 1105992) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405351) (lf 8486457135990288580660) (lf 3691405351) (lf 3691405351)) (node (lf 48934106603593) (lf 7305586267904576503816) (lf 48934106603593) (lf 48934106603593)) (lf 1007699)) (node (node (lf 119307817394313) (lf 8264952076524132401176) (lf 119307817394313) (lf 119307817394313)) (node (lf 8338874188302428700867) (lf 117660227125306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 7231844334202947633172) (lf 14832738461) (lf 14832738461)) (lf 3227913)) (node (node (lf 12013854883) (lf 9150422815860589019164) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892455) (lf 7453340383171314171946) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1206988891270258692) (lf 3383707) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062946280693907620) (lf 9150548925446248644652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (lf 1941677)) (node (node (lf 117110136316053) (lf 16107233392) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 9150620987438333214772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287234073) (lf 7674737322161552801800) (lf 53332287234073) (lf 53332287234073)) (lf 8121147495)) (node (node (lf 837755303000948874) (lf 117657945423896) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1468229558448218178) (lf 8855392020763685584954) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 14967038159) (lf 8560262109091584475156) (lf 14967038159) (lf 14967038159)) (lf 3293463)) (node (node (lf 1417381) (lf 8855355975473992138780) (lf 1417381) (lf 1417381)) (node (lf 12249124497688531337228) (lf 963886874261880904) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407277777063) (lf 7969903274725300846660) (lf 131407277777063) (lf 131407277777063)) (lf 3375445))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150548916650155622428) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 1080980466318344264) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941351) (lf 8560199086184591867974) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 10201686040) (lf 95118293049477) (lf 95118293049477)) (node (lf 401447) (lf 8634112148975479734316) (lf 401447) (lf 401447)) (node (lf 119311307530437) (lf 882780302010253320) (lf 119311307530437) (lf 119311307530437)) (lf 7449960551)) (node (node (lf 6641530511650192507012) (lf 116557292929096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120606745) (lf 8264979114614571089974) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043093) (lf 8560262102494514708488) (lf 136903762043093) (lf 136903762043093)) (lf 7986667575)) (node (node (lf 18143888236565) (lf 131951596797976) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 8265123232001670463546) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332689952801) (lf 7305793441184017317910) (lf 53332689952801) (lf 53332689952801)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 9150395803058917769260) (lf 11879620745) (lf 11879620745)) (node (lf 16040730831) (lf 1117024657037197384) (lf 16040730831) (lf 16040730831)) (lf 13282196226605860044872)) (node (node (lf 10805715085) (lf 1053936880133685292) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 12080185396) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 909818392046288934) (lf 52232641470535) (lf 52232641470535)) (lf 62129722695761)) (node (node (lf 819738705199775878) (lf 1117010364661170262) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 104466155389082) (lf 1080963973643829302) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (lf 16712122584)) (node (node (lf 121506572181645) (lf 8265105198911463276568) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 16107044936) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764448) (lf 7969903251635556663322) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 8855274919476792344620) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573325) (lf 8265105231896812109908) (lf 123709085573325) (lf 123709085573325)) (lf 131407546245323)) (node (node (lf 10403094675) (lf 12214951990) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 1053941275965325364) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068487) (lf 1071975466825269336) (lf 135804653068487) (lf 135804653068487)) (lf 1085498367650955440)) (node (node (lf 48930482233353) (lf 8486204919017992585240) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 8265123229802647207990) (lf 5033730115) (lf 5033730115)) (node (lf 990912328639266970) (lf 7674755338759085572108) (lf 990912328639266970) (lf 990912328639266970)) (lf 16510730430)) (node (node (lf 1008894837687255184) (lf 9150359765465805717532) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1486237360156401730) (lf 136353669906516) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 15638225093) (lf 7674728331454972461094) (lf 15638225093) (lf 15638225093)) (lf 3506491))) (node (node (node (lf 1188989885655097348) (lf 3473785) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 33538393350157) (lf 7822338316140471222316) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 9150639020528540401750) (lf 6107619411) (lf 6107619411)) (lf 7584194637)) (node (node (lf 86321931657363) (lf 14228217940) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841255) (lf 8855401024664405458996) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 7305631303900850290696) (lf 53332287348761) (lf 53332287348761)) (lf 2023651)) (node (node (lf 972865490711134344) (lf 100065759117336) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111747289283) (lf 131953878499386) (lf 117111747289283) (lf 117111747289283)) (node (lf 192420978090074) (lf 7453367392674450538516) (lf 192420978090074) (lf 192420978090074)) (lf 3195149)) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 128658296356966) (lf 1679437) (lf 1679437)) (node (lf 65427989127239) (lf 7674755355251759988778) (lf 65427989127239) (lf 65427989127239)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 1324114369164140578) (lf 9150593952646429409308) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130306155323533) (lf 1053959967663112264) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394278) (lf 8191327255104513048646) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 1008889888475185176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516139) (lf 9150638997438796218412) (lf 516139) (lf 516139)) (node (lf 121510599237781) (lf 720652914045222924) (lf 121510599237781) (lf 121510599237781)) (lf 16175194343)) (node (node (lf 7822230220957683957892) (lf 126452897726536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 116560447045686) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 6051198665889813790732) (lf 136903762043033) (lf 136903762043033)) (lf 16712130743)) (node (node (lf 18143888187405) (lf 963853888912949272) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 9150593969139103825978) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457250336) (lf 7969930271034297679894) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 7822239236948668891180) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 8855401037858544992332) (lf 14966972615) (lf 14966972615)) (lf 1908967)) (node (node (lf 11879456905) (lf 819754097288069172) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 972870985852846122) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13577312605488242360368)) (node (node (lf 963870385950048390) (lf 1117015862219309152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124077) (lf 8855355989767643299894) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 7305604284502109274124) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007707)) (node (node (lf 990878240020267148) (lf 8634085116382599184408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 119860458373196) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859683) (lf 7969885240535582031904) (lf 1859683) (lf 1859683)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204810) (lf 116559775957036) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 123709085556881) (lf 8855419056655101018196) (lf 123709085556881) (lf 123709085556881)) (lf 131407411962027)) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 7896125296833490157620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 5534689829625983565832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 958547)) (node (node (lf 119307280507029) (lf 94568200896536) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 6272586620770541846548) (lf 14832853197) (lf 14832853197)) (lf 3195139)) (node (node (lf 2617548835) (lf 8633886960198017777692) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 128657222615126) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906709701) (lf 7674755353052736733222) (lf 15906709701) (lf 15906709701)) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 8855355984270085161004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 9150593986731289870426) (lf 14295916691) (lf 14295916691)) (lf 1941739)) (node (node (lf 117108525670547) (lf 14630871130) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 8855419039062914973748) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 7453232278088559411208) (lf 53332287332425) (lf 53332287332425)) (lf 1859763)) (node (node (lf 1270046982634954770) (lf 8264961083723387158552) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 117111747289221) (lf 7896125300132025040954) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195727) (lf 7969885233938512265236) (lf 123710025195727) (lf 123710025195727)) (lf 3195157)) (node (node (lf 11611185315) (lf 131951865233436) (lf 11611185315) (lf 11611185315)) (node (lf 59928551710789) (lf 136355146301546) (lf 59928551710789) (lf 59928551710789)) (node (lf 108203214782563847118798918) (lf 8781559999676346351658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9150638988642703196188) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 1080983764853276744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 8560226109981379395658) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 909375) (lf 8264961099116549947444) (lf 909375) (lf 909375)) (node (lf 990910679573217428) (lf 972854493581082636) (lf 990910679573217428) (lf 990910679573217428)) (lf 16040943823)) (node (node (lf 1252030384833749010) (lf 1080976070084001868) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 7010429357724455305228) (lf 136904298930329) (lf 136904298930329)) (lf 16577781975)) (node (node (lf 10478020865789331144716) (lf 1116976278525247512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933166964805) (lf 9150666026733141884986) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 7231844337501482516506) (lf 123710025179345) (lf 123710025179345)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 127555161342088) (lf 8633895976193365557292) (lf 127555161342088) (lf 127555161342088)) (node (lf 1712209) (lf 8634085144969901506636) (lf 1712209) (lf 1712209)) (lf 1974505)) (node (node (lf 14027202705) (lf 98965375221812) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 972885279906660420) (lf 122610110881991) (lf 122610110881991)) (lf 132507192074449)) (node (node (lf 2214797335) (lf 1080992562489983082) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 8265096208204882935862) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 7231844329804901122060) (lf 121510733373595) (lf 121510733373595)) (lf 1711434936395595836)) (node (node (lf 158331889221656) (lf 9150620972045170425880) (lf 158331889221656) (lf 158331889221656)) (node (lf 48933703852041) (lf 131955086458956) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859779) (lf 7969885242734605287460) (lf 1859779) (lf 1859779)) (lf 3506485))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 9150621005030519259220) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1071986469458690218)) (node (node (lf 7748434236364146507923) (lf 1053944576715079738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 8855355988668131672116) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798001593970114710) (lf 7969660047360073564168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974931)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235342531) (lf 12482838586) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 7674539170375017906196) (lf 15101304989) (lf 15101304989)) (lf 3514795)) (node (node (lf 12013838499) (lf 102265050841116) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 126458467762266) (lf 129207314784459) (lf 129207314784459)) (node (lf 127558517031076) (lf 8781559997477323096102) (lf 127558517031076) (lf 127558517031076)) (lf 3162439))) (node (node (node (lf 1663115) (lf 3473789) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 8855392013067104190508) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 9150666044325327929434) (lf 14698569923) (lf 14698569923)) (lf 16175177933)) (node (node (lf 117108525703317) (lf 15436177510) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 8855446060660679245876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972287513) (lf 7674728314962298044424) (lf 48933972287513) (lf 48933972287513)) (lf 958549)) (node (node (lf 120407060603027) (lf 10201137176) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 15101321423) (lf 8560199058696801173524) (lf 15101321423) (lf 15101321423)) (lf 3211543)) (node (node (lf 12148056227) (lf 1053928081825792028) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386436) (lf 1008918473160097864) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407277777123) (lf 7674737355146901635140) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 7527082324569524437036) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898083468) (lf 1080990361923141704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755017) (lf 8560289168072744091736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 819749699509993516) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 102266661453876) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 909809595953266710) (lf 1761367) (lf 1761367)) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 1008922874092453972) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911211163) (lf 954863182198407222) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117012018962530456) (lf 7674512144379207122956) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 8121147497)) (node (node (lf 86322065875085) (lf 8265096191712208519192) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 14630469704) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961569) (lf 7453250302382673575962) (lf 123709890961569) (lf 123709890961569)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3391851) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 837764093523214380) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 8855491109851092566092) (lf 62128917192777) (lf 62128917192777)) (lf 109412288176133265261609002)) (node (node (lf 1812111379) (lf 1080962875676033076) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 963869282075738164) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 972891876976427088) (lf 135804250415255) (lf 135804250415255)) (lf 132506789224625)) (node (node (lf 2214797333) (lf 6346382606463792283672) (lf 2214797333) (lf 2214797333)) (node (lf 12819325111) (lf 8043744286519220420662) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 7305676342096147333132) (lf 120410684874907) (lf 120410684874907)) (lf 16577847487)) (node (node (lf 123705863938201) (lf 94568469331996) (lf 123705863938201) (lf 123705863938201)) (node (lf 99135754527527676485877768) (lf 123159530176596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15504007331) (lf 7453277330577507614758) (lf 15504007331) (lf 15504007331)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 954857684640268332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 8486484176279750525014) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1941613)) (node (node (lf 46732801155093) (lf 1138760) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309031) (lf 8634031088580233429044) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 7674521149379438624776) (lf 66526426882133) (lf 66526426882133)) (lf 811091)) (node (node (lf 720660063086346376) (lf 8486313005409049673752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 8265136760400524181660) (lf 7305631310497920057364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260681)) (node (node (lf 15235080355) (lf 10469572636) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 126458870415456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 57731273482311) (lf 7453367404769078444074) (lf 57731273482311) (lf 57731273482311)) (lf 3293511))) (node (node (node (lf 1207006483456303108) (lf 702645114081869848) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1062946280693907596) (lf 8855419034664868462636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 8855491124144743727206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 15906480301)) (node (node (lf 99516339626117) (lf 16107266160) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8855491096656953032756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 7969885227341442498568) (lf 66526963769369) (lf 66526963769369)) (lf 8121147479)) (node (node (lf 981870491076804746) (lf 119856968712216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1468229559387750471) (lf 9150539925943575281722) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1008928926708973774) (lf 7674566193072293806102) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326231)) (node (node (lf 12148056197) (lf 9150503880653881835548) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 981901273039798344) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 7969930296323065118788) (lf 128108608413863) (lf 128108608413863)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p33633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203a402c82f10091fd641787f48fcf20bc3f34791905e1e4241dc84f108520de42788368fe7213c3f947e5909e1f923a8c87d0ea120c643e883c904b21f441847cf8f9e2092408c7cf10211fee3e787fa9047208c41d47a190461e82410c84510411ef642287bc8f2f21143cb474f90da1d3a3e9c86d0fa51e76436879c8e6f21ec39b487190f21cda42dc8710e6d216643b87368dcb216c372485390b21b923a8c8530dc900363a8800c8e9f1d3c0064f538182045a75fc55b1d7d2b7e3978ade9dbf1c3476f4ead80ea3ab272dc05d1cb539860588e6087bb01dc1ee409780e2025a049c071012538f602d8e3c87bf01dc1ef43e380ee0f8a10cc05b0431094e03a8252849701d4125424d80ea0932724c0751c91094603a8250871b01741c6412d80b204b2097c059025d02460388090811f01c4047409580e20252095c059025504a602c81289c7301cc71c417f80e605fa0bec07302f90e3e02e838e872301741c8438b80ba0e2a744c3531d1139de0248e769c63016c7184f51808602940374f4f8cf61cea7a6c5b706b93c3678680609de301640a58ef09e9702fc0c3816e9e9317040154f47818a049e02c81269e8b19c439d47ad909e1eb27a1c5b50cb53d0633f827c9e7f161c6e94f3d8b32071a1c9c05d07253cee05a84588f9b208c3e647ed8f9e1fb23c0c86b0f013ce6063802a9e6f0aac1968e4a9e6b047c06b4e5f8092397a799c0b70846028a798c0b71e5f10940514f2d8d4a110a795c0ab03613ca63eb87589e4f1e0c3ec4f25816e3c8e03a80a287c301dc1f04f218542028a1f2c07707c93c7e02d80a29e3b01a478081ba9e370d2478cc3a106f90c4609a8118861f0c441878e4a9e2f0d342e94f158eba1fe242ac87310aa1b92789c03300c13c462c384449deb1d843be8ef49e1f016425c81288fab21743ea47e18f9e1f82786cf01036d3c2e03e80631df71d743b44adf88ce158c29547c190e61f02501c7790f29273e26c85a6934703845e1496180e202a41398efa929325244b08adf01ba273a4a4c94901b6037c5014949934603844a44f098e6e218443988708eaf1d5c402481590e62052431c86510c51ffe43987fe9e0f03d416a4eeb814e3baa437c86f0e6d3c1621380a29e070b340f44ef7814a3bda3d3c86b0f4d3c063ca875d90ba1d7277fc135036d1efe43e87be9dfb168c0e6476790da1d9a725c6e50e6e392c429487590ea1cda77dc04d011d1ea643687a89df307f413e4ef780e2010c04747db90ba1f6a1c0c34909520e02749c0451d253bd60308001022d3bb603b87af8842028a3bcc85d0ef11d4e3a987ae9dd701c40d08eea8eeb21ac3ba47a39dda1e8a037c05700dd3bce43587a28f0721b43c147d790d61f5a0c0c07303013bc606281269ddf1dd4776c86b0eb11dbe436876e849f01d41274e8780ee3a1a3d2c7530f4920fe439883e9dd7012c0474ee98c721c92426c6ad0eab1d544264ee784020b4a0c1c07303053b9634787469dc713ec21f862108bd3b862ac84949dbf141c3934edd83ba077c37947578eae21a276dc12305f53b66041841e9daf0d7c20f4ed58dfa187c3914ed382da064a768c0b503953b3e381837909553b3615782d49d831cdc2c78ec110e13b2e38787269d930764015450f8e1a143c3934ec78206125a762c2b105a93b0e2c587ff1d8321cc4144ebf837a03dc0d54ebd88d21424745c55b01ee125a3d9c7371d161eca75dc2b101fa0b5275cc54f0e75215e42b86e48f1b1e34400c86510013ade40d882f0f8d3ad63fe881390fa204a759c4ab1d631ff4404c87d10113abe43287b29d5b078c1264eab8e0e139c08a84ac9d5319c42a783d70829117e391858b10c62194415445588aa027422f4ea78ba61ce424a4ea58dee1374231847e9d47004c013837483af075c0ea83289d430ca474fc07503aa093226ac35309a93a7603b842906a60f9274dc0c5020d3a6674c8d03073e33fa74cce951a0a0e8c67e4e97885e13242bf47cb90d61f2a74ac3b5073a3402749c057015a055c0374e918fba1dee422877a9d1f0ac41694e8d813e02840154e8b90ca21d20ecc1d703b21bca744c05d08520e2a743c42b07c939d602b80b51ce93a16056815103893a0e3608e818866028a73fc0cb08f539f62aa841a9cf71b9c37684d08e171c2c3944e798e26318a73bc0ad00ae39d60ae806e903b21ac40e4e73818a0422738c555083d39be04d81ca9cdb19fc39d4e6b884a1172734c0b30549135603b842907b9133e26a86e9099d16862d0873a9ccf08042ed4e5d80ee0d3472e4e658846398e02e834b07193986211845c9cbf015c058806e9cbb0ffc21083dc9cb7108c1c54e5988e611d43788e5785a6395610581f783ee00aa729c67f1ca3157439d4e4f8e5e0f143318e4d8a521cdc4098e4b90fa21ba724c1db049519063978663078a1902723c7370f5a213c43b4e458cfe390e2aa873a9c831bc4374821505f538fe39783c50a5d38f63048e309c77032c06a81aa9c7303540bf4e3793de0cc45b34e3588da11bc0154e339c6619941008afe9c6707f41008a249c63076c10c4e2f8e5e158c23385289c5b199c1fb4e2b9c5613942748ba09c572e7427d8bca9c5338a459084fb168138a627284e91645389e5e98be51c4b138c5d447238dea1c8a711c43b087e30e2710c3790779) (ReplayFast.packedGroup 6 0x1d6c3ce8185031a35040548f8312c2023c6da8255039e3c0a01cc157018636fc6798d9f0ee600e46a041719eee361201cc0af044e36d41a18d8502e200e40e782cd031a1dfc4084343844e36d401c81cf045a37b406082e31eee1ddc3be874f0f4a0d0c10782950bba17a46f78de10f4310c41c647739b3e33cc1138db5008601c40578a03023232a43d481cf017e00f41668f910ee61e8414a81e91bde095434982a49953010c0c28e851b56061c6b2814d018a041c0938ca7855e0b4a501ccf3045a37b41138db5039e01c405780571b0a0b8c7bb877d0f4a083c14a85e91bde3d746f048918aba3d3a42ec1571bba0a4c061417182e23592408c0bf1f211ea67bf8d648edb10bc1c9476b8f660b3a35ec7130aea1d2217ec7630ff6111213cc6710cb509d63388e5084c71a5c3a24261829607340e288910aae1cec13a866d0549097e2da85d2847b19b40d2c68b0cb105c60228f7e82af0a34061411980b2028a061cdbf194e36746548dbd02ae33bc0d28d3d005e217408c825f1b520a446eb8279013a02dc6e782fd00c63c2c3ac875f04c2098c11e87810f2e05bc0b881b90186161c72642fd87720eb41d08dd51b8a37241a585fb071909e61488dd7005e32a465380610eb21d6c3af87810ece1e5c03e81b904aa0984131823d054a05bc0b8886f0d76030c4098dcf0b0e14a212fcdbf1b3a36f40ab8cef034a34f442e8119005e02cc17e82911bae01843ac875b0ec61e043b387fb00fa095412f823d054a36cc0b7869d0d7603046e78d8304f2052c7b0844489471af439d42fd9b3a33bc08c802f1ac602fc03087590eb61e043b3816f047a01f208cc02f030a06240c68da91ac602cc08c81c484f30eb47138dc4834b36fc054807102ae33bc6ce8dbd034a36a4251828f1b820bf40198035006236cc6e28d6312c209e40d3873a85fb01843ac875f0eea1e043cb81b90ed6360c06082fd1e6605ba3b5c0590522375c7c98e811e7e373a2c2c5590e75128e0548185030e25846b18db300960744019808f00c20954121c75b0f3a07aa0d2cdbf0152055c6778dbd1b3a128c1478dc1034a36cc0198242834b02a44b0804d04e60692121c0610eb61dbc12181a11ac602fc7c744a39b7e02a40ab8cef1b7a36740c289611b660a3c6e08243838a00cc0e880610486358c08cc1590296374408c8d8284873e043ad4119818201843ac87750232128c6e982911d31055e6ce8dbd02ae36a41218d3d1b7e376c0c4803904be06de03e876b0f2e06da121cdbf1b3a36f40ab8da91eb2089c6d98071015e015c12182911bae1db46b1814d02b6360c6e880c1140616123b6c1d1017e00f41668f910eda1dcc3c087a11e9608f40f447a78cee39423bfc7730f4207b2121c071015e015c0c281871dee25846b182551b6605340ad81d11b0637441488dd7048616167408dd284870304251858502321ddc3bf87a90f9e090c0b685648ecb042408880c905a5140e2dd865a88fb02bc03741579b7e36f46ce885d08fa34f4281815102ae360c6b1818d01821d946ed47718d1a028a3b2c03704be1dc2281c0af044e07140e68db3030a160412f803903a201f414887690eca375c3bc879f0f4e20740f48243059a0c346b1834105b61d0c7a98dd31b0615a4062849f025111f6057847d1eb1069604982a5034a19dc39d447d9b3a05446c180c102ba374402b80710146010c1488dd71d02109c2188dd31b9e37242518583073a04643bf87e10ff620441bd84410a060d0c1a283e708fa0dd46e24f59815e3d626edc2271b6536fe7b78dbf051a376a7ccc0c5025d3e5e3aa88529f2b01541ba4f9380b23c127c8c03d1f1f0b340724f6f850e3dba7c6ce931ac93e2e01781891e193dae7b583149f130d2c1c54f8785e23e1617486f29efb10bc7be4f83805a012c02680611aca36d43ad81cf1f030b343ce81ec8ee30b3403e80e50ee21da27bfc14d00dd3df626483909ef7053c7874f01876e16240348f0103713de6217838a9eef0b8c7a94f7585560c527b9c559092d3dc633d8e7c9edf0a146de4f6d8846115a7b5c7bf10dd3da61a583749407161425181b9140604627b3c4a9023907de07681f69eb707347ad81c49e670b6c799475d8eba01927b2c4311cc53d8e2ab873a9ec316040e64f5f8e261d127aec43101453d6e2ab81ae9eb3010c0374f57901e1b927aac7751ea53cce18683409ddf02ac20680929c4f0ee47134e998e86375a74ac2790e75104e1a8834f0de509e602682790826024a716c0611dde3d4a713c5d11ba921f638985750e8921ee0a28f0c90f321c4416858a90ef02d422b48738fea21c2436c46510d70d8423f4865808e01ba17ec1351ea50bd617a86eb05f921766e0828f1b79216e022806e90af186474c484f9c56389a422c05d1e65210e1db8e948c871cb4321463f8e5a18fa31ec72d0c7914b6397852c8a531cbc294483d887a38b2167c6f9059d121637b848489071bdc24144818dee120218ac731062914be397852e8a571cbc29543198e620c6218bc731062d11fe37b847e9073219442b483590ca20d2406c865101920be439885a8fdf21cc3f7478b90e61e2a006c85d00191fa642e88388f7721743dd479f90ba1e7a3b8c85d0ee11f4643587e88f931f443e447b98fa21ee23c9c7d10f2520b6417882c903720bc40d480f905e)) (q (ReplayFast.packedGroup 6 0x155c0df81aca03b231c18188b2a03723cc27888e6a033007c0939015025e3e9448150178eae120280ac07100e6053c0a981a89d333a6443a50139f4e11fa69dc18d1a7540460278092a01f048c234849509a2134c2178e629ed7199411f8f6a83c307840f186f2a01b1bcc0f18328a0172054414858ca01317b41bf500787be0f942a78fc2a00b03e416c50038b0615a2800c31f02f93ffe05980a29ffb10c41c84ffb84de07541254ff380b23fca763c5570a0a11a47634ff99e46028c03983289fef0fb41f48d189feb1d5443347a98f520dea09dcd21027634227f9c05d099d3fc621887449fdf02d40538d1e94070e84501837e9fdb01440864feb8c12086277dcefb00f93fa641688709fcf19c432b40bd817a03046854fe580aa00aa7f1c5bd1fc31c643794fdf8bc60df27eec0cd025d3f6e25b8fd9885e0e427ddc4291f753f5e18f83409fab0c7c125478f8f1e065a13bc2771fa702a40494fd18aba02340d84fcf88b216a2395c5170e553f362ab8fb89f97118c26d84809f93154c39d4fc78aa612527e2c70f1b893f0e23885428223031c0be410b8222004c0854fc1840e0b4a7dfc46b09293ef62a88ddc9f770d4c1c64fb98cfa1cea7dbc6750d913ed642c87550d613ece05580929f63013c2038faf869a0dd27d6c7290dce17527d5c6350e553ea637785d89f4f20144384fa58e1a1c9a7d1c54d08d6125a7d0c2b106513e7e3ff847e9f3b11ac24d4f9b840e0b5a7c8c2b105ad3e3e10382d89f1b0db424d4f8b82463e0e38d84d69f031c6c17c4f7f88d212627bdc20105b13dbe723826a9ec31bb42ea85d300aa0d3c1ba4f5b88d2125a7acc36d0bb13d2e38d812305f13d2612383289e7f20043e14f338b6a1952797c54f07ae1502785c5511df93c263c888709e0720a42c54f018e36048c28484d09dfb05e42a14eeb8b7200aa74cc80109011fde3e987f69d2b081c7474e9383f2329a322c5b90c893a16418886e9ce311ac2a04e278dd215026f7c54b0e7537b62aa8f449bd715546ee49cf8366273a6f3c6930146377c6f0c4530b51377e0e080a29bbb19d439d4ddb81c2065a6e9c69b1ba3191c39d4dc58c6a1c926e0c2470cad36fe43782ab0f7e0c626decf090e4536d615883229b670aac18c4dab82060b626d4c8631081367e3a083249b3b109422980a29b0b1194297478f8fe61e3a6c1c071014e028a6b2c54f0a8d358e41b88529a7b013c0484cf387c20f941a68e7099df0d241d38ca986fa280e794806492c302d4797485d8b76195242dc5570361204601a839b0f570df43d4cf2900c51e7e02180908eff1aec3bec4270d351dde23885408edf03340be47698cfe107229dc53b1c711d3e17081168d7f0a9435c82348c8b16dc015460588e2152c2b6854085e3049c09784b902d107a6063819b02f9071e1da81718e42189a03fc66f1e8500f60be818101aa150201ccdbf007205c46de803d19e601fc0a28daa80ff00f46798131029204e40a08de91b0a35940628ef10252127c38d84bd096a37841788d41005e01fc05983a1074e0e6c6f38ded1bbe1afc2d18455038e15740f4407f80ca1d643eb837f06f60a4c2f483451bba37b46ef82e90b8e1bca01ec131015e00f46d5813f10b6359201ec03d1d2604c40578d6502863bf46f4403d844e36d40e78d9f1bce3e3409882271b6a050c01e82cd1bd239dc6ef8f591a8206341fa807f0ed21e7c0f643578b863d221a1c6010c0a1bca178c0b31dd60684025827704e602442c2876482e30a340b842698ab61cea130c7150e89068e2ba85a482e300e40b88cef034605146d441b986ae0d5437941a39b7e02cc0b88cef007204c40a08d63029204e46e88d83018a04a425e8dc903720e841cd83a71b9e37146ea85a30d7e071c22a81a303d3102c39d41b9807204c40b88cef0292374409c8d831b7e05046b180c51e1e04a425a8ef10e3602cc1478dc105d207340e286f30aae1cec3a28645174905c66df8039026202bc42d80391ac605c409f8da882e336fc01c8131015e3d6c0988f5882df104c1ba415788460e32072c10d0ab606b2061c469092902fe41c88170a5100e60618dbf02ae367c01c885d017e35940b780e51a8200bc03087590eb61dd43b38f7700fa361412a817103723e2c6d541b9818a02cc0a58ef1054a098409481cd05e204642ba81a78d261d120b8c1571b7e030c01c885d017e35946cf80e51a8200bc03087590eea3ddc6c280c502de1d6c3b3807d04aa1d7c3cb805f02e236ac0dc81a7016e379c78085871bd23dec6f541a7854a08d435c82951bdd05c606280b302963bc41528129039a0bc411a85750d721d12072c16f017e35946cf8071015203940d081a71b5605c478980611b6a00d474a8dde82e31d643af87750f2e3ddc0dc8d8500b20a546f78f931d02379c2c38dea82df02fc6b28d9f030a03946a0802f031201846d58759016607143ba814b02e1039605f8d651b3e02a47c18961011e02446da825504ee073c0198f130eb21d6c3ba879d1eee07a46c282c3018a161408740bf8672367c14c80bf006201843ac875b0f021d9c3b783431022039416582c70e9e350403e807f0cd609a43d587bf062a05ba3b9c4650a511d3e6cf803100c21d6c3b78343102236d43ac87751eee361403880a904e6046414a82a50d2637ba1a1c03100c2) (ReplayFast.packedGroup 6 0x155c4fe89150db21b4c7b58a7f0e7218ec186908102da245c18b80a30f8e1e440c985ab015602dc13f828303ea094a0c9c5550aae27f42a98c4f0366070c0c980dd135524a66389081187522a684286bd0db21bd436983391ed6353c43e86810aea1bf4454809d084e1a6421685a90b4a2a24638850d2102071461d808d0cfe39f2454d0850d7a1b6437a86d306723dac6a7887d0d0222a4455892b210239b448b48a98df6421435e857510fa353c31d869b1dae180436c86f50da60ce47b5830d0d0222a46278915125216a42d28ddf141124a6842887d0dea1a0448a80a30df6180462785751e7e02d450485a6922b245484089289e7f028c6ef80ab1e7d29fe53f908114dd313e627908118553cfe0d6885b018e060a504c6f5210a21f4340850d1356136437e87010db21b5c4fe80dd09023cfc83f49ab935642044cd49fd941242044fe48a99152113c47e80a291531b5c36985a90b4a136428688a91cfa105c32f867f06be21c481a8a769153360c05388a91ca6071276bc3e51d3a16f42398f8509ad353e18690850d7a21f419c85750db21bec36b86d30dea152c6d384711f861814300816b085a0c5c7f987c30f92136440087370cbe42247b586630682353c47e8bc514b62edc051847f010a3b5a844d08510fa1bf4843cbe90d2a2fb26a7d0850df6353c238857510fa1814216908709ae41a402e83530d2a028c22783dea10f421443e842d0d7a1bec1748119089e1bcc81dc42d0c9a0d6c1ef4ff38aea37cc2688ff31bbe1dba300c57510fa1af428290211be640ec2d28ef105d211a426684951cca180437950858dfe2f42841cddf20d5420636986d5078a198c42c883b0c79206641d8818a0ff41fc35e83390aea2f6c58d854b1f860cfc0b5831716cd41fe35e887d067223f45f488ff16361a6434a833f01462fb45b38315062e08fc0b5816d14b627bc04085571bbe06b283ed07d0d7a21f434088fd17d223fc58d86990d2a0cfc0518bed16ce18f431f83c5078608fc5db8a5b0aaa113c042867f083541f643e868117d22f6c34a860517da0f0c31e507b80b204a400f80a2a0af01ec19b9056a0f31a3c83bc7110e8941d637e8722a0e719ac1fb507188d241be38d86f2a0db048c38d9068a0d7155c2d4506988e215047dd84d6a0c70cdc83150678e7206b40d5804b012541961eb841c9f5f17542e980551f5d418e335807b20c321643f983fca0bf1c6c266505d856a03c416b505b90e620f282cc6830b6218f282bc1990f1a120a82ac5131f45414e02780968a0701dc03a8502a0a3036416c504f85321ab2826c07100ea19f46a8504b83f209ea824c5150e4d3dc603b80711ee13d3e2ac8f4ea08f1c142d88e4a9dcb1c4477250458e123712821c43b0d55410621e8878a07f3e9c7e5503d8a361c9a285c50b1f4940762aa901ca07711a42ba90398e2613420d2c66d034940de3729035900a11fa819c481100a1b92489c66b122540c62ac8f44a05f03f47bd502d80ee01d403f502b8d121b0a814c68106721d1a813c6ef05a5409606c8f7aa047152c6a7501d8cee4072453c07700ea198c03f88a6a043154c2828f5aa03b01dc038844d0835353e03b80730ae2151269ac0751a9e34d40c4818d1ab534d66a7807100ea344c0c38d34922701dc03a86651225406e1e2863c9d630f142944da388ca1202698c07700e615346984da19d6212026c9c7b9100d0396038801f002201cc07281a89a6311ac2a348cb8ac21d2231ac6350e5117de2fb86f284b7096c00f8127025e22e628789028f8b10dc22dc8590eaa1aaa189c83b0f89096e18988d3003e04bc45c88cb112e408480e825b02da3694477425b803e04bc44b8339013201c403a80730e261af43a484b9054a116c2ac901b1b463684699825b1145116e479809f013201c4039845b11c623fc451843d00f634c26a7c07100ea01cc6948d93031e353a80ed02111a6007c09783131172232c44b833106721ce437a87310e261d1c77281a50d0223ec47b901d1145408603888b90e7201d413f829f003e04bc45c88cb06721c4c3a4874709861ce403a80710502027c03b801f004201fc103869b058216cc379501d8b62199411f90199d0a18fa80ac731065e3daa6f4c07700ea1984333891380fe244a6d2c07700e634aa0d2c07700ea06926cacd95127219a44534d958cc219944554d5183f20a02465c8c70626225c1a088b90626234c00f812f00ee01cc46588ef1a5711c42bc854891970cc4156801f024e04bc0b683170f86200480e88cb0a1a154c6d248cb80e201cc6958099039623cc6ca818f1aa2053c07e901511cd22e600f812f11720d0425f84b90e9122e600f812f1b4e37a480c88cb06063dec45c5019803e04bc6f48f5b0626234c1a08da5803e04bc6d286bd2035369644b807500e605b46d0828f1b494056038807308ca13c42408d9b031e34ca6f4c3411bd137ce2ba85a6919b01dc03a8665119937a600f81270e76197c6f480fd203937a600f812f1b4e23bc06c831311a6225c37a87310662239c23286bd20363a626d3c07700e611c42a3431391a6007c093812f202a40646d383410625233603f88cc9b4f01c40398739035a3bc40d7431380ee3af403a8073203a03d416a873b203e1bbc2ae85510cb6406c47188ef11f60f146f48df30626369a80fc07100e6))) (q (q (ReplayFast.packedGroup 6 0x139427d8bfca20700ac15f8eb588ea1bca42bc709034d210e42b88429b0b11946c28eb508fd440623a81251f0543fe18d8748a1fb1bac19250fb84561b2287cc1fd050543de21686c4a1eb13c424250a7a14e059a6d9c32d1b6521061bc85ee8c8720e44208642a1e707542ec44ad822612b2878c8690e4543be40288691da943b626e8c24a1d7015420f50e986e2439e10485d8a1cb28640708c5ca1c720e442050e18dea1bdc57150df80aa0a0a86ec33513d1436e19a89eca1b32a7c19889c8a1af2aac19a89e2a1ab076c12950d38e121d22868c4ef09e2136c6094dbf865a1cc46df50cf865a0cd44eb50cd86062c62769c4ef09e22b2a0fbc1ff03ed368637f8da09aff14246bf4d9b8dfe366a669c43719a538de1988ed2925319cc494488989b22222668c3a719a136666cc8e36a0cb153c83250c98aa2432285bc54d216d242e2ae890a8c031c4c30050598cc24162799c66f1e65229e33588a69d5b193c75650c1a18243340494efd87c20f7c01483591dfa0942866c0150499432e39c87450e961ba418f8542a19305e42a250c78e7243160bc90c38a861bc419450c1813a093401483dea17f10f42c550bd885a1d1285dc6f90e620cb442c50b98dd60c8a3f8c72310c61fc285bc179212542d615b82f6a167417c77850b18c5a223a857c3390da9000e001820ea15b1bbc30950ab8b6a19bc2ea48c985c62322854c6f105f5429e0968f9902d142960558094a14710b4328869aa1431c4c23885790999427e2bc8fc2a13b01440874da188c6368284dcb5b0662278a84cc33113c936866cd84df1b41366e26f8463095d34ee19a8337144d34ce6998d3b1b35333e2a984968287050c6675097816e02cc2d55095815209cc1524cd387423e124c9c9970c36264a42bccd310ad3a86194826f1d41360e553830712ed210e6698d051086341a669cd8319a53bee0178efa8f3f02943cf509388d6150a848c5bf0055423e1a58e5a878f0d1c1f483c6a11b17ec3d0508b83b6093277dcefb00c1422602083ab06c909861308340a10b19c42e083d50ca935360e982189253091c13e47d9809e023a3e9ccd7027235321b1c3a907ea00ec1a2908512521f643ed87d30ff20d8c2798440a10b0ea41fa803b09c2139c1b187f70881420627084e709da314a83fc04900dd41f62ac849aa06b119423f500f90c211947cf4fe99fd216427f9c185200114f629e817e8b3b167439d447b88f61bca699c18f030e34ca7c6cfa306e93e167c283ad076638327c2cdf7077237ea7b5c54f08353d5e2ad8f5a9e7f174c674c6ed0935339e6728ce9072a339a66fc39519bd33461cf8cd08eaf1d5c3914ed78eae11fa736c3a3075e33d271bce371bf20eec6fd4e3787620ecc7084d9987360e9c1d28e029b070e941d083a71c3935fe38d900e9a9f34041cb8cfa9a5f19e439d4ce38e121ca2498c1791261316638a8c5899a7334c1db83b91c21334e70583bb1c1933461cc8cf6999b16cc2ea46158dda1b9c26946118c2a1b9c3084ccb999636640c68d389997063c0c38d2e995314f420381a892471dd408b491d88d215647c6490d87ae1952485c67f011a107a005c00b19a633240c48cd08017002c666818d19c5002e0c781871995000e00580031951241e33a85d28b0b19dc2c2488f8e121c92446c0df0909222e231847e90230d1440848899112223448e89069113223c4468889123a13bc445488d911a243449184fd1215243627384eb12192236447888909c6223248ec05d00b211a42694907920e13dc279890c920f247427e890698e71c3c3924c718aa21cea62cc05b00b20cfc15b82fe989f19f41038c1f9f520b4a53fc05b00b20abc17d4a158e123ba2504c05900ae282466f813719d128260a281391afd27f602e805b139f16cc30948278e063d5c767462588c63b3c2c58809104d07b60e787d90fbe1e743d2882303da083c1818624800b1d7c3ee83a106f6001403149ab8ca2194c30649378c061bca499c25312630adc192492b8aa206c2494c345072e0dea3f5c4410ebb1d743fc401d802e007401180291c6a12623eac7d50fd52456746838c915316ec32e47c7880e1f0e1a683dc8dab1c543a341738a4e05ca1f9c35b0de509061b980510bb1064e0c98b67210a1c0435e833f1635064e18681930482155c71b424183260cbc1208e6d14b509065db8701210a064c37d8601178a1cd437e86d70daa41f44208801174e065627a886a83270c34842887d0aea1bf46a78193115224cc4988c7f0d2e06541208a10832b421435e887d0dfa22a44998193126231fc34b80a31a9e31c419c85750db21bec36b86d30dea05b418b87c30f8e1f24400879110361cdc297865f078624543008c55032a0fcc61d49158dfa1b5c2a9855518aa30ec1f7847f09ea307a454d0850d7a21f40c98d4f061a0ce436c86d70da61bd434c869518e622a450a816d062e1f0c3e387c910021e4440d87370a5e24542a9855518b230fc1f7847f09ea308a48ac3c30cbe24dc49c80a30aea1bec36b860118b2065461f83f3889e16a46c18e7c832b0fcc1f78195139e11fa454c87d0d321a5449b89390aea09062ab8ddf1e7e16a20c9c7011636353c84286bd10fa1a0419c85750dfa1b6436986f51152154c2aa8557189e28244948699032630cc33187370f92090418a41938aaa) (ReplayFast.packedGroup 6 0x3bc07b81011122488c38490d3231e1cec90692170de60c74447862d0d3602740e69066a447156c28a849b01ee47bc90c4e9d9d3a049c26b5221892a13645a0d1d11682487290cd1d116822c7228aca150a2a2244234846123de171437c922123b62d0490c5221a3de14548e8521f835606bc05381cca43b2c4c5868b1116362c6470ac43d16991456236889107c6156c6ee8a6d08d21bc423091ef0b8a1be428a8455243e05ac70a91db243621bc409921c9c2b0c0c8668b0b16262c345888b1b087e0f1470a521f81ee156c0d791d31d7e0054049521d97de2f7471f8adf1861486e397872d18e948665a48b4516622d4c2b18e4ea3231cbc3968bd89e1f10fc5a6c3c514dd2d061808988883f107c20e49af88420f922e2c55b0b8a11ac0bc849b23ea03dc90d8b148b8b46442ad85c5135e125424d80ef01ee3c3c8ea889123c2158437c8b41060228544d94b41969a2d1c5a78b2b0a0e393c2338b40935f11a42e2857f013a156c44886ed0dd246445f285150e4e073424481b10126013431c85d68b8b46442ad89af093603bc0808ddd092a2f94384918f0a0e223c39d920d0c5a171434d8ffd085a0d7474652178b6e16cc746869a935f22442ad8ddd14da1ba48f0921908c2464437c8be5231e14543938489111e18b434d809d039a06ac0b589af242e486e1808980a3cb0d7401551918ab6486c8c88495093603bc07b8f0f23ca475615b833f0e2a475417f5191a3fa1bc4374833f2321486e2ad921b093603dc8f282b7224a0cfc38a8ead86463ab4379521ba3fa486619f91aaa42f1cb45a38b2b242b21bc4098e3ea4271bc4374833f05f148461b6920f869a0f7a8f2c30323c9483615e85b90de53c0e37c8c7d18722a1460e83c5066610ec43990729c2b158c70a45158ab61452537c5631e0638ba536ca6d0cc619943308a6ea41710f421c8c16951b2a3433286611521482690486630cca29c2904ca8f0cd63102903c6650cc228e2902c719042a16cc317860ea4071ba42438728a40311a42838494a3ff2f948fec303162947ee10b91f98c26183c8fbc43107154796183896e8a2b14548f2470b80f206ba319c6330e1547d615b833f064947ce15b833f064547c623f8801109546be39791aea3df0adc19f8715232147b621e807b07f130fe1ad85d2951b32143348a8e94db29b461f866b151947ae1a683e294db199c3348a6c902f12ac4068816a3d31bf46de51e7860e26128f2c0f7093925561838954935f2d3418089aea3c70ccc52b51e1866629528efc333138d477607b8520a323464419151db866629722dfc7190b7e1bca8ecc55b1bb9475e8b983e2a3ab422c19151d3849a0ca28e8c303060e259a8e7c2b720e1473626c8dbd8dea36f28e5c3b5075e0e8c6fb51c98c6e176a8e3c5b903e617528e2c6750b6618ac2e951c38a9a37728e0c7170de546fe1828a92a37b136424b51738cea45ca879d0f3049946ee3328a7886570adc19551b9853e0a0a8dbc4652197118c6304d8586c23612863d0c70cea432a8bed17d139146d619a8333137d3b662ae8ed8a367037c24050f38b7243ca8d8c5af0ba546be2329012946b0c0c51a4a33860628ca8bcc21522f130562788c14a32f01ec0cc518d885a1b028c1c555232d432e8b9918307c9431e33a918c9dfb1ce48638efd085a432a8d6c8230fbd463675c918ca3571ba43a451a9860628a28d3c867106e17ba8d2c2a90e0a1d4254cc6fd15313bae2ed85d506e23baa8d1c4fb1579468631b86c8a33f0adc81fc71905f51c3637b8b191622199481f46358e1a18d229fc53f0de5404e37b9012928b037c4a246e38dc60b3a8cec47123371c6c09184d0a33311342d45197889a16928cac44d0d81464e15180a2a323422c85a518f8e121d128c6d17323060f7a8c5c04d012d46263758724a18b1544862518788c612021f9c35907e546161818a2ca307108421691818c6e1b028bfc6650cc6287a1fdc07b07f545f619b8a1aa2f70ccc52751798e3242d27b7c07b1edd45de03d887122eb1fd41fd517386b60d348b8c6370ba545be1ba85d8a2db0134048516b978e45a68988aaa9df30a7c77c516780f20a028b2c3031619417e7c1905f0246148a8b1c5b30c56175287bc42121ed458623c817b0a85457e21083dea2bb0cfc8adc7150e91303e26f84f5181d3e9e7d38484a2b30adc7f1515786361bca8aac35308520f7a85cd0b90e91454e0bf8328a16742cc26751518e261bca8a7c42108b9453638b8616a29710842d25149860e26028a3c1e7059d451682c8da92235450e37f89e4883f0f94210841ea28303ac79a4f3980ee125424b834d1e71436e86d8ab4a27f44fc55341e983d2169a89fc32d16ad44f6458913b92020c0c4624eb79d6e0c6289cc32d16cd3c0e40a8f02a26f0cb45b45135804e005c0865133860e25ea898c303161d44be1838986a25b0c1c4bf512b86062c4a894c4730055449e0fe85d8a24b0cfc38a874ca247206429751218e22185a78bc35b1e2d447e202873aa15f1a04857511d8a1a133288dc61b20e9306e27884f51835446637686e70999445e3108722a21b16cc886511585f2444e066817e8dc71b8c240511186062c6a887c0b508b94436317860ca2170cd44f84f099e120662884c63903fa176a883c83f10921aaa871c70521c5441619a89ee97fb)) (q (ReplayFast.packedGroup 6 0x158c755484786c2404a412c3c520b1099e50a82668be317c4386c825108d099e3868ab904ce28ac0bc88911f7a1c3456985511e06427c8fa8a95155613c457b8561156e2aa421e895b0b161864556882908c61ffc240847f01b20d7c78781af009a175a57bc1790aa2150c2a286f11dfa2bda781cab10e1b1be4133889114563ef40bc85510e1a48248ed8f03213e2f1c5f88bef17722f4c396843d09b620bc41481790aa23fa42c581b30ac206b486190c10a893c0e3868be49da710ac1ef4af79da60ca2386ca2b02f215444488267213e37748fa8af722621c3419991a88e1b13c453686f92222459421e8303219a1cb47f481b3035628a406c870c95ef28ac0bc8af698d71bfc3ab8ea498530d847524b478d021d12596c5b30bad2bde8fa91fc94eb19d48b14a338cea176a515ca2b1122099c5588ac314ea2abc4fe8aa9154e119451983c5156929d65158267155528ae8f78891145528d62b085289457099c5968a3514ea1cd41998a2b15022a3c5388a6515cb11941e28a3789de28ce1b0843915c928ae1998a3309e20ccc39a9185060611945158a3706c210e41e28ae588fe0fdc563c7f3100529d61338b2d146a29d45ee920917722b1c2778ba8958f46bc1b08ba894eb44ac8b28ae509e246bc1818361161528d651a8c6b15061be453a8c39183a2b1c6378c7b15ee0d847278f030ac241e253acc6b150629d2596c26722622f1a572c30315ca19ac3318a3695cb2cb43328a2c946b0ccc51a8a8494eb2b9437c8871100a0c0c5958b2310da2d1a511ca230cd6198c53a4a239852199453349fda2fe27f45114f0f835606bc05380929db311848094ed3a1e6093475fc01500520dd2635c72f0e5a31aa261c4c30de538565cf8361175d31e636b9012988f16cc7f04c3789ea46ba541ca830cc619945354a83986e19ac5414c0d8c6e080c2ed4bfd86d217625d8d1db15712bd657a895c969b13c427a84f913212d063348dbc96731c0437e8b3895f316e40f985d8883f157433d801701120dc420f4af7a4361be45a78a8518f22b1c63d82a90666411a57ac4f309ee3072573cb4f09de2ca2572c30309e22aea569c6ef0b72474a560cac1177d2b1e637846518a52b0e5618acb15f213bc5714ac395863b4c8d14ac3958613d456d4ac189f62e6a55dcb3709ea2c8a54bcd83175125764d9899709de269245dd21912ad1456231901287f314548688bfd07f1222628a90d1131e26948408c4c8a2b22ec4448514917b06ac7ee81629177311c62984e91801222626f84f518191fc605a8ed88a2b307426e8c6287f331342718c0884cf156c133922707f1099e70a83f9158e0dcc1b5836d0a2a156c6ee87f108d21c4c75e920d01ca099c444922284cf22ec072922318b2099c46048bb917a22ec91147f187f20db42ad8ac71bba14541af8a6d0fe22b9c554895d15762a5c5808af1169a2ba254bc95d23de2a545608a968fe32bac5728ad315ea2be457b8ac317620f1437f84e908761fc41fb4ac78ab62d02560cac70c422b0255dc43d087e2aea57fc55b01ee3afc80881ae95db1bd44174ae795ce13ec2718ae895cf2b2c2728abe87f328541fc495d95ce2b5c5778aff15920f1421c8a6e87f338542ad83f908d642dc2bc91dc92b71c8c434882d0b1610f455b43f98ab6377428a91ef1122256c2348ebd092a13644ae8ab904cf099c83386211b05099e5768a6d156e2a4c3808aaf0e4636f44308867156a1fbc3aa8aa9087a0f1435883f904ce286a4adc51512b63c3a54bc72310c22ad440a8aad155e38bc1e28aa892bb2be454b830512b9256e2ad84d9093a03dc4ad8af915d2139c4b24f0f8ab6377428a889123de3c3c55852038b621a0c31f4f0fa4062c045788acb16062b647878ae8a4072a5455b8ab51582480c7714aed8e5e1cb45764a958e021bfc54a5203955a158c55751dd892a477424d51d58c42187457e4e158562040c16a4ac195762afc70a8ac0a0cf258c1828a9a92b7256c4ae84ed15c9256e27f84e512b52b163108ac4958f2bfc3108ac697632b0c3108af695ab148424a49fd8cd62b5228ac55b0a2a27f45a0c46b216e05e42bd92110a8d27f628a837306d6156c6ee8b410e121cec2e785cb19c6480c37984910a0e483415f90d31d1a488c2bf89fd231d2d0628a837306d60b0c8338b4108d21c4c9068bb101ca488a5d8cc5922752d065d890670a2a0db42ad8ddd23aa2d02839c325064e01d49004b41909e2d025d8c51506da0d7c2ad8ddd176127f64fe869aa0cf156c6ee851506da29b41af86f91d7a46444278bb120ce476c5ee8bef17e248745dc50679bba47bc8334bb194da1be48f0919117c22f545d88be314aa2e8443883c508761fd483952278e76173c447498f89fe139427d898ea44b11a48a840e5813207340725223a40200ac0ba91d2a3ab47d40ba91d4934f269c27685011819269e4c884e9134d475609491d4a44302742bf4f039e0631ba90ec3c520b5485e036815ea4030af415f802aa1a701cc03881ae8a2b156c28a846b02f2126c07b8a1523ea4862316c7010dfe2c422e2c1cd035914562ad91ef0a2a3af490092188a2b285428a889123de17142ad8ddd093603dc9104515912214542b091ef0b8a156c6ee84610c5a38ac833c303243918b637c91db17de2f747278bb88a2b156c6ee85150936) (q (ReplayFast.packedGroup 6 0x19c483251738a964a92823c55122e53efe33e92ae8f5315347df46018aa61802393c70f0e4d10663969046882f106439c841686230eb401a8062800b04d400283a10ef60c4400480010f514b662a592d8a5db014c7518108a5d7081c14152e9827212ba973c05306e94b9605a8f04a5c319d410092e0a5c719d4970c6370ba94b7e2898ccea5bb1cc4198882ea5b71a4c05152378c3648da71bc3cf0a811e3623280dd09021e3471b52d98ae216a296bc4270e8946c643a88010902404c163835f2362392a96ad2d5190a199c62052d58cc2198c62152d3809e014c0d452d18402409a2e2c07300e21712967c07100ee1072966c07300ee151a940cd9919f24a0468352cb824a134c94584d0a5931c6410a812505f54b1e30f92c5860e2aca961ceef1d694b0608f82faa57f240c18188c6a54f16cc052c719042a47e2049c0a501254a662db836b0ba548669538bc6837b06f494c51ffa3fe2ac28bfc5db0baa16dc1ba48bba2fe486445d52bd8cea0dcc60652bb8dde1b9c17c52b98422079295bc8f70c3e237a3c1c7830eb5369e2a88da6a56b181c37952b388ca120a958c7190c252b9e036823695772aec573506786e6419a072c55b21a603dc07252af8b7207d42ea52ad836206b40638feca4fb014c0864da79b4e49f4015516f8b7245ba839c02b02ea41ca955c47306b93aae15b8eda95d71c6c7554adb95b640d457552a984a60a02937d01518cd082e105926ea54f2ea426e8bd29b7f08fc6df5233a466137c27a8b9ca54b15b47e152a38cea3d8a950c36b08da126a94fc66b0cca2ed294ec07300ea0ca28b7c67522dd28de21c8a3707ee1b7443945c58132171294cc183035948ee03b92989b1318446c48e88a2e705dc91d506f88e241ba670d17307bd1f4e02a85d282832c2c182897682671f4c0a0813319c14a6e0668126a5330d34015529787c616dc1a685d8a2df0054014916ea52b0d8460e4f75865a3dd2949cb01144d0d661ac83dca52301640689129025d4a3e37882d4a51b126c810849d0dd21bc42378e350a26074c591c12905f52aee55d84fb164548a637886ef2451438637c90e0a51710bc1c6528989b2133c1fc52878b6a19d4936c65b03aa49b2942c2af20dd4a0e1ed8f32a5030e6467f527f82ae1e84363527d8aa249f20b0c12102c149f623c817724fa3b4c2a3527d8aa248fc2a183df02ee3a32865d1db2196314287bd0f707c149ee3448f3296472c7c59184f11651498e36492630d8549be72a926124dd49e638c8eef0de549de1a59260a4eb057c28f49a7855640524c7c98f134d49ce17d927181a21bca580caa5047e2c02937c0ed05a93ad638d8eb4a04f409c2ea526d8496196a935c5d50dde16dc2dc82d701da00aa930c2b3056a00aa833c36b20cd3bbe15c9260897f013c77744b5897e12d437952698242057a933c471247d49964a8895ca4c7109c22b5261857600aa600c42508ad13fe930898d09fe3002930c4f909e2264292fc6d708fd419e081925c95eb10e42c8495d95ea25748338c52a4bb417416b82b300552b963318ae4833b0674066815e94bf312c52f525b8e3611d415d86f2a4b3156c71a802b01de125a92bc1232336133c239838c92db25a4274896ca4ab048c17a525381ea0b62928c6f105ed493e2918f8b0a312b9e5738b3ca49b2b045d48bc709de2f92560cac109ea13c45d0524b88763882924c667235d491e0298375021a0abc20940c98192032c3795245813a0732921c2bb05ed49060de80a28ed315743b4523f8aa2150291ec0cf09a548e621c9238a47711e42a152378cce36f2861c5b50ce6091c32b923702f215448618743064d48de448923697eb10fc9058bf4a4730d842778dfea46f16d433982470cae196c21683dd069a449a91ac24723e539f63398f629897312c26f8c4b09f225f26c3c47707bd33ce2748aa698972eec276897a94bf297c6c343cd879a39f252fcbd309c226221e6ccf3079a3a1a4a8ca5f09ea13e44a84a5f94be14044a94c0f981e30142748c4aa4672e6c2748bba981748cc27a84df181548ce62284e917fd362638b860e9b0f31344d284eb1811336e6c48cdb0742361a918c12709a547461998a4aa37f474445dc71d237e22ea917cf6304cd48b60df85aca45716942d685771bbd48a61ae9200a44f0d2c1c7444b8896114c7fc50cda19a2ad2911c46508c62f2290ec50d1be706fc6f952158ae23c2a8fec68310811c9e28b8726a3c3155c6f38744a3b711942338c4ca353113c22380a29c7f156c24b4819903238fa74ecf031d3914b631e88190a59468e3969214a1231c5c37985bd212146161b3849a8f371fec3cd4963860a258a8bfd21915712d1e2b08b469db71c6c76d516588e616f48e0516388e63f8a295c8cb0a5544ae8958aaea26341e43618f310d811c1e2be87448dcb1c1c15486e4a2234784558483985521c1c41c500b89ce402c717500da01a474a81ec709207943ce21683f307c9434640c863ca18301747ae50b7878a0fda6fec1b90725350e1b08dff1bfa0fb46a1508188760fda833c4fd181140461bc8e1084cf3fa4133485190a2162a7f4c2b11dcd3f8623991509e0710ac1f04efd86be3b0e10085d69d5711cc3794af788420f82569c0ff04160b5a54ac361087213bc761903490a320b44284a2b9e1e013c0d7495b88ce) (ReplayFast.packedGroup 6 0x249244bc897114524962ad90d2923f03d486948ffa71a23fc31088de91af1cc439688d69237246c26f84f11249246e48d84e5123d354621e85909a6b118c26f8480915719ec967489b80e201cc0d4889b115634d244bc89711f623bc47188d31a5308fc6944d4180e201d46a84d2980ee01c403a807300f6350469483c502da235a699cd331ab14b3e2ac836d259d2356397873111a9221e4438307116543461e2866321a214a266ac099238a19d436086c31eda1024251487f80e201cc0d4807510fe33529cac5531bb94e4e04f80230d1e21f41c548a980ee01d44545391842a08da9c7c661205a24ea7c2c07b07f9356e30c83a71f09352e387872890ff01d469a8d5b1a9604d443f4d558cfa07f41404ccb999635529c6c619111e240a856c6eb21593e862a585469e4f0adc94e48d980ea01cc7d0438187023c9c0b948ab915624e411f88d8a6c71c442dd9362a71711c42a44eeb8cf63baa9c4c029004e0b029c3c67b0ba54e160fc925299d315641b68ce91eb115be3968663105d0afe1e7856f0a8105ee2da8027048e0afc6e0807f065210b40bd83dca1cf19f41b990e69253091c4949383850202a4048538183f209f27afc5791ebd4dfe19b882ea6fb185c7448654a6f708840af53798b0e06ea9bbc1cf041d10362068d3ca6eb4b6c43e53738afa069a9b8ca0501be2742891c127004a086236fd29d04b514b629683c50c821b7c891452d8cc60f14296536f8b761a5432b536d853a0a0a9b5c5490ede135a9b4c5310e754d9e17d927320e204a28bcc33f22f14d96340845aa6c71a5430653618096025a9afc1fd0cfa17529aec55906da1252961d2c3005544c6347862b0cea44c28c0c67523014d6e38886950c1d4d662388358a3fb18748fe535794ae2f9c11f8b62a6ab1ce40d6514188d60adc0bd9140a6a711a49a8c71b0246134a22fc6ff0ac6117a3eac54b0aae05fa1b2c73904fd024e1a383c90faa0d92021c04301254d3e0268fb29e0311a4780534da042154c282934b80a61252759c88b08c63aca758c4671d614d2609181648a7b14fc19443238ce6091c19383230dde034c29e865aa68f1ae485153458cf6176a9a1c0c70196150a928c55b0935138663289b709c2315a70dc6e924a1382634d84330e91381e21183909baf18dc8554dd5842a08c26e4c5a5016a169a6cbc6f7105d34de69b8dd51c0e17b470d4d379a6e37242f18dd69a6f17a42f28e089a5b34b40c681871a6d34b6696818f1b2d35566aa8d1a9ab334846ac81891ac14d066a981891ab935566af81891aa94cfe0198062a67b0c7c01e533b88561f0a99cc5cf0e754cde0f0824a88171cec20584a3016e116299ac0d1025d483e210920ea6673454998c2851a253a6e01480270582104a4a0c0cd025101160228e9a827f0b3409f818f12810436022810ca65f10a41a98392a65b0abc02882d483db17a40f6837ca65725f40da89e4915f19bc45753298c3617ca89ec5b322794c9e7a8822ea64b0f5c6b253238a9615c42a1412b818a04aa8a5c56f22961502990cb0d06062aa298fc54d213d4c760918166a63703f416c458d8ac6163298cc6131dde3b6a8c4c20123120b4a98bc2010cea409a98ad261005603a416a46138b7a0e1c30943518cea08048e38e670baa0b5c1a8805301d200aa989c6ed0a86151c1ad8ed2a62310ac1ee53098de21bac26853058dd60b4a933c21505e9358e6b185eea363118c8d8513d8c5e1752883c3db0a81424e23a84d2a11338c4118505ba20e18f2504c0552475233e2bc92668f5f01cc05a87ae91830fa484448bf86920dea0f1c24f0496078c32a48b58162165c60048af8b6a195a441c68b0d8502860508a151201028645888e911064c2c478805b00b2139437f8303118a316417a92f705f6234419c86f111ba028447e8621222e10fc43088670f8220543aa83171eea05ac11d88af117e23e433988b4917f017402d86610d561a04341912111e922d632b865b0e860f0c717930511d922be11d88fd114219a411f86ab11f21a0433786568143220c8ec80a086031a2c32b40a1a616028445888830606016c02c88c505f61bc4180809b00ae072c0af848f1bb9224e2a690929107285445880a1261623c402d805900ae0fe428c816501b244f462c82fb054e23a448088e511a21bfc7e5832d20b522063ff87e28603016402b81671d1639ba050c8f10142026c1808881110622bc0e6930911823f1445f845d141222d2441c30111020c1450a88c086034c4444188cf0602224a467ca15119d4c4604d81cd26222212449ca1511254c4647880a101360c1c4808fc511fa117450488dca0b7016c02b8807100a1ee443482cf0e46079c30c8234941310fc5044f0b8cce416a6cfc6eb0dd205e46cf8f0aa6174c2c987c70912014c369848884a61722c4181871511894c2618388b0a60f0f0c32a488386060c1c441431785560cb418b53058a9a150a981c63b0d354c06337873aa5ff0e6c7004dd19ba2150297ec54d0e754bee0708484a5f31c4c02e805908e215e426b52f780b6016497ac6ef0dce0bea979c73105561d42978c2af1dcd31ce31c8c72a02f405c39152ef89520012957c68b1e6537063398dc0a54b078449951b5a2162ae23b4c08d0ed1303633a8c0ca2fb46d48be50e98cfe43a2884c67d22113d6633d8f58a0cb))))) (q (q (q (ReplayFast.packedGroup 6 0x322c64681292246250405d82ed1a1605cc1878d168f3b05149bc47899a9634221d1c6a10d4a34941118d14867b10c434d4171845a34920a8c1970f121efc6d9833c800f05c40034041852e349a003cd110fd2001c3ce8d1a800f05446908e771a321fa468883a31a4a23fc05680570bd20e641a2837d0fb61fe40038d0902324b942168d1f1a3a010468a86a91399001e68883a31a4a17a40a88d211cee34641cc83451e7a348c1be87df0f4a1f743bd82e3041e001c7b34151874634943f481511a3e23fc02b92e482a31fa41d18d2511fe02b402b81511eba346a73ac8ff050e25869d48d148f3b1e743ad47e984ae3442313c2931a210e8e0b88d11045a07b61438d1482e34e940568057043a08841128d0f1a2a349447f87e90146346c0b884271a3e07b40a893ae82e323fc02b8d2702e2178c3518d1f12c239d42108d231a42347439083a3094222fc8d68626a74b015c00880470092343c68c8221044a345469287e91a360d140f68d1f25ca349c35193a48fd3015c05688ff0146108c68f84311a4e1a842148d1d085e348c30c82210d8e1fa46908e771a32105c7fb83ab17f11fa639083b50b061114314c7f90fd218a23cec431015a015c791475b851a344a12bc2951a4d07ae47f85e90bca346c7ae8d2683a3027404c81d119924ea41428d1483a307443048d1b0bfa349401983a700ca1d6c9da879d1a2a095c0f553b5816e347c01985dd276a346c501849f051e0a4468b8d270c06181c9e08d09278b12a49e1c7431a454f06176812f24e3033c93853b5816e347c01985ff1a4a0ee403285dd0ec2208c1468d110c1217fc6938d2507721a8431147a38f460192002c0af199202cc686828d1a2204d4019809d000a346c9e0821905b601843ac828f0eea345c08d82e705de127c6fe4005816634340578cc9016e347c00284a91a460a3c14893b51a2d4f06014809d0719138624f84a909c14efe3eb877527720b6c1768d09277704e408d53b99c7a38c468d85dd0bfa0dfc9d6c3a71a494ea602b80af01454cfe16d82ed27523422879c2db061a0cfc19e8d169e3b4cfc69190f3094234840a98d0d02623c7468b82ed1a2201a43af8797013a026c79293791a3d3c7609882891a2a02dc68f85871e3906160c2817ca1e743cc99fc3a11a3e02dc68a8289050e4ee468b50f382462e721e3c05f0166057c0918131016e347c04e83111f12346c1a48f1b07423ca43f08d250ec64cfc9dd4311816e347c0598d0d013a34647fb8311075a1d643b187d10ff60f1c22085250b02161c2bf8d229e530e9c1be8f2900d114fe1768d1705d60bcc1478d1303b619449d690f31266180c29f53ad83b6194485190f3275a24ca9dec4271e4b0a1c1468d151e4a344a847c1b91cb518ce7448d1c803b396c8478e07003a48cc31992189fcb104c7f241d380b63c4c0308d0f005a074c01a802b0826346279ece771a3205742cc93bd1a3602b479e93bf1a3e219468781ed20f54efe45a87a71cd54ef67ed84b7216214829ddc5d11a1d4ee61768d10a76f17b49dac7431a4d4ec61cf907b9a4a400e1168d15044a3f7a460cd1511823f7e1438d1091834ec468a803300ca1d643eb88c10bba4e8c6938433085a348c68e88bf095212846848d2102a6448c6a5c2ed038d230678d8d1d085a12923fbc03319dd13860978d08894b0a2c69341ed868a4ec447f81710082345435481ed085a34744e687f7118107b605680570145071e1448d16808305446908e771a320d149d882271a1e01040f682211a2105c60a88d211cee34641a281c682a3054468c834502e1071e69386a12749054647f80ad00ae05c41a48d1d02a210b4051415182e20d2468e84d90c324ec41bb8d270516178c68a8721038e0dfc24f84a5094234246918151025a04a42028d4b0442034424b861109c1071e35085e30fbe208c0e34171a762400c69385e31fbe1a843ef882302e1400e05693b120060dec24f84a5094234246918151086641ea801c8ff015a015c05187dd104210cc69184a120054ece3548444a7630e841ce839519924ebe6908e771a314eb629b8d2f04994eae2138d2704424e8a9d2c5e31a320e649d28fdea75304dc7a953a79a32483e1ff920ea74b4e843ef53a3851634529d0c8230c4517e61768e3126c643522fbc5f90bed4e0604081b08d8b028c96d81a7084a1b125c4c2a30d9202c411c4b4d969a33e41d08dfe969b0e541cd8d02933f1cb45c4495d92ba13fe27f8b4d0a0213ec4cf4a9f85a63b340288108944325e455483071771270e33c829f2701131e9cf832f153d130626084c71db926f66a6823892a72f1c4f880e11571253638d84d0927f24fc4a689c301be26f24a6c0db01ba288249fc953127e03844a6539f86660cb451e4b898e5e1cc45c44d738aba10526b4cff71ad10fc69cf8d7307e2347a9cfc3f507d234723aec75d13994e762c4839d08894e6e2bb81a69e2b048c28c4a0180a6043a4e6c3e90885018e1db84451e2a018a4a3c9471402037c4e653998de60c6c32d539781a605f29c9c3a1072a33ea9c6c3ab1c15101620285312675468e19688a3209a22ca66ac60d19a9356633191a291ff23fc30c938d1ab218362d9868f0e224e4c306538d91fe18646ac8cd58b661a3c3888cd50c194b3e451866511f54ade23491c09ab34adc9c649258206) (ReplayFast.packedGroup 6 0x88c69241738e860be208bc4231a3d035633f911e81770f941ef854f0a8501be39e86f2801b01bc0e88d27004a003405d8695043102ee15d82db03a2349c0b98d1b00de003405d82911a2a0a141448d131a2e193c17682ef0de6342406a8d0b022e3324112821d2155045e09c81171c5a1dec019875f05e7343c034821f27590a4610d82210446343c6648d250012129c68f41d182e6346c00680250d020a5c1458d171a2a074468e834905220bb468482210446332469281390bc63ca2148cd1b0432086c2ee8c8d0446343c66487f71a4907461458d1502e601bc006802503a20864111936283a301bc1488d130ca60a2c68a82971a2e003416d82bb05da0bbc3798d0901aa342c10d82211a1e332401981391c5905ce037800d02e634740e88d27052e0bcc68b41d1804e00947f586090c9a0aec0e842f3803e00640b98d1d0852028c037800d004e004c0128291051625846898d150ca63ffc17982190bfe182c14e824b22063b1444793c102be22ea179c1731a3a10a403782911a26194c01382bb0bf1074675a85e682e700341e1802702e6349c30487a082e701bc08ec6811e6501be00680bb0032007c0378d27052e0a441458d171a26345486a908b063e0c341378d0b1a1e088c14e82211a4a028c66484a70066347c1dc830f00ca346c3ac842f08521e0469181731a390336066811c80df003405d802503a2109c2188433085a347c68d8d231a3a0cac10c82db079601bc68484a91ece033674888be80df0094006832b0432033406882f305da345c952806e87970e849d88cc887030aec06682ed06490cae34c81d1801a006400f802501460cac1298d13050a34541c081d107d50e06151869a8657007c00c80a3001a009c009802524020cac1a182190d360a8c19f81c71a290d0e30192b48657009c00f801900264804186800d01760094068847901aa34241f28d0b1a3a0cac2ee86091a360c941c093c28657086419f89330655003605d80270026006400f80251a220a541498287051a349c68b8d151a261d3c68f800d1ffe4ea46868cc90ace0c34900831f1a160f2c1268ea11e42343c3a1869b0066348c39f85870686034423c8d0907ca04d468e8f130f0605ca1a1c5dd0de60d0c2fb8d1b1a4a0e8467787eb1a3a0f9c81d43cb9a220a4c68b82951a4e4f0c688828d1a260a5469386511a3a18ec1498d170ace0c7c685830d050e345400f800d00323ffc686874f1a3e02ec01385870a4e05cc3c387ed0f9e0f2c2b28349093e47dc68d45679a220a1c68a801f001a4ea466482931a2e00647ff8d0d0e9e347c1468d13052a349c013802504a6193c1a082bb1d6a1d0c18486951a4603442f38d0925de346a006cd11052a349c2168d1d0862346c1a484331a4600643a78d1f051a344c1438d150526345c05d80250d2e0934129826f061a0c7c6878d0b039e149c0b987850f0e00343e780330ace33242c38c8a8e9f0a549de8d2686131cfc32786f285931d14373865483bf0a541098d10830b343402f80b9026a0b6c77a87cd21e6061408b877b0ebe01a478988231a1e087c6924185826a02ec00080bd030a3c32004c03300be088c69288ff07720b240328f1f0eb21d7c059829d0f961f5c3ba881d0f2e34340a281df1a120a3c0048e75000a344c72490f31c61077e686805f03be345c3ce8d230e7a0c248798e4900dd0c261788025019e034449b821883bf0bb43a18d230e7e161c2b4849f2782077c3018218851f044c3a7811702be345c16d83411d8a223c45d40c1851e344c03a87590fae002400080c105260a246888d150442332473a821b1c62088c6878d2505920b6c78f815101663432164c431061e346a0a8c75f0f7a1d643e5813510f60c2416481509ceb17743048f191a352fde01983ea888310dc1f884408b13001c6868d210b1210dc0b88d150ac216ac5fb8fbb0c123f7a5fbc437086234741438d110c120e341a58d19082e3fdc1d48bf682e310c49d488ff02e1399647f8d249cc30a546884c8d845a088430848b584463442037c28f1a25007683d8c8d06a60d2c68c8023085e007468f841707e20eac4c593a91a3e186402b8d150d522fe4363806d1d0100766468353069622d4690806f1a12132400e406f991a0d2c1a988b50162005c03780070226058a45ac42f096e165c45a857f1cc219dc2a7841c991b10bc9458c8d1a2218242ff8d271a4a23fc4b0c28b12c132369458c8d1a4a17ec12b4c8d885e39d2645c0071a1927360f0825290470ecc1d38d191a36182473247e98e721b22353c0331a1d188e1708d168bf33ad41c545e788620e4a221c2911a4e0a1468a81d100090dee1d3805b11fe0d2422185dd1c6208646a68d13004a343c14280331a2a01943ac87d706f6127c0978d09095200142efce811a45110e2ef84431a29177e1d3834906fa1f843b1837711fe18641428cef00d2344c01681db1c62181c30181391a1217e49489156894f23fc05b8f1f108a109c2108d1b1a4e34742f182211992110e10d87f71a1d0fae10d8d0e861f00cc1dc80650ec2208c1878d270d42178c311430f80660ee403287630ff61d643c087d7085a10cc68e8d231e3622fc25084a9094e17742f385df093e348468486a708863c441f58d0d02a60c3a353c5dd00660ee4032875f0f2e1d643c086a7061e054c3ce8d0c861f)) (q (ReplayFast.packedGroup 6 0x1d6478982f280131f5c00181231a2a127c0038cc905160a1469393b91a25000e006812f000634540048d4b1a2100260f680038012346c006812f025204c416d8001000e332405b8d1f0742010468b82ed1a2201a43ac8ef31e3a4edc00140418c4e00040038cc9001a04bc09480050bba0f1c68e853f0081002600681290262000404e80071992017c0048f89019a02e41888632819b00340978001013a026c05b8d151cb6381c79282890b7a1c640b88d1080bf00340948001000e017c032cfef02d1017e00681290002001c032805f1a2901960328d27000e332469083b7086e0034097812902620b6c00082990172070c034875f0ec61ef43fd80cd0b06348c74b8fa30616045e27284f1177503369d983471a4a34642fd932f088101969d18007001a04a4000805f816605a2004c1530251000602f8fdf0002347c02d805f0012019c252400980be23fc0aa400180b6017c14c80071992002469288ff0772028c08b813b1a360a2c6938151086610b410c8d231a3a0b6c3c484a9019a22fc00087e10ec6019208bcd2500be045c68d86090949045e2ee800719920ee402f86a90516349c219842d1a46347478d87db0fc21fe43b193b31e2201a42c08d0d02620732004c05f001217f42524009822e346c02f821f1a1e0a146898e3100b6017c14c800719923c8c00488c11a19045e02f84a50bfe10c408d405f9a2a045c02e805f1a4a088c688828d052a344c69384311e45045e02f8d25022e22d20e3c3ff08b1045e02f811700ce095a08bc1c71a36017c69280071992347c1d081df1a2601d478f8d1103a2045a0efc05f1a4a0a3445a4117822e001c6648f23054a01641378d091a1e0b8c0f541c79a36045c02f8d250452088c6878d11038e095a032c3a100c9071e0038cc90066003403384331a3e348c50183a109c20b6c0f5411780be34940038cc9022e34441148d0f03be346c2f68d2700ce1afc68f8255038d077e08b8d1103be177408d41c78742071a0efc43104ad074635c8256839f0edc2c182fd00c9071e0e780330486019208dc05d0146008c1c6411783a2017e0038cc911fe071c2ee81df1a22016c02f821b1a1e045c68d85e31a4e0cac1074117800e332408d811683bf071c47f85e50bd2349c8608d1a838f071c0038cc900ba346c1d3890f038e017402d80590c3242b481f81de83d74ddc01987a283bf071c02e805b000e332468d83a71a2201644648d08838f071c6938e6103d6071c69388ff1e3e077c68d829b07d5077e0068385061e00b40ef8e8c861f001c66488ff108a347c1dc86a107ca01920f5c8ff000e33240f58d1100be086c687829b1a36211408d8d1e8537001c664803319de3474210820f861e347a0f5c257038f23fc0038cc9014610c42168d1b1a3a33bc0198d0f04363444149828d1a2e344c34b8ffb063e0c6c7504171a782345a00ec92b0305001e00e8d15044e343c1108d11039e02bc8018d2511fe001c6868057001a4ea43a782951a3e349c0b881c7086607ac68d8d1d1a460e7c1a4858706fa1f743ef88210f4a083c16d84e10ad105561458f051a4d007600e8d1f00ae05543a78d1082ab015c05890031a4a23fc9d580a2803b400c69288ff000e343402b82871a2205546848137003a346c14583450746349c2c3806d0bbd00768018d250d52001c686801d03761e543cc87790ea60a14144829b0516344c68b82551a4e076c71e8fd5267e342a00ec0071a1a161c00e8d228747001c68681551a1204dc8018d25073e25da1a2c39f03761e6c9d94155850e3444006815505e3352c0934155800e34348018d250d5204c40aa8d21076a1c841788d1b0c524e72178c01d1a46162425241c7885a4ea209dc13b1a2905460ed9330827710c4252411b8236348c10d8d0f006604ec21884291a4e34741118d2507721a84032875d0eb21d8c68c87750ff60d2c22285831a420e3c24f84bd096612ec6848edd04320b6c9dd411b885e046c09dc05f0446399208dcfdb1a420edc2178d1502a20e4c24f84c90982342409d80690eb21dd410c82db023505461a58d19006a0d4c68e8fdb1a420edc217834500c9017e0028f1e801334540e3814503660b6c02f800d05da0bbc1738d0902be0a14689887f03a61d643af87750f2e3d4c77f8ff31a1500160598d0d028a086c68780330166343405b8d1f00be00340a88e310446002468980611a4a349c002876307720e8c68487fb1e220bc4691415183a202dc68f821b1a1e054468482ed1a2e0a5c0048d2682a302dc68f83b90436343c03487590eea02cc68682db006600147a98d131a1605440ed8d17053a3f521e4c1dd05d608621a3c34b2766111469286a5211a349a1a2c7630ff61d643e88e631a323fdc01a875d068e3cb41e4869d2606349a0c2c5b50bb1019e0338d15086e34941a28fef016233247ef8d150bfa4ccc71881850f110d162138d151fbe016c791933280cf349435b8427016e129c2ee822d0bf6332468d845908ba149c0338d210b4634340a2881108163462033c3a502920d1468c83ff1a3a0d241be87e10ec6019c11486a6868b00d41a281490f55149e22c855508b9129e6928427016e1dfc35b84a708b21174338859c894f129c02b80591992059409d8884894f1dfc816832a87cb4e843b043cb8ce60a0a195c0b71e090a4609c806883a3) (q (ReplayFast.packedGroup 6 0xe741cb8cf6826b04d431983b1075233f2319cdf7076e33d209ac1351bf10a4637386ef052114a607e80c0868b119443891af10360d14294462998f2095a2c5c58b0a52189e21b83c31ae5188e08f815e8c1715e42a690a122aa39c2304c5511f71180e33e82688bff19e413445fd905e10fc414845b168e162a2fcc1151b1d16361af9062834f15ec0d3418b95be062c2c644ad88c212b40a1420f8cce083a2fbc6f71d3117d699a8f99092d17b607b81688bcb144c74545e3a2260c922efc71523ea0adc19f91148bbb037480b458989ea21b22c3c1bf20d5160e19b866910e915a628684ce8acf15548cc456589d236f209ac1351c1514fe6e484590b49149e55b84e196360c0c5f844cb89961ce416444cb8a8a150401e86e90dda44943a68fd70cb909b619b807b1c8e09b2262c69510ba19743398e4889831c5459144bd8c6e4d7a25dc5b3238112ce26980c52461129e12481e4894b0aac19682ce888b0f1440c863c888715e48ce41858cde0612220c731055a2152214c5790a9e41b2211c579081711c479743ef946229f47e28a7a87d708fc6d943e9820212448f243e58d6a1cea138c4e30ac621e200ec5b5006619ec0c2906503aa0134138801c87971c442bb86990e890f1e4df832f13ad0e9e19b8a548747017493b43858dee3e9a1bfc1b907150df600a802502110dee4a3837b01ba03844af437b9342036c56e4351814e02521a4c7110e910d1e1a08748868b0fa41f78878835706b402581aa862708fc0324311819644a2187c5730b56108c26742fd89d20de48d38ed485e7154c07e84970de211b42378e5505ad0bc6123817b2186454a177c63f06260c5214dc645040e017a14ac0a700960242148c1b9071d0a3e10380bd8e7202f4146cfa905ad0a265fa920b18650a1e32d8281085a1f1a142c671121909be014824a84af13c46de42438ce6091c140420f887a1aaa0fdc7d50e7507b61ad83e283d719e40fd91b883bf1a2c3a341d388d211b405241d1a4c20b5a0e7c5d703271bbc16b417186de41f20aad32d194d05465ea815110fa1bfc3808b3f0dfa481462f41538dae1b4c74c415182a605c40c9868f02a205545ea41958cfe0a0a0aacb9f0d021c0436b86d30dea05542ab85530aaa2ebc21d86670d56116c42487ff03a215d40e781951669074637f86d7188a302c43541cfa2ba2d7c19889e6839b199c423415597b21a6434087010cc2073458986010aea1b5c36986f522ba23bc4768b5f177a028c27a8dc90a1a25fc0e7908313ce0cc40aa41cf977a23b4477843723521aac70a91f0839b1bfc5e441938dfa2f5a0b8c6fd02e205443478bd682e318845cf415581ba3a620a9c6fd0d2a2f5a0a8c19318d905260138017020d051e03b842b014505162b1900a82871ba437882f8827b0de42fa413b8df236fa09acb4d075a33fa099cc8f19223c22093c6790cfe116208dc63706a10336234935c818314247ad40bd86d60dcc249925c80d30cdc335917680cf0cdc3358f6e80cb198490140618d061874355405f8cfa1762020c55b23b900d633982470cb500ce1eb8278805b081408282d6803b023c0558ea90499003637786e705ed002633e81fd2279001e099813d0292050a001c6bb054900060018d090082188c00e8d11000634240038cc9005a343409a8001001a002410d8d0f0066110c0308d130eb2076c3ba8035044602f4147400980820b6c00e8d11000634240038cc9005a343409a80011a2a02e414582850012349c6898d1b00ce38c41bd86190bba181c68e881113564e9a020c01d1a22000c6848007199200b46868135000200340208d1501720a2c14282890012349c6898d171a36019c0ed83a700d200d43ac8f551a15010600e8d110006342400080411a26110c1f540418082345c00e8d11000634240038cc9005a343409a8001001a076c01a8d0b17ee38b2020c001016e347c00e8d11000634240038cc9005a343409a829717ee349c03087590182248a01ac31f20023f540c1855127010076016800d05260a3468b8d13006a342c18f801d200100d60018d0905c6000404d874f1a3e001c664802d1a1a04d47bb8e2d0ef600d4019875f1a32343c03485d107723492016c001016634541448d17050a344c1458d27050e34440018d09000e33240048d1b005a1d649e293be805b00047f78007199202cc68a80091a360e8400182911a1100261448d17050a344c1458d27050e34440018d090002027404c8007199200343048e3d05ce0bbc6fe8139093e074c9df8758800b0f2c86a4003800a3444016881d000200240598d0d016e347c001849f05260a5468b8d270e86348c2c38568800b01040008009000e332410a80048083010402f8d10808300340938001001202cc0018007008200b43eb8001001202dc68f8003093e001c66483a1201222fc1bf8d271a3a17742f48d25268e1d6a02fc00d024e00240038cc90436343c0198001000e332400480050bba02dc68f80b30006127c501804182d212f468d402d8eb2000400480b31a1a02dc68f8003000e33240168d21097a346c1d0814500d100b61db814700d1002668a8fdf1a2a00341788d150006000404d8099000e332400681230012346c25e84c5099613246908edd1a4608647f583870bfe349c0158d25005a1a8c0e78064801304c40038cc90012) (ReplayFast.packedGroup 6 0x1cbc5cf449f893e1f62441c66d11050b961fc8519198632c46558cb9194212a41728b2098b31cc45ab4a7f8456057a480c51f0e263f0c94d906891fb15c42d348f98aa24c0247ac54f1e891b8638883490e8a0ce434083150dc218fa478c69520ed23b63978e4c91d30d9c77048e5a22e18847fa8d1891c32ea45858305060625dc07a8aa691bb49c409448d18736371a462c5b123f922c62b8874491431b4c36e9016912b118c2fb4885840e19f481348278cf6390a3ebc6f10fad17be331901a8143028416b41b7806e06da16fc54d1f39065629283dc81431bc424d409b8ada41a202ec6831569016e397887480b302340ca40578cca106200cc103251e4942007c09b00b6015c007801905be08dc0fe82a48033006445888dd00b6016402b86190c72240489d930d05ea0e9419c80a100ba23a437f84e90e4621843e087ff18b2234418b816b264623b40b68895037e17940af88e501b2368a02ec05900b60e9402e85751f15028600c88b122764bdc02c805b074a0bd4480930d11ba003c47e805d11e202847c585610e863b8c8a686fd11e90066100801885c304dc6724019801e026c02d8057045e329c15288c51f823e3c37880d900321d8448040199d1e234439882df0c32237400788fd00321c04182888524a64c6c44a817d11ca0cc427a90171b7a1194330866711da23e499288e085bf016c02b82348037154c2d2400f801e23146938d8f11ea1c7489d88b11fd2234415683411a96016c02c801b0e8e077c34088f904a616c44e188a1047e0cbc33282ef05c20b7c6c0400f9b1e23d46a588dd1a4e016c02c82fb074a29fc97b82a7056e4c3446885ef0e8a003c47c8301097a4cda007c73100b2016c17a83390dea01742d8882725f215d43bc88ed11e2003c4728ae511c2405472988a0904f158437a88e9014213a4413857108ce23b22f7c05b00b2352c17d82b711a21cc417a8a7f11620ce415383a51a4e363c47a86fd11ba187c37a805d0d021a2c3a188f909ae16c447480a106f217bc6b1883308ce1f04476831702d64c8a6c7cd4b00ba016c31889ce9a974c2c37392e09a67118c3a94d2792024c3c6e24d258cc21a0c3554d238b761a548904d2184920ca268fc6f306424cda3c4c7891a0a4bfc7064d0181fa3e3a4e0c32f06622702669d3370cb51e2666987891a01347633d836d0ab23cfa686c3351a19346e2ad849c9a33199c821427b8192122c31e41f7804e006476681f7194d0016002827a9a2f01ec0004d158352099c0c14d1386ea344633d8ccc87330e649c64d0f9c0638441ca8e1c9a1b4bec07087c69a1714e421583588c2b1c6c26986150de22baa684ce3509352bae57592c299df1e6424c4cd58302035a664c467177932463798c8f88f211dc01540cb81964272646c5b10d064342645c5a725ca1692636d09d1402176262fc70f2091311601a842d1b8130ce554833513c12fde33985b5224d2fd6198832d13a12f2603681c301712ebe5f88b4d930e0c1c55b4b478ae20986130874a967f19cc2e182450cad2cd618e939680cb446c6d480649627431c14a4839907239ea56fc2ed0431139e05b845c893f127c4c78c1d09ce265a56ec7392459106e2aa844d0d92106c05484148fb3263c4d48c1309fa318a20ac41b0fb2105251bc46702da1112440c4dd1d4a22041de4a318b621d4a501c42d0f85275e333886e937f09142e192b893571c542b8874893431584727496180da08ba4afc24503c9185e1bf861692974d743768f58928f138c2338563104d24de15d8f348f1b170c0f244f3836a13cc3c649338c6240aa495c71306961e941c649238cc60e12087c469018214243bc879906961252007c00f0032015c02c8e6f02be059c284810e921f1c74561490d8d2a2172477c5b300bd232672e8654918344b455748bf853e28cc45ac797110f103414148299052277243fc7130aea0d1a43dc79f04f521b60138017021d21ae09280d690734a2c30a482981c22dfa411cea3140120862348fc6903b37240e285a6903320649b880dd01b62b8a40cc9a5129603844b248119b2e20a437b8361087213bc1c28591031e41823fdcd330ff327244a1830713e11fde22686c88fdb15b48c147e188e215e484f87130ede13423efcfa50fbb4c845dc47db8f3e08ba3ebc6eb09a51f463c3853e8f9f07f48e447cda07615023e5c4851b2612923e3cd93059d12e683484b90ede3f0a3dec68b1ebd1eae37586f113991e962be8ff0819f033c09747a382fa151a3cec467102e3ac23cdc09f24023bbc1a0479981d603ec01544c58b7613123cbc675234118ae3158cd48c1b18ac3064789873e4e4a3c3c54b2295039649280e48f0b19fc75c44c784aa131a001c0b700051e0e2ac9184857f152c15f4781865e468a022c14d00891dee2dd935a8ef314249a946138e2e184a180c66d06010a562a68e708343068414a425f8cde097a3bac71326e51d8e234934c8ec318e48c4440d815610323afc55325191d7675192468eb71bf491b47598dee28da3a9c6f7206d1d3e2ab8de68e430aec93946bf8cf24aa20cec0c703391ad637c88388d530cd46ed46a7910e240a352c67d1df116fe15c85be8d473d7432a46a1814e34f2329c6f50df22bc2328d12b17b918f60288ec88c6715542d641c78842071a1d2c6e9215104d609a8b4d074a)))) (q (q (ReplayFast.packedGroup 6 0x3a427b7c6f105d6135a23cc47708f20f7c0be85449ecf0bec1578129018a0b5271ecdc91c793ce60828f389ebb15646f08497092a0d9c3cc4de18ab211b46e0879906de12726dac2b71b691f5605187d51bc13d6e73880f302bd3d5633b87f701520f327a9c677232937269a584968fd3425c22987e91b9118f631e849a9e8b183c30885bd1ef117b60df85ec9e7f070c0514f3d8aea322a136c66b04d93ce6078802a8e83152c3a04f3585764b02798c66700b524c619f89309e5b1a640514f2b8e422c8a3e3c46301c21f1c2404f299caa2baa792ce550de53c8e4ef8335154d3c868e88aa68bbb13e42ee41af8aba06ba60acebb02812ffe60a8bfe9e3f03647c742f38a260bca3fbc6770fed208628288209d7319dc75c4633889a18ca782c1031dda333a75bc0fd20a9238647082d895430ab411f8eb6943b3c1450e8aa085ff444c17f413380f604ca11ec68b0cda08f2772c3411dc93c7611f86429d6f0f14233816d1d6e14ba0a2c3c502893c6e6c7857116250c0634586c0847b0c0411e4f198f4a1332789ce090e8d322e645874483d3154c2358fa3264615c40f4414182822ea277cc1f11df112e62bc84b896af0a7405147e18fc22d5a788cef51751071604e81c49e1b15f40514f09852a060a782c32d066628fa68fd0d30146377c7958d1e9d83158c76044bf81ee156c0df8513036216b425f8d1a9dff322c8c74ef9974e2e648208ba09deb2c2c1818aa699570f5c6554ef38d2a093a23ec23508fa08c2777c2350462012423e47d98fb22d5a776c103251d074e37681d29dd708c49d482348c2f1bb437886169dd33b246ef80a30156216a4a2c0dd1289347e2ab8d1e84f702a404a400f801e09ea684c00f1a11185600786149923003c6484c8f801e323a645c00f19152bae0078aea99df003c677410f801e043a31ec00f0c791e6600787988f37003c3cd46a3801e1a8a76ec00f23250fa600783e885e7003c179428f801e0a3a0e8c00f03a10a6e007829a8237003c08d4147801e051a188c00f06213b2600790829d6b003c84840bd801e02f2758c00f26311dc600787709d43003c7764e99801e3f92504c00f14110cae007832a8d8b003c3624e91801e49e2322c00f0c893a2e00791029d0f003c8984e83801e4dd2740c00f25c91ebe00787ae9cf7003c98a4e77801e4b6a6d3c00f1b4d39d600790729ce3003c9204e6f801e49aa732c00f24751d7e007875e8417003c1054e63801e4962730c00f23c1397600792609cb7003c8334e59801e46a272bc00f24b939560078eee9c9b003c9004e47801e3baa71ec00f1e7138d60078f229c5b003c7fc4de7801e3c826efc00f1bbd1d3e007874e9b3b003c6ce4ddb801e3a0a6e3c00f1ca937160078e588147003c051402b801e00aa6e0c00f1c69256619f86bc8897003c15887750aea14342258ff9038616aa06ec0e101ba25626dfc5c11fc136d68fa894105f136a615b833f1e95361e4ef8337149536062b88f2e9a3f003c9154ce58ae24c8c6c385448fc30cc44ef44b98e2612e43f04cc79c4e22c201ec03d0a8906be007808d1fa2242c3b487af035d330e2a585710e8214fc374878699630ce418b4415860e0c0c4b4408f882a023c00b8e86943b0cbc1968a1c995719c44864ca18cfe0234140477b842a1dea180c1e304c64cda11ec23d19420c02164c88318b21b020d2c00f0cda1a2c3608883034a3cc41644c59801e1c54798874492031a042b09076898b1a0443e4359a6c61dec26a84c484c71ba41ac8d0b04c51f661978a4a8cbb16ec34a865c8fa3137c80b424186e6090424d4649812e414c02681848a67038480b42e581520a920f8ca1503e10a5e2a783d700664cf42a242938a961c4c3a041f1998636043ec81f10526363c3de83f8852707c426c85b51b021f6462c87d107f211c43898579214236d47dd807f271600d468f41f18fb207c438886951e6636d42bc8e89221907c66c087d918b224040f885791fb20b9465882970e7a4c04324854f0a663afc8fa8219052632aa14bc9010fb207c41728cb1052e331a324c00f205a16d433785d903e6080c648920107b648a2172c66f0e864da479941f1920216d43ec8c5903e211c485091511f7633942a441f18c92360462c81f122ba1d243a590b91c6243f47fe8fdd05c924063248d810fb2146438985791b511926007902d0b6a19bc6c087d918b215c42a586491b1e31c4478915d22c21f4463689010a1a04bc0f8874b0d2e028c0e192169b6b1c4434a81f10e9936a60f887489b27003c647910700551f462a585710e821ba479787d08c9b152c2b886ed0dce150432688b09b1f152c336873a9203152c2b88901103919263ec854b0ae2316439d81f11b6a19243a5464ba19231c432590c49b03330c3ec854d2601352e19f92ba9a4f1c242a685110e810d5e007835699cb0c8403f4cc38e5a2e923a0c00f0ae2408c64588b08a6314247d144cb801e395a0f8cc59067e07c439f8c590fb21cb45d28b0b09963ba45d444cb91be0c0c1828aa712ee0ac41698cc305a907c60078c59067e1f6439688df174a2c2c2988ba906060c14553897705620b4c16a8f0703e207fc07493150e820f6c26545318e5a2e948c78f330e5a2e943ec85312601330e02880e90e83003c0f88e550b823242265c741099532862e093108fb3) (ReplayFast.packedGroup 6 0x173419f82df00820602543c5cd2001025e0b9871d11fe186404b85b50cde1dec16490ab04be4d7c8e38201079216d438a8a8705761bcc064811f1e6a0874909824b02ca057c45786971e7e1462543c66f0b6a424204bd2f1012d291630f861b14c5264e398872d14891f3637685710f9a22c2176c9931329025e04b82ed143b3fec9638d828363010c0d8487b90f608e21e4c3c9150d0bb61768845012e420a422c71511fe18649cd87fb9fe2028a3b6c5e70eda1d123d9c6f5273e0b3c2e587b28e3f0da49c342ed812e1c740b9851905da420a29fc6fd18910dfe14e806d04710bb638a88ff0c3219d4176837704060dfc322811f1e6a086c10e8fb707173a040b3437f86ee080c33a82ed0d2618648e3871511fe241c29f8ff31d320dfc1c5453f8576402a1c5c69311fe186473b8edd15cd0dfe10d821d05d63edc43b816686ef19d4176869311fe18648344097a5e216cc38a809702e60ddc46e8215240a23fc34c86191d0e1c742df851f0ba64e1c39c853f0e860bd21bbd2050d3223fc04b80a30c321c5410a89cf06ee002474385b302e645e40e1806d1dd61c849c8907b212a21141a58353082e4b642e98a6d0306267c39c93550b5216b484e856109b2057c089917d0dea1c7c417880b09622e743108bd0812f186438a821502e616fc38e87150c3216cc2e992050012344c74f91f30e724e1c0b98a1d111214741018699042a273c1bf838b057644d46d0871d0306487c0e480970ff536862d98619270e05cc90286990e2a08544e7837f0de2174c8aa8739143a15042a387431f39287668992050d32186438a8215139e16cc0b9871d11fe1c8483d83550a3228746d08f87014601b49c880b302cd368638a87491d2e0bd250ec17311fe3a1c00486190e2a08544e7837722f2344c2d9872120f60d2c9c385d30cbe1ce41a983550a821584902874305ea044c38e85190d321e8c73880a300da05a406c871d07f21bd450e86211b41287650e8ef89b432f446d08bc49a27186438a821502e616fc5964c7f915e01fc62cc69707b9271606481088c7b013402881b08b7f16cc4e7834b23f10bb647f86190d8231643614173938a1c5417685bf11fe186433a8775257a3b7494c80a31caa3edc83880b102e6173411c45bf88d223fc30c85b30b7e496c31e42ed98fe344c17692f1150d31fe689909705da1c7437a88ff0c3219d43ba8edd1f4a400c0518fb7086e05cc7338f6106be24ac55a8ac320be1cb42b0857918fe07f44fe8fff10ea21e44008ada9fff434c5594c7f8cea2e22521ca4318fd172e398872d16c90bb6860861905da3ffc1e482ed218a0dcc47f836b1caa41c42e585cd0c3241f63ba90699712028a777c5790a9a41a21e4c30720fa186c4c142eda12e4304161871511fe43141e486bd10fa15d4495833f220215a493e90030d36109c216860503060bb40f9907b1d3211cc1748f8285db15a488086190f6e0bb47c186ed1ec24d7c39c85a914560712176c2ed1ddd400e47f86190eea3a0c7f8cedd08a63eda2b4c1230ad13e5623a900887930f244e2d0c121051ede33d8ff08793431486087150e3a23fc30c86750eea3e948e38edd01463a8c7db80b10f6e148c7ca8b891d320f2411b47b78eea23fc05186750c323e947b0871d21824314495905f1dba1b0c3a18fb710ee15e4058835f212e1bd4091900302be2e247a584d901b2079c0fe82a7056e27144cf82cf0f6e1ee4402848514461cda4e2c2c3138a434e30f8f20a18b430484181738e2a23fc30c86750eea241c6068edd0dde16dc32286c324fe04940b99100a1831c5447f86190b66496c68984690b7e18f68218b2d0c7a0854309504386d6410a856c36d270d344e2d9925b11fe186410a861320f62cb4689804904692b162ba85a88eef15e43bb4a87950e186c56241cf8402073a6d3d06f0b72369a854c46f20f517962f280409fff14246bf8fff0e724a62564cbb70cd6296a543cafb0c3e2b22521c6610cd22a1a4e2c333065a0cd452182671389425e38d88ff0c3216d433790ab04be409c9af91c7212341ec5048e99069e0adc669508b86961852841d07d0c3618845d1507d974e187c5f4507b840607cc0155073840600aa833cdc12055175e33e92ea839f23fc30c85d7039e418e2db85b91e7131fe63f866515113ca61b48f289d2316cc38c88ff0c322cb41b9836b23f63a4231ec8ff0c32174c39c863ca0930bac0b250438b660dcc7485037a2662aaa815c79925bd409e2da925aa0372ddc2728b78822f045c5e584df177d402e08f82fb043a03240b24e678c32471c47f82af0402399c2ea82d70b6e3ce49734f958cea3d847f784d3120e0d2c7ca50098e364b2a801c12323364d447f7928b0696241a7cac675120e3e542ea5001890e1bca7ffc46923364a2c9a8448d891a1cea7fdc9770c3e260a7f9c8ff0c323fca7fcc8ff0c32191474c89069fef03641c24ff3805619141b489069fe323fc30c85db06d2391a066c50901993fbe2db88388893114422480a29fd702740e54fe5a58a260a7efc73120253ea652b832f16c50b2647f86190cda0b227d3c33501c217da164c68b05913e9630c867711fe1dd476e80a308a21b221e3c3c706620cdc51e4f9d92820bd27ccc89308563e220f1c1e30cb13e26235854d1ef31e8c06385469eef11ac3794e919b82)) (q (ReplayFast.packedGroup 6 0x276e33f808526d91a6600486989327022c954484d83f23d0486a8fc103f208bc7a887ab209521167c483df02223e623d9c6f10f664c8a34cc1730c5e16cc1008ec3199a0d7c33d92f1108a298498d8e8f260a0b64829899325ce008c1a5862f221a0364666865f14ea05cc4ed868101b205cc34c887f1a2213640ad823905321bd442c884d16753446051806d0386429a4edcac1070a36f43808b0e908b1c443178201199a4bc433d865f0b663b0c0b9871d1dce3a3c16c82b3056a172c0298d1102124b9c011834b108a297c4ed4845908a21fc2914d11999a19ec688448b8de6104c24592e69a2341741b58373005634c4492889699fb371c16b4cf59c5636f2668c4e912f9332623490210ec603c475a4c9982e636f259dc6f510ea36f440086d70e02120459d4c55855e1c6410a82fb024a458c6e3478381fa4a3c96f41718de21e0c0b84c49924a082c1b3801898773ce46e382d898470e1c3db4c1b9b7a1c04463417185663ce40b88e5c96f70c144c249db8c5a36f24baccc91775132e72e84ca8bbb05cc39886d30dba1cb44ed8b7b0bba25d25b8c1e9133d264e398872d132632644ed807b16e1305e8f18ab2955745ec5554c1584ce073a608d139156d132e73d80250995301e2b88c0387963b22139c2731fa52ffe01383de97f3397426541ff83fe40125a8c35f07092cd63888740964f1cb444a4ae78ac61e7254dc0e11a692a6621292d695131a6c43e49eb95660cd44f54a4582d203140b34a43a1aa08c251fc47509ad07ae04381ea943b433c86c4205840a03e47c849bd937a08da508c5b1078a2ffa4fac701153126d637e8b26910b2c5c1818ab28edf11c47e185410ede45542674377966a044416a420b84160dda422d2530f6e0b5c07f831109651ede37882b524610dde16982d901fe3972176cb05065e28a20e7d39f098e286a0b9c619039e22140b98c03136a0ddc0e7871d0f6e298417647b7980626d4348817313ea284430d8a45180626d40e787b717f226d40e781731806080430c8ee7147e1bbc4228efd15cd28460b989b517450bb618282ec936b073c30c8885180605cc310861f039e28440208b5114c20c144da4a118c42300c30f8173039e284451f8c5494231884601861f02e62a2450881cf14861edc61d8337040213d41b08a1c8f6f080454d87b69807073c30c931697ff0ab478e4b43938607e414f9088964f1bfc3808b4295370ad47734983860a260a4fcc1211fdd1f362a587cc916b19e414f87cf03fa22d24fac9f50c3627e23e6c6e70f990dde0208b250c362c9a0e7c1cf06ee2a9a422cc030c36301a1bbc1cf0606010458541cf8c3e05cc55981730c3e01041818b1682e700240b9837700821c744228c15039d0c66156823f02da0c624c3c16b032d258e7c48fa282e705cc1bbc00906ed1f1e52d8333156d16364c38b1a86ef0ddc2c689630f8d1ece2b887b2930f0c144c349639fd2258a3e3c8450f8e073e2d988ff0402073c1b9836b1cae397479c8213049e07923e3c37712c6163642280410c420ddc2c688ff05e61c7429347b3966a1d222c6c00906ee18845f1871d06ee1884020858d1fd2149a2c6c619108a16cc85683770c4223fc3d987c70b1a080472d81ce94c30804929458d8c421bd452d8bb713de073c21c858c947f23fc0e78f7b1dce25c61b582b31e71258e310804112e20c0c4b1497195360c1c4b846e1847e158437049d99ab6334467a83ab19f92706055916c91c31424234855911d222fe3cc80c08ff723fc30c87fa908b00244228b9b108a0ddc3108bc4908b211410088bf14c22114020871d11c122fe422820114c2361c1bb869103e2211430c8b2d199a1ce433d8ebf1d46270437a8875100218645968ccd0e720d7c47f82d901b20e142418465117d27061af8e8f05a60b6437880d900a639947bc8bff1382276451f4bff83e21bd443a838510024acc5ff49d993820cdc4ec4ae7984607c437a833700d228741e183c509be306c60b86051821298642282010c320ddc42282c30c42298427a8b2d06be2b9a5c9c18315df15c41a34ae7943a3a3c531ca5b065e2d9a530c65f1c66333250ece8f05b21ecc7fb48dd8402344245fc4d90e223cf43a08c0a908b05cc3e3c37700821c7431085268f671cc43968b928d231a44611866514c51a46330866914c1184681a8aee8bff1b7423f413b8cca04ea1e4c3350f8d0e262a587a286ef23fc743417380823bd2052c6910712184204bc3871cb9010647f86190e2a025c02085b50cde097c94c83731caa1bcc8e38dc08083025c02080a503fa2112052c1fd0cfa18642ff88be808301043d983c88083025c50e81f311fe080c6e092f1008205cc38a871d0c3216cc10a9205014a0ddc82190ad1d4e273c34c802722b21ce468485211d1205246ef88dd0e8616a4784934f26a923762d98715008205cc46e9266943b1ecc422c09702e63a441e4c04125e20f223d9d2f1008223fc7438a1c86ef16cc47f86192532174c8fc821720850106978809702e61c5438e88ff0c320ddc42281e703fa080c0f98dc100824a642db865f0e721bcc95082a7056e03643d98aa70c422ada020c20303e6370438a907b1caa1e648158040908b025c0b98e910e3a420c1bbc71511fe186433a92bd06ee211494c91c71caa3fe46e087990083047c37982f901ae) (q (ReplayFast.packedGroup 6 0x286a2f2ca6122d503d63808305022e05cc3918867106e21843ff830301da1c7407a85e5270a25ae7888aad1d4a07f4004835f0ea2396a4b4c0ed0e3a29848ff45e594c2305207ad16b01ea3b147c78b5c860b38ac181817301da1c04182855b01ee1c74391886125422494459896906da33a485485e492d31cb437a882f23b22d0a182c70102e61c8c43388370ab61c741818ddd124a3c4460a80091cb503b6076830512ee25b44b584f512d125b6182897701da25b44b484fb0c0225ba4b6c30512ee25b4076497781da14045858305860a278c0764305860a03b44bb84fb19a218044c0417182e20b524c2ce5d05a525ee5b6843d16f123361b58e5c85430404077864484b319e415087ab04f903b612c80ed1631163600481fd0cfa0b72076c25902e603b4466858c8fef19d431b901d0837106c3fb8f53054610b405148cd82e609644bd91bf020607e433e87b6909b39747e047b7962e2c6c88d86610d060194433823b0eaa413c13e458da37e040c3968a291ab62c5c33291e881db03b48df8e91237e040c396825902e6163442687b704ce481c1768b15161e2c5c37e82568f6f46fc076871d0f6d213612c91bf0e5a05cc4bd826705da18dc33a820125c61bbc426889f119a306a4bdd1bf020625ea12ccb7b1b1a1c044c282590e5a368464c8e6f8cca198452d4d8d9cde46fc07681730e0226140818d8d1d2308042204d8d8e46219c3aa88610ffe3634627835f1e3e1212737c67d237e3504100802d17f30dcc1b5905d17f1399e3328ac58cc62932531c87d1512109c0e28ac488831c4c2204a4f88760ff212cc1730e02261439188670eaa218407691bf020608044928e6704b120fe3308dbc84b31c4c12c84418aea3a3c1a34259907e1cb4380817304ce09642208a4f0cc2095c52a8bdf06262d82527c72d02e6296c5f18a3d8cca095a220ca4f178a2f041898b5a84b31c0437a873514c62d747d485b10d06451403286ad078609644678a3d14a611942204e678e3a399a3dbc67d1a8224941008523183e082c169834b0dd61eda733c67d1a82080449287131ec6148c60f820b05a60d2c3db4d8d977e2f145e08b9b1a5f10fc6924bd58cf644f25a1c66115a7198c5db49858cea18dc96891be929f253c1838a1a93072d6c11f8a4e92ff36ec04f8a8886332f5418c8b6092fb1a0c10740ed81da2c640768b7a92f718dc5a1497983f225ce33c829f05b9251606e89451395250e3318b2e8c5b19943318a2c828308043a840ed8c5a05040b9872310c218b439686f5237e03b44a18b0f16222c5c23185b110aa0a9c77349438dea260c18285b112f625f423184411fd225ca426cad31cdd1d4631b8a328d3316c459645f38cca4dfa0a0c1410b1b24948df44b18d06346216ec27d050638c499341418d3226d40b9872310ce20dc43086f505ba05045148b191ab61cb4332882e828346fc38e81410dea3f041588b1716322c4458288c50ade1634586829f10990b7638e8141136a05cc391885f1012219c41b88610dea0c144c1898512fa16c439688c506f216342f982dd05c61d4425884670ac225fc14a854d025a3a246978d8d128614842b78deb12f1396e5568ab3118a2ada72bc3791bc9391e7ac88ab20c633a2016d05d0536017c377802c982b30548be4c07a046301a71fc5b31fdd38ce37c92f28bdb144c2f64dc78dd63dba6ddc7131e7924ae495922688bf139422f4d878e3e391a3d9c6eb0f651f3e33e87ce8f4b1c4c3d24cc98e5a2ad2315c62b1d0d18363068e868e3f16dc38f448986361eaa067c2e9019d0fa624483e8994f1cb480c462989e218a2143c2870cad09c639782708d971c6c75842fd8c3e0bf20a9c6cb02a52a7e1578a9e98ab198482d475986c21d62222c663088901863308060925319cc4944c4b8dfa4ca2596c6f9234929ae4428bea92a319ac8f6428fa09a0a3a14dd04d0535231638188c48fb30ccc5144699820646fa12ecf7b00a61d92081c1030d3200247f48a61078d040e34c871d01da00244a8825d09b21f641e3810324ca2d7419784f116c1040e0818f568fb30ac427f85b3256d097634c800912a22cb41338173124a1c7429187d90c5e16cc10088dd14ea3b0c6dd8ebf14c611541288e1d1be210fc21d825d14d524960818eed24a208044924b2d801203b434c83c7165a371a4a8c0ed1896254476389e393c613e427a897693c725ec2808b9a92a3312c00480ed0d320f1c46c82b11992361c4a884f513c5312e100869900123fa407683c71d8e2d740b98ca705da1c0439188610ffe18bc2d98ec306be41442424b5d949e0cbc5ad4b2d91b2315465342fb8c5e2cb2076c69902e6002417d83c701da2d7426c8c4b199b040c7768e3e85f70bec00482670d3233346e3cd5b1b430c144a1c943066e253a6adc9d3066e28a21d3c3a713d12c16582833113a513b65f08bc31f962f3a17dc69902e600247f483c701da13b45ae40ed8e320abc10a8ecd05f603b40944b5d878e18b439188610ffe18bc2d982011d860d7c4928d5b065e2d6c4458b5c9ab7293c4458a50924b249472d4cd18a02334246ec62f11b9344e33d85d49a23293c4f1c33713c533361588719042a3d9a5b2ca59066e27b2276c71d09b213b47828a5e89db2d94198909909da250a5b2c97309da2d7259dcb65066227b230bc6e90c2d) (ReplayFast.packedGroup 6 0x1c04076817317c211341038d01178613c439188610ffe14a41028f9b0b962cec37782b315da017c3338bed04b234f435f47a789e2164233bc36103e117ce0769385089b03d4866429b887a199c107829385161ac20c8c07500e20a02047c677011d03d607a829301da0644226829b02e61cb43d387e10fda39bc2f985550a1a040c4bf45f3878e1c042f947ed8f4e0a6c3f083c701da03d40c88293089a1c040b9844b15821cb46de866511451f867f482928f4f0a4c356ca6101d917ce38e924d1b790a6e076819105260746826820703a203e4074829b06d226120e8c2070cfe0b5c0e886ef17f914a606c80f901d225a424241d1840e413416b81d10dde43a2226c5590a510a4e0c880f50e5a1c0407681730e3a0a4c2268e6f0be645f406686ac8c6713d46de45f3832203d4076855d243a03b407a8ebd05261134737872d0e0205cc38e8c1523fe095c8b5444d8526064407a80ed02e6033441387010e3a47fc293856f00123c443918885079b10fc43387551a490e9e28484691dc10a4e0c880f501da05cc14780cd05261fdc8be872d0e021c7418191ff22d628f450d42938f4e0642047c50d0aaa18cc22687ed2306070c04783cc851f00240fe81a1853e1a9431b908883230a4c07680f5032206841d389e9051e14342ba8dc505631c4c2689113068e0ac4806429381ea0644076850d05250e9e0d08af50be629b40b983a70fc117ce57a81a102e617cc73387e1a2fa1cb4380871d0d5b260c6de45f381da064418188b312ed112e389857508960d1a262d0c70c09068607a8191034211061038440834306841d3872d0e0205cc38e916b26423c4427a85f2891307f402f41a1874e03d407681910a1a1c040b9873515ea1314103896f0ede3a5484d87e109ea1c8c0b9886110ce1ffc3aa89df040e19f443e85750d7a1a0435686ab053210dc2eb827d0b5612240d08f9a8edf152c2b68e8f0edd25be2628af5032225bc07644c595ea0e9c07a81910e02435c6198f2309ea22d418c84c511c92bd60c880f501da27a628685571be5277e5e28ba7176e16245ed4983a2d614c627a8f10874f064430080f48633441455b419183221c749268af51cce2c6c07680f503220e9c4c189e914aa1cb438e86f50e6e47fc3e480fd1d7614c418c49839cce136439686f509f60c0c42c87f3154e03f42988f7f06be260c4ef43a7878e45f41d384f11d76344258dc19101da03d475e8ac095eb2bd40c8871d249a34040764af583221c748ff8aaf89f63c422b7c71d23fe13c48b541b78d4205a20c8c72d0e0205cc0c88e670ade06dc6de8fe9078d25d63228fe0912f30546de456f81da29840dbc1911cce1c040b98c150e5a36f20c8c0ed0322340444b870102e61bd4391856f10c10646396870102e61c744ba870102e61c8c434882d10ce1d5443087ff0fde225c12a80f501da04c46198f23036e2abc86b836103221212557cc331e4606dc21c867d01da1424557800903fa22d44f5929708aa018470983c517b506de86e8ab083231cd421c8af507fa06440db4aaf8cfa4bf244bc0ed270a225a4bacdbd0cc61f7244bc0ed01ea225c38e860923fe4c848958ae51e21225e75e91688be7198c6de45e5840e17cc44541eb8cea18dc0f5917e8317119c59640f58e0203d40c5889712ea2abc1008e8f01da48cc081872d02e61bd439188610ade39bc2f283c71b2d2abe07685131d6e154c07e802d199e4a8424e86f108de0db41478cfc93c71ecc379497592ea0c0c556497582e603d444b89751cde45f439687010e3a15962b28f10939319ec455836d26ba2be46f04975912e0024380871d06063c442938885155a1a0c2d882fc912f225c076818b139225d22f9cd3506be03642f9805e9393080408d87510022008c80e8374912f225c4ba498394962e7c5cc83c507f525de33a8637238e4af494c906692eb062c07a872d0e0205cc1818aad116622d420d917d1cce33cc6de441b8cea18dc20d496f8cf23e3c74a81f9053e3f046f580f905060964048496ba44625d244bc18b0f0603b2147c8d9112d062e07a870101da05cc0c5828f1c561cb437a872310c215bc1008e8f078e33d43328e6f1147228c08d456f8ffe41341038c4f1d1e0b4c16c835f056a0acc06c80f9005612141b4909b0ade2eaa147c18b01ea1cb438080ed02e603f475d802d051e0f1c67a411b8236080437792e2840b081c1028f9101b203a487a896986be0a6a2f9c6ef1f350a3e01686651cce228c0b8402d851e4134103802d1f364a841b98e5c831703d438081730e3a1bd4715830323fe3c444e48aad0e46218443387ff106e17cc50d896b001245ac0c58e5a8be71cb42f9418b8e3a19d431b91c710c222cc07686f503164a642b787991a3a1f720c5c9c910d220b443088150316470c55740f581da298407a45e593062f140328bc081eb0c0c07680f5037e1c040b9871d155a22cc55384e912d2045c2f2867b12da149c88b886110ce1ffc41b8e5b0b6618bc89e93870e3e471c101907b06be039c81a912b02ee323c8238ca91f4125b633d86370ace11342b88f551bb525a61818aad0e022a9c274871d2642045c2f288bd8eae30a2182d07b2279045e2ab81bf01ee144c45e40f58e5a1c0407681730e3a0c1408b830312d21c8c43088670ffe20dc07a85e504ae1994530896b92d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38021dcc455132e304c59488fb0bf10ece041845c875b0ee41d983ab075a341a1d9cd030766387247dcc2717f610f460e48d1932a262c21e8990916722cc4d8843b13311ac6100818489fb3a247fe8f3285c70b8c66d86b109f9231e24a87390bb10b8667382e1026e13f666f8cdc893f13f424f48bd8aa63ee2459c439087e266a27ec98f09f9228e0c28e6500fd227e7118c4318ba48e463e48518d2a22ba1dcce031bfe0ee467c47f780a627123f6c59f1bb91006200915e8fc33ff41ae47d998b60d846204757981e319c8768c5a872b1d5c1ca47b7936a36f23c4c027002e04223b2c76505b11e0e4458a7a8edf19ec1b48c1e8ed316c43418d62872b33c4675839519d91d5e3ab83ad0742370a3abc8d11b9500c6018802f00011b5e4ec87888d7f04e43588cda85c30b8466d46b1875a0e6c6c546ad80a6015416c46339b32353a27ec63309fa138c4d44633936613ac63145e588aa04d22b7c6ef06b904566268115167915962a58ce48a6326a463181b5140d13961b090b6898b08fc53c444d8872310a225c8510d610b5616982d500a239ca220c731066217da1efc7f3071310ec1b08f8484bb3f6c1ae402d989e12440164207989e081c12e428f88760a3a176c61d08760ac61b08880851f0d841bc8880851b3b743cb42598c8a395483842058e2a152c0a98571116200f421683df19ca05c6013817c82a70cfc4d5411b8e2a22c208bc6fd0dfe2f3207ac1531b7903b638a821520f21a3c3188f4481231bfc2728dbc80c303d40308b18811f01840768a612199018608b808f01220184076811b011e018422080908237143438986bd0aea1d041588dc511b20d0208bc06101da27a4048408f81ea023c048811702e6046c10286f50e5a106c903887510021c748b587dd1e2213d41b0925f1b79046e07a811702e61c7408d82ed22d614c43ab411b8cfa3d8c030408f81da0184048844b011d01a61af8068811f1c740768061012227a4286811702e60a3c04784c523ae45ac3ef912b0c6e0f142988e188123113408b872d01ea03b40b985650c6602446ad811b051a36f2048c44d0c66159408b80610e5a03d407681730dea081c0e88c4f05b20b4c747835f1d7e3a8c06c80f90de22c147328389012205c44388dbd100a302c9598b3309d22c7a048c25901221afa2b2c6ad089b045c030872d01ea05cc38e844d162245ac37f84df0aca0bb43ab87f70bc9159608b871d22d603d4588846309be1bfc03080ed089a1cb40b981bf0aca106c2b785e5a40e36f22b7d01d12d915967e880d9202d113608b80f502e61c74588916b0fba1bfc26f88bd1e21106e3ec8a92822f0184076878300c2180408b41718cc2250a08bc0f50e3a03b40308513139205c4316811708361cb40b98b110dfe15920b8c71d01da018407a8117083605cc58881710ead045e75e8116851b2c3c26f8b10840b0184076850d0aaa03d44638dba82e313a47884103915633a47ac80eb01f61912030c44d01ea03b438e806102e22aec2b780ed089a01840e880f5040a1cb40b9811b1b7a0a3437e81031695046e3329207113e046a146c67b0e5a18a46de835f0dae17dc06c8201051915be076844d00c2074407a820502e21cb40b98a2f0be619943b78dbc80c3113407a872d02e61c742f291ff0ade45ac03087570ed2199451447699b7a18a437e835f110a16cc31793868eaf1c74396828f0012149c442866123d1018638e91ff01ea305414780090a4e2c2c442911b087e3fd403045e5889a03d439680ed02e61c7406685e523fe2c4437f84e51b7a19943308527051e28a22f2c36d0ab2106c60a80f70ed2242c95082df135d113607a871d089a2aec2f2844d01ea1cb40b986f50eae1f8431688711b7a201436b87b7166e2cac3f6847e8f6f05cc07a844d0bca1d5c39687e10c5a36f437e87b70fda040c5d947ed8e5a05cc6de876f0dfa0d8407a810316491f860b980f5089a17943ab872d040e313c16c835f01b21f8459b892316551f86627835f209a1cb407a80ed0f6e1984331811b165d1ede0b98dbd0c521dbe0818b388eaf1cb438e91ff264245ac331862906c23c422f2c0f501da1794102c2051ab63a545824205a70a08122f2c44d01ea05cc60a8b150be64c8400485e5110a212c43190748be72c542788b0e889b03b40b9844d205e17ca319c103136917ce396871d23fe4c843318aaf0dea21d443188590eaa1c7483a88850c56149c10789012081179638e828f0012149c4be8884889b03d4076817308363af42ad82051c52377433e800903fa1eda20dcd5b1a020bb6549833513a5081613382ec81eb11342f2820501ea1c04076817311f629642f98b650c6605c45e1841b1fd22e945f685cb09ea2d02319c20501ea17cc5b28a5911f611342f2870101da05cc94f82f31fd22f0c5d285cb0c6505c645581708bcb179410280f50be62d94226870101da05cc47d8a5917c23fa42e581711786095c334811b17d905c607e81708bcb081407a85f316ca1c040b98a5917c24a7c2f28fe9089917ce0768a61089917962e58dbd09f62e92102c0ed040a074422645298a9623f2102c5f301ea03b45da8205089a081c6808bc30a522f3c286876f17b2179433388b517d917966808bc3040e313c7478ba506be2cec61b45298e0205cc26f87570bc908162f980f5176a) (ReplayFast.packedGroup 6 0x5143398fc101423dec37782b301d203e46a0802b07b23a4c0fc89131c621f6a0f2cc87196a0e846594145a5e202847bd80e901fa03e410085b50d622c3c75f834f04321e8c37581e4826715c42a581110a861ba4577412b83fe00aa050d2f10ec23dec20082dd025602840a28979241204ca0a2c2dd25aa081c099c0d926c204ca050cf7b014204ac200846b108a03c4082854d1f1200a47328ad482573dec050840108f214a428f85710222224a050c761028a036409584011d26093c05082dd0b8a080412e851d111248241e3899f09e617dc4d9839f195d171616e840102563a4c2cc81450e2a0abc0788105098208442e28f391b820fcc2098f4c8b3324ec44e88db115a2464694892c828b3b34095c0a1080204ac81e82dd040e2a82095cf7b014210043b082dd1206041407882010c8a4b8c0a289a88143080405082070256064c12ed2ed0ea104ae20080a11ef64bc43c483e301b20f1c16e876125aa2ccc095811514be26ca050d2f10aa608043b0840105ba028407881051206191477386f10dd625c44b68e5d0b320972050c55304021d8416e82d70142240c46644019ef610044dc49bb98fe0d3403f44019dce0ad415986f108021d8477382b305ba26ec4818b1e93773b9c1598f8f04962c1463f49b98f122c3a4dbcd2d2682000208ac6f7022a26924d9d21b0bee21bc6288c5b185a315c41888248e0b248c52e8b1d17d62ee45e38b6912d62f745f787050dee284208ac6f718a2316c08a8c2d078a327a3d5c29f1386220c3d549ad8ae2411c37886eb163526a64dd899d136e26a44d689b31372119c2b18c8c88f315c42a581c508f233942a08bff02f92a8619b8a5d13e22c745dc8bd316d22f745508bee8b3316641a3413383920cdc0994b33990a310c5aa8c691522286463b8aa1172d05165f78bb917a625dc5f2814517b92cae398872d17292c9628f8cc2963f1ac457b92ec826704cc52e4b1b97264c8a587d2e70d612c161b586b083cb1ac40f28ebf049504ce4f88bb912ee04ca468c017002a1a5c12583dd0cb522ce32b86590b820f72265c66b0cd2310a16ec4cb1d2607e40308673227a0b721ecc3d90d2e1952426c9290096090a3b2c6731226196c32b801718b10b762658e9300c219cc6a086b105ba0da41b8884c85bb132c0fc8e9300c219cc3588d410eca014c16982b3056a08647328f330d2e0b7453087db96ae175e0fc87db0bad0b762658e9300c21ac40fc876505a60acc02982b51cca3ccc34b86731a822d5c16e47659f1e132a356c8b311a1132e9788061205a1ac435683690416018481686b10d5a0da41b884cb00c21ac435683710402391c3b246ad84023a3c3564af786d63ce257ac8cd244911ee209847a95db1bc43758cd30f664cec1a3431180a616d48168ebf1d460c443d14abb8b6a19bc816820b05a60d341a786eb19a51ab610080610d6240b45fc86ac903b2074557c73d26221952356c20100c21ac475f8ea30d5a0b5c0298a938496228a356c06104021ac475f8ea30b6a1bc437586ad0f4500f6216803c94f715d4286925683ff323c0ff4a3d8436087c3614a37a6220982517ce69045d28a608b8dbc94371c541ab86f326ce08446e049df8a1a36ea049c43f0125276634a871113a70d043a349c9a036137c2788b80938b15e44d8c713068d1ef6397873116bd12e62a684b8847b1a2c38987bd047a1d1214bc5710c9a360414b91aa8c1f1c4430749af8cd6016a4ccc4d9099e297a19bc33714b925de4c4897713e1265e612899597f60f1460c41e58b6a0794451460f8b763f9c724860e84673eec7b286548427084c11945978b3a165c2018540898b131452e49919ffa381c360498f8c6e45fa0c9c20103264b8a432c865044e114c36448cd86e623324c2c2010c5e42aa4b9d14f0839247e097815e8b8b06e47468dfc8adf155c980447d843211f2262c32f16d10ea60bc855108ee0f6c2a342798c6209e21cfcc5b098a2dfa1cec6f10add0e6648f85c484f307e49c2897284df17041378278872b04d41158394872f01b40e18166872b0e5c8e583951c020e746fd43979a1e0e646ff839f1bf10e561d483971c190b8e171839483ff0f6c1ae41d183fe07e40e8867d12263f04159825292274e0c13e48a7843208d2452c913114e22924c1c8ad047e236a4becb8524de29f247dce2311f51e8e0c2866f1cca334a200cd310f4630ea05dc5430a921ce4200918d01750cde19b89f092ef06d45f249438aa616a212ec9430b523c0c12e49439c0e250a4b7c6eb184525b637786f112e2231a4b4c38f25164c223d1c0270a9a0f6c3d145f7a36e17da4a1caf706b91c1e38986970e0d248e39787311715246e48d8921125e136c4934901940a31445bf8c2d146e313213cc3d504f123f621e8fb489e7286462e8c77172e26ec2798c7c8d7f06e426942e18d7e0b82351c3d500fd17e67a384d089af17e426b4633a5ce0bea2fcc14f09990e8e35683a282ab3b340aa82af20e203c432244a38cca36f21ddc5ad0b4e02dc251842508b10ed674e802707c50ec62db87a0875f210c7b483ad87620eb41dd83af076a33da1dbc5b50cde1a8a1cdd2811b3239b4319418990fa109c544400b9996002c1cd8d2d00020edc0c48d5287e30fc46b48d66876f35741cd8d5e87630eb41db83b1075234121dbccfb076e)) (q (ReplayFast.packedGroup 6 0x403c88d42e5830a3bdc1728407045e38c403f44d789ae00640308445030a4c84661917d06be1c74293916b2492194226bc061030a11141af8019076a4c8438e852709ae14348df44d78cce45f438e86f5136a1c8c43087ff22d6132e2ff882e898b0974334888b14d1130612e866b0f050e7633781850b6a3afc751839d11a22a4a246c72310c2219c3f7875500c21c748ff8527264211f641e820f023b0f0c08e4445803201840c285b51eb245f4337871d1f9211542228479910a47fc2939321087a32fc3ad444580c219bc24644019e663ec414143c784a6244a17fc2ff06490ee683785b71b4d0ed630c90ab02e50e8e616807b14f10e7612588ae84a309445208667148d0e660408f0c86fb091414343778e6232fc4bd8b7c828319bc2da814086b70e6c35b813486a30d8475943318dfe14fa0c4c645192102862ba818901410c465d98bc117462f5c5728bde814302842d542f3a05a0aca171c351214a16b2170c5091efd0b768dd8c5a85b338e488984d085af109c212874a85ab16ec9be42d3951e29f45938a7885a31e7c4e086d6856b2ee45f783c517b90ace34b80a284f308fc139d0152052329a026c04d04e5097612e8c2b0cd629da12ec6690cce299a128c66b0cd22dca11ecc85188631dc63e8c5d15ca309a105c16d0a59080638984710af23d7c34d87a5085a4daa0fbc23b03270f0c03f4133947219ac597412d8b6205b4222411582da119c22241058dde19bc576818481ff29f403d8c3081f302dc22b40e98c32097c0b94097899629c43338a90805b19ac334899a80531ef46de401984023a3c01690b125e200b400c8717005203fc2388da50af23dec07c80e909ae025c75a40ff80522984016800905ba03fc7bd8923005a00a40fb82dd1dca2a3407e811511ba0412014c2dd003200b407f812d0266240c105802922c904ce0968f7b0f1200b410088dd0c6504b616e8903047903fe43f80188053148c4b74019805a42c4978802d001204b453082dd005a04b407f80190aa20e6410585bd1dca27645468b2b098a005c38880291922064c4448bc71ef60364168802d16a20bea096c02d001204b401680191ef603a407c8ee70de20acc168913d05f61ce47328f78825b00b477282dd01fe064c5e386f714ba0724444851d022a2fc4096866916562fbc43a88011ef603641be8133112a094411f85311b59064e00c8d3104790066978819314c200b40048019025a00b446e82788033064c07e8f8f04ba31247838019056a0abe0c18afe84bb09740fbc9d90059064e01682d303260abc10a903f0982007c0fb82d4832700b416e8193001213120c9c2dd01fe00b47728bf105a604b45f78661178e1bdc491902503250b4e07f82d30a423332169c12d04bb00b416e800911ba166411e412d930a00b207fd2f101fe237401640ff805a002407f411593e20cc45b440ff805a0f2c16e84c513b2482416983e104ba080453082fb124a0b64096835f01b2045407f42d38e222bba12ec2dd005a27642cc825d05e609e616e859924121314016871104023b9c17d835f07460b6488680d90d0203fc37b86cd1202316a12ec2dd005a27642cc8711040216cc17d823d0fee3dea11ec02d04023b9c46682fa840f0b84171896683f31444765402d8ec200b20e8c47122a1064e44488710bee203c59e89a5189a314c4ad8c5082ab19843418ca681e31554286897f205a36ea016c02d05ba0804773876f120603c20a2c4ef0709050623d85d882672dfc5c28fcb171d03fe491887510022f1c8db848281e319ec3778e5d017b0dc42ec40a1838a1a6c130402d9fd2028401680f11d263f0405e86eb06823c4a078c76125e2080409982d30dde4b8c07f80a101e103fe16986ef25c60b74016925317e236ac28e82d901fe04b444480a105a60acc06c8b2b098a482422a847d0772097444f8619197a37fc22d87d90d062faa099d2f104020b740509209005a36ac16989ad10fe1c1205ece931f8209e43d540a1814200b410092f10cde1ac42da8a61205a0b6497383d915762d5c2c640a1924a00b67f4802c80a7313462b8379181100b6050871300a600b42bc84b91f821bbc3788f8f040e313c33e81330466135a016c0bd00a60284016813383a2081a016cf8f1f8207e416e8edf120600b44b640bd80a63f0437781f91d2602843b28e31028a19cc6a08fc10dde1bc47c787130d62081c2eb8233053a3c3426b405381421c4c05e8775047a014c2bc84710e920ddc9c5900706b64a141a34053814202f416e823d208a166438982010326050433a863725c6014c8e386ef15ee05ba05ec76105ba0f1c099831114da2cac05e810593e22ee45f28bc710222ea2078c713068e15f434d89d2817b0b7418880a1097216640aa80a109720c4416e859908d2080405e80f1020a191457a9151118e397407e8713076a0e7425b8346817b02f416b88cd09350c4605084010e260804358831105b1100605081458b6a1ac48168af4826702843008575026621fc54487a5028904ce05081330c020abc6df87070aea0e340a2c56922022a7a099c87f01431d840a280a103a24bc409982dd028a48241e380a11ef603f406c83f904022a8412e82d3183e1bc439c8f7907862ee45f28bc70eb22ea212ed20916560d7c0ffc385178d04ce97882dd028a3dec0998aa0828b) (q (ReplayFast.packedGroup 6 0x802144d17d040a0c1c8c8811724660a22198c57920d90c1e54485750f4a15a209fc02d003245f41da871d044a07441fc8519022e04fc6de8637198904fe00c83b50e4621843ff875106be04fa0e8c77503a1089604787152736074633a898f0c6e17140088edc827f288c4fe888b25f62792078c1230a1a0592016c71d01e200641128dd70b6a0614337917d011e0ed41198ebf1d4611544ae8523005a04fc19f824b073a228c850804903a228a209fc01922fa03c4112871d1bae00b4291895d08aa19bc0c285b50466042c0e48649011e0ed41988a291946325c652813f193900b638e852312ba115408583fb060e1ab401684e686631c5432485b5030a40b4855866f21420e7415b86f302de0cc40248e1b044602e4159422581e2023c00c871d044a061419f85b50cde08cc4118ebf1d460e74125865b115e228c3a180490e7614d47c3924f02c90cc632a8d0b0e99089638e80f1011e1c540ef818506be16d4855866f003245f411988231d7e3a8c22a870507f2146411283310de21e8c0248169209228ba198c35f011e1c541da816f0de601241984225811e0ed415b90b50de60894198c46103a21c5c6de901306611c5e12e847f100a045c8784705a4aa3d2c15b8dc70af20e72366c2630ca903c604780f1067e19bc6f7839c8d6f3aac2868225269103c604780f1011e061475182b70e2a25644d5814085431bb415092508d630dcc12cc36b04b118ce4b18fa30f520d34422461188d23c043bc8123251638fc1b588c68bff0324636400d8bb2176c111800c8bef05a478a815e8be718bc6ea45d7a0421d8c23485050292402408345c5847245fc02485da8b7b048c2868e3e8137152c04d45ad856e41ba28ec22502c9144638a8f7689cf24fc6bc44d7846611c42bc905e89871c6c2618f80881b144428e40f193560e72047c40d011e03c2206c0f109ce10340c2835f0cde135c00c83b50e3a375c2f9932123fe149c89e847d20ea29aa206c0f1081a139e3378268881b0ed400c84d701e2375c18184e7030a0d7c380872311f2103226bc0f1011e15bc078413389ae04ca2cccac30819163643087ff16b211f45bc888b1701103643087ff15b6103423e851c8afb156c1b9836b1cc600ac2488175145514fe1af82fa898b199c262453196fa222c5c1451d8c222b8223ec8670eaa21843f7847c8a23199c20643fb87f628943358ad689cf006448744d78cd2199c51643778e6227241bb440d959a40d4568416182c200aa203c68b115d0fee3338669143d0e8619c8f7485af2b1c1fd428994da36f2082c88b020907460e881f084c311543978731197e0a245c341d1991232e41d08cbe81e30744078806104c20b5c21189db09b2018433785b5030a44f4119836921d20db481680190e3a0df401591bf249a0484267857301450b5e030818503a20db4919826180c219bc2da818503a244f46eb836901e243a41b6835f205a0064037840681a7091c143406f87ae0a1401982450056323c6b28f2f01a601ba0f4c4750a3907460e884d903d201840c280f108f21c7413089c507f2363c661426180c20614078847903d23afc00c8ea30582208c0e8866f205a1c74130871302de013c141829d1e1a26c2130c18508f2139c751814114be061423c84d90cde16d4206801700922abc130834102d20b5c79d426187f2297c26c85ab03860bcc130440d87f206147518ebf09b219bc2da902d06ea39941ec8f330e7a2d5c141840d0d4216aa0e8c061030a03c40e884799252013c12141d180c2276403085b509ae07a40c28ebf00323a8c16081d100c216d407884bd00c207a400c8a1d09ae1c74288851908aa11e226bc0f100c206144dd824700c2276400c84d68a5b2f045e287bd0eb62eaa273c68b09e60d34799448d96da222c5b741e981e201840c285b521ce24a424684d909ce27140f48e2a89cf13641b580610b6a439c337902d18fe276412282331b8200ac2738e2b0a3b1c4c91e915089cf154c667902b103a0322246c0f100c216d4873892913b20ed400c8061030a0d7c6eb80f109ce14442da90e7125212e424645118cde37ba273c0f100c216d4873892913b2139a279c68b146e3cca273c01901e201842da90e71252135e50e871d1bae221429393210f7a1d6a078c061215618bc07844c18e2e3a2a172c1c30ee103c603090ab0c6e03c2082c4c1185d03c608280f10dd61bc400c8061030a0d7c33785b5205a1c74172836906e239346698e4307ae493420342e5820a03c437586f100c219bc0c285b500321c7411982e5237e4934919857522390b96082801922fa01840c2835f0e3a2214293916b2642446c3ad88610dba3e7a082c06101e21bc437585b50cde06141b9902d06d6393466983c30e3a3d641af8019076a041417284b9136a38ac39188610a4e4c848ff87ef10790b9637886eb266e31fa078c2e500321c7426b84e7237e4934078923289cf135c17284d900c2061481680190e3a46fc411924d24661c4c383816f1e7e01240b444d785ca01842da92251c5611163378fc885cb1114030818506be19bc2da801909ae13cc8df840705ca0f5c14280331ed61a5c71884e712c21172279c4d7088a0064030818506be16d41da84f3091b26d424644f3a2a211c420344d7888a01840c2835f0032135c14b84078e3a2214293916b0ca2) (ReplayFast.packedGroup 6 0x74675f850d02464c740b1804925ce008c84541418a6a40da07ac09b005a00641da8675245e08940e88ac10143073c2e5833d1451026e04d80191bae05040e785b50cde0d7c04783b51582028423780f50739028656081cf022e1c8c43087ff014236f4398858d0a61026e0168557028240b4047871d1d463afc2028715073a026c45889ab0ae21a5c15985871b2601b405b8f5b15be08ba237d03703b610320a0c71d08de00646eb85b50cde0d7c1da8ea304662b040a0903714423f940ed8d8320ea103443088670f8e1fbc3aa8104828300b404782b70e2a24c419f8705028111be2b7802c801b017c2db867d15f20cfc7938e75010e00341414399802239c4969400582461c5417c92551b8e088c1cc8004855f11bc38a8f77055d10162da866f0e2a101c34581df0caa1d1419f84051a163ee499b45058e8a1df483545018aae34c4235811b0ae213fc2a0842d1bbd0a369cd8e611b3a0a3227fc11b0efa4b6212cc36b06e611a4282900904b113ce01080712551035e15b817501ce047c71d80d689db19f402f85b90c8a021c954409b8e2a16d41ce89ab164a11c47c3809a898b19a43338a4c891b2edc52d89af17b502565568095154d0196816818506d60dcc72a85b5218601942be4261982204fc082913e827f12341968aa8820b34648408681260d028612e84c5020900b60478019076a1c7437a802d01421fe451086a7027e0804128826109ae3f9437e907510c20bdc96e84ff0b8a2d9c50e85cb0eb50bde8c88dbd0bbe2872130c08f005a028400c871d0d4e094409f8201076a19d431b88b509da41f419e8521198a28a2100c0191b06140427d8980827f006438e80a10d4e00b404783b50402045c6c18cd104a208148c8939509ae167c09f42518e2a06142da837306d6395450d846f0de5076e38e8a2107f6199c89740a1805a023c00c83b50e3a13cc28880a109ae0c6408b8189143a172c67a41898e2a0adc19f8f2705f206242f140a189e6144400c802d011e0ed437a902d030a16d4273837306d6045c7158e550e4621843e087151eee1bcc4dd84871b8208ec0ed824901420bdc50e8261067220bc1288f7507f51446279802d011e00641da82010a2614442ee863316e2287426b81170dea184442c883b0eaa1ac42748ba7174a2e645d18825173d1ac65e78bd1179a2eb42588b9c8c232dc409f45dd8a2213cc2cf808e8a23111401644f3805a023c00c83b50632045c2ee8e2b0c22287427991c3232222d419e8dbc89e71844016808f205a06141b9836b1caa13cc2da85108c2300b404783190bba1c742b445dda72a00b22e2c33f056e1c542a68f772626250495d4189856e06222cfc715067e3c4a2b9cde9122d15a638a82b71e4e0cfc8ae86d5086615fc0c4c46b22823ddc90681890b6e0dcc253452d8e2a0cfc6da43c780960f1a27fc54d097215e43bb91cf20764492276c8b522f9139e8168185204e1ac2253c7a905be1e64290433da53e2b1452c43198a121842174c4690a1233ba100c5531afe175a050c21112bd025655b8aa924962aca032c211094d00b60478019076a0254050802d2466135c08b8065143a36f414482052321019626b811723e6177c11d82050512436c4f58065063104fe50e8dbc805b22d401640a1812a00b4047801901421364100813f206d080605084f505d22b02050c019012a1c74047802d116a135c19e8a1d076a08042ee80a1206d080600c80950e3a023c01688b509ae0cf450e83b5060e0804273433d92b2177c45a857908e2449419e905e85d30254016808f00320ba46c144d789ae2b4c5f644d78cce19845da440d8dea132c43087230da631e204ac0952466006404a8117005a13b46eb8a1d076a10342678dbd0e622d6a206c019012a045c01684ed1bae28740c2835f076a0b9e37a872310c21ffc265888b09ad025638e8019011e00b433e84ed1bae28740c283b505ce0254206852c812b023c01684d9012a2b02206ca1d06be103437a91af0996218439186d30c520542265c7ff0995103650e86f5081a2014400886920ea2f5c5f48f3117650b9e81382e706f51036813835f0e3a40d40be84ff081a4bec4f344ffa2e60dea276c4790309135e5e886671759133e5e28667175504fe22181230cfa38fc02f8ebf10464d242ef813e85d319f42de805f0baa3afc41186b701e204fe3cf92a8812b19f481681850b6a11e4813809505ce0df411984d70d7a15d45ab84cf05060ba409f44d7838a15cc2d5842711910dee2da84d685cf05f48b9413f80be013c57540f5824615e423882331f0502562da81850cfa08cc2ba8568805b025409f871d14be006409f871d144240dc016917d076a13b407a4095827e00b400c917d076a1c5c5369037012a13fc07ac0a10e5a252445040a19b7a03d437e837a812b04fc00c90370a6a04fc00c808f22fa00b438b8a6d206e1c743fc8a210216081435e895914c62a248c881810142360c39c859f013a0d8404a82a5136e17142e3907f045e0b9c76c91508e2f04fc00c871d0cea1a9c356c63720f914d627a8d8289db27f4331866b12a90a266de87230e5a218455a87ff13da268c276413f805a00648be808f076a1c7409f8a6d05122b0427382010a32045c6de87230e5a32944308ab5059a1ffc27644e7a32236f437e831186222f9a100c57922ba)))) (q (q (ReplayFast.packedGroup 6 0x15fa138c65d0d021964138465d887e116c35586db0e621b4c4258b85106a210232cc5b50e2a22bc14292831c921c8483d8185266e092c2358ebe8c671cc45b44271887e2f4c1388bdc85430a844a590a926b918c614892270ba5185e7378a590cd22fb2308c2b70ba6175402a8aea8c1f19ec2ff45f386d20dc472a448786e6121c1b58f248bbf0aac4be457d8cda1dc4360449d82d632c21e8cd3b23bd0dbe53c80e1138d0bd64b98454857325642964211865a2ae2086c21500320f447f6810d046907be15c81ee83c30ae410881d903c21e320a0c2150e2a0b5469186950ce63a2430b81408253490c09482f482032f4c5f58a9706f2148424f855902020a840e4838f12ee36ba080c2a11cc60dbc080849c814b085431880a520f21a3c76e8f0d0d8e02c42be43d1857603141e843b989ba177a183c3b9060d17b65fa8aa5066a2772197c5ed144e0cbc55245ed86660cb4524457d8c624e42236c57d1a5d0ece832846d07663aa22f1cb85246a319a2efc4630e061d4a2eec5c1107117161eb8cd28b331cc43968b97246a32122c6cd250afb1c3446244cf8e2a133a226c8fb18fa1134613457b83c2244a0f7c1ef137d15d6618837918790f4610a903e83c70f440f1442986f60c1a0bec71b0852153c84f821522f23cd40be43c785720f1a0d8c553037e03dc0d885ec889f11d44354085889e021414e8bc8882f105c471453588920c02298c02b1b8213ca288c67304d113ce15d811f01d63352276c71b0a1a048c720857509a1135e28c85f71da23fac1c8839486cf0d9c84283d50fc10afe2aa92cd057e028a267c33f216912c64f78bd115362f12012c0250572084459144858aba02248754405811a15747e88405035911b633883d108da078a237c57b1c6d11b633883d1084e35ca219c421221d051e0a390bc880b031c93e429b90ce1d5414d42438e5e1eda045c671048e090c04580850d4601c47268e2d05660f4432c43e98d2a183a191c32324f61a242dd821b1b110f6637686cc878f084476d43b9824614341cb837a876f0f1c954439d93c22eac5548bad12d603843e84399a2922ac21bdc71505661d142bb80a285ab1c5434a821505a90dde23587cd13c50d3e29284d486632ab41818b10864719b4499431180f60f146a4430f8162116217ec2ab07910b9e81683b68597009c7ca42af8b820f62150c46d11d10a363339040850f01cc3ea42618aae347a05fc72f017d03be07783e884b31cbc4a342258ce60a1a100c7131ddd07ae2d989f8812b02546c941db8dfe0bf20e8c69b1c1210b421986e9247d050699b865c827f091c19190b8815f24a423c884d0026005c16f80af0dde05fc7a440af806a31141ee409580e601dc2a24005800a0024040408f89ea31aa040c005001a023a032c4f506c21032016c4c514b5003653a862f0be6085411a80af0549001601680050c060014016808f00321c740068a210d4e3f9437e8081012a06146c18b4d00ca334447286830135019601680050e3a006400686a7012a0a840c2808f0102076c7f286fd076a208410080648137479c55a40659042473c60a8064812b1c74047802d000a003400c86a701020ed46c1813f012a080412c8cd0812b360c1af8fe50dfa1c74510872310ce1f943aa81410d62026c04a41419fca1bf41b9871d0d4e0dac72a81db04b20ee460a91911b7904fe00c80050e3a023c35382508137492c89740818cea4af43a88637238e1c5483e836b1cc60a34290400d800a00b400c83b51d7a03dc08b800d030a0b7c68d833d097e464426c8896801b00140168ebd001a12fc715400d803200140168ebd022e0ed4006833d097e305413380658b9636f2006c005005a023c032855b01ee4a841b9902d1caa16d438a82af0de500160068019028202040068005005a023c919809b15810036002818500320ed438e86f5001a40dc5108fe50ea21bf426b872310c21ffc6c18361099612141658ab5156e1a0c47240a18dce3cd4322400d800a0614016808f014219f402f85db0dce16e4006825309e613b413e82231e6902860028185005a023c00c83b5067a028460a82670b9636f437e8117062203d62a883308143020400c8005030a023c1da859f0141026e0df81230b7a14341cb830f0bb2116456e40818ea2001600c800502820014016808f24660744560400581360d7c0168019076a1c74002903714423f946c181eb0dfa1c8c43088670ffe1d54242808109ae10341658ab509622ada040c019000a40dc1af802d013607ac1da8fe50dfa1c8c43087ff206a0204304871d225a1662040c09b1cfa00b2002cebf005a026c33e835f011e00641da800503d6135c2cf85cb09e64aa403c808701020dd41a7834b027e045c1128723182244fc43087ef0ffe03d209fcf0d1f1503d6527813e800b026c33e835f005a023c00c83b50e3a16d4861840501ea115400281170a321c8c43088670fde1ffc3aa82e7044a1cd41304225822e08946de42e78dba11fc1bb4225822e0b9c2674005a15619f42da8233218640b475f8ea306f600140c1822506ea39941a78f330e863e2a112c707073103d60168fcd0137006404d833d06be00b404783b501ea089460a82671582172c6de86fd081a2f02112c225246605040e8c1bf03a1028618380a0844b47bc0e785cb067a0d7c23781bf1452) (ReplayFast.packedGroup 6 0x38441bc82d31451024608084fb008209c45a687c7012216b46d4821f0b96185c1008bc505de095a100c617169a048c0208ebd04020bdc177c6fd17d1087e1e38da9049616d4813866f00fe22bc3838fbb0ef217c404093591f5e3e2c10f874324a9024604891ef0e2a024419f82b705f2044c138810122f2010427d8bd10dfe1c8c42f880910c618ec2da82ef0de62f142568d9b0ac20de48439124812304041388bd10f8e01041b385cb0c2e02421b3c101008213ec1388bd10dfe1c8c43087ff10c62d3463981410b6a19bc27e82ef0a322f140478d3506be036412f8185045649b41ca84330bed0bbe33787c7169a1bd4095836709190b7633a8637238e375c81392871412097a0d3c203034d0b4e5e7866514a1085e10b85210541085e26785b9215904060808632834f08543098e55259241ea0b8c217191d04061388c73020205c45138b030c6e19d48e38e8707162bf45d88ab50b6219940d385791ebe456c8ae868106722a945808ca70da20bba0d3c6750c6e471c1c5824d1d0e2bf45138ae90c62138c1bc91c315c614641d58de30ac24574580417182021c5463986b1034e470c16984710af2029482f915d1f760e34467817127150b4e3588fbd0d62470c33a8637238e0e2c1268715034e03b41c88c7305920b4c15b833f05f2028c08f806d1712427474c84d685a72ec433a851907f22cac6ee854f24120b4c1b78c4d140e0b74618436fa4122fac59586f906f21c0c6f191b1073d0b4e1b782d287171c540ef8407067e092a120c4551c15078687285ff1add04ae2a6846b0e2a19bc2da82d503c23ddc12084fd05760adc72a812b069a334a17ec5b50b890b763358810859325742918568824b29e453e89c705fa2922080c27118e60b2458186370cea471c74381011586138c95e929915d200ac72a812482033a1c33a863715e2040457182dd0eea3b743cb888308922ad45728ad885bb2b8c57e8ae90a3218c42b183aa82033a1c57e87150cea18dc8e38af1257a4a646e0802b1caa1bcc09285b515d22ad42b1870306f21e7456c84cf02010b2663986b105920b742798bdc85bb136433a863712ba0fe43ba81231dba028c3cb86c300da0e2a164cc7317ba31cc13886b1176219d431b91c70df21cbc27986b70abe0b246d4877520fa092c76e80a31ce2079c10184070f2e01b422885f724120364073802b0c8a3f84153876a859319d431b8e870e2a1be416d90cb0a3218c416482dd07de12ac2b0915b22ba1d1419c8b850d16177a255ca95186214d4313866518cd0b762b18a9507562a2c61e85350d7a189a164c72f18ae313438183790ac612ac708880b05920b74417455f8c6e1b1c3ba8edd014637743cb84510abd1b1e39786751d0e0b6c86585190c622f1c3638a0707de3e9c3358665186214d463346c78e5e158c54a83ab1516284c61e8fa70a6a1af63328c8087571c0c1bc86251d660eac70846b78cea18dc8e38e8718e6148c2b486b70eea0b2c83e8edd1fda080c83d879711061b0c38f8fb31d02345235bcbeb14ba19d45e986310a5a0de45b4824b080e378c11f8bee8ad3072440c810b12ee3582279c6750c6e471c7438715257a4a646e0802b1caa1bcc2d781250d6e15a48ec84f28d6f1be45f58bd30a5a09641558b68824b1c543ba81251dba0e3417c86c30e864402358cc7304e22fc2344c097108e310a313c4650e5e46bc43c88ed06be189a2c5c56308ca1c0c767837910162034759881510560d7c2c546598c5e4a9a267c71f0f323472221c5b5088618bc8564443819a0d9a138c2710cb22ac41cc84cf024644440208a550b5a19a45ef86fd1b522d8439890bb1b7a20ec26c8ac106260a8471f84431afe1de418c8be10e72135493644cfa22238ac0208a55179619a437f8dbd222e1b6c398886716c220dc8bc84cf17be08341bc8c4a86cf16d41b6855902062be41018dc11a120d9c3cc465984e218ce6398be48b5b18bc006821504061b2a07bc0f71b824a8468484971caa2a1a236cc4d18b6315c1d9c61d08d909c6138865907661a743348617204e1314319894e87671a7430b86690cbe0b5408b8a57008213ec3918867106e1f94334843f098a29441d985ad099e1a04106813c876719a427d843f0d3a1314528845f1c42294c1af83b30039196638a84fb00821bd421f86590da61b6437e865d1fca305c08b873708b621e46d483c70f921a042b08b6304961d34457833926ae0c5232ed179240a073c9b2465989f6010421f8ee30e46158443387550d561a0489281cf1b7a172c32c87bc8283085434a8d2320ee10bc0a04271887e1a746398bb10e2a09c48bc862f0b66481400682150ef64ac477981f304061c8401583870e3e115432e86f9252632b232ecb2b0d3a2a3421f873710de1f244188a5d16d2213c5f786e110f109c663982710cd22972319cda9078e17c6137802b20f60dc40c245ad8b6a3ccc14283c314de294a138cc7304e22ae2261c72f0e6233245788aa50b6a16b2138cc7304e218745f5427198e62fac37c8c73087e2ec41388633056e0cfc267820d0be21a04341912517de16d426146338df22ec421f86850c66116a138cc73176209c48f7865d0d062fba138cc73087e1c545d885b504e20adc26786f3041a17c434091251e6614e434445f188b61aac36d86d30be11a268928f330856)) (q (ReplayFast.packedGroup 6 0xa841648399022e2d3488b9037087e218443487ff105a1e9c99581b51536255a016c70f0c724424394836d0a350036086800d0246024428683971d060244006810d024614341cb84ed085100a61bc8350801b024405a80f1001a1314564400d801a03c404081f304060244086802d037e155c014857102364b6482380950006109c18784ff0c5e4e42014c0910e2a003407880810406043401681bf0052085431792050b6645e479a85bf1e5a060c03685d326aa09dc9c84029801a0244086802d097e48cc02080d7039e045c014402d821a0034020809101e2001410181f3021e1c5409281290cbe0cf416a8117005a19ac1ce4129a46645f4020812902a6069c6de86ff159e019455f41a78e5e07c40328ad082a710349118e150e5e36f47d3914282532ef43978dbd0dfe2eea092c7cd0f663242087c5530a26419c6e0836b0929043600680410e3a02444a780b5169a19a4086860112b240dc2638827144201946c1410d81220034086894f0e3a02d45a6866900821bd454b80f1144210ec29684c7021e1b4c32e8116821f010437a872311ca218c340805b02362302086ccd11b0503c6413809081bf19ac614836105ad02b615d844e801b02b406f862f034e003206fc0ad012231cc300895910fa02d41838b690d022fc452e8beb178e209c5108a970cd2187421d83611572262406f84f70f96223440187f30eaa0ff413286ae80d716f4165810f0246143463680f100d600ac30a834b0bb208ac2e9410184561762056c091015a02d638a939b01463b742298796815b04a40488c7321c202b438c82150c5e481400685b3139e1a040f3820303e610c4390802b0e3e0d541a58fe322b2174c12f82a70e723cb405a81c300da4e4414c8003077609dc96c85a909b206f42b0810115e227445138ad9154a2ad4580820a82032cac092810117a60f244f84101940a09b461640b5821a040428f8260815b02b46398ab8815b02b4094809118e62ec405a8c69184e317423184dd02a6035c5cb873111221a220a9cc73190631a41bc8c5d09ba1c0c2318a1921ca209c04b8c4306c23acc2b0844122ba2e5a05ac0ad025202446398bb1016a224404b8bc701ae054c6108c65187a2e4423184dd06c23f7a0a9cc7302a5035e0df8557056e0cfc8f7832501ae19bc0fd40b5825202446398bc7104e025c05a8153826e2f4a05acc21151602d461e8a1307be200a09cc7310e5e30d40a98b74826f2ea45dc837905d904ae7ec932f071e0d542a040ad98e62ae40488c73025202b45f84101944229743fc810b10320402056cbd3178e118c5f58703152e147c52f8379131246cc40187fd106e202446284af17de04e409b837b09fa33fc0568dae825302440fc812901da18dc33a92bd238e18c494c906717a62a5c5f5837914ba18dc33a91c70e2a4e6c1c582b9049e2fbc3fd8b69047e3792094c09103f22ae404881f9176204ac38c82150c5e00342d985bf03a647e40f38203188e097c3af8fc722b20a9c06c851316d20b3c52e8bef0f6208fc3df8315067204a2095c09103f2154c16d87150256144c25f82a119160b8c7ec81310b022ea452e8beb17e22f4c18589f117720de43dd807b08761e546a2859b037634e2095c09103f22fc454b8beb0c3a2f4c38183790e2a009452e86f91312077c2968b690556209c510843b04ae16d4337812b049608044dd85d284af1cc40fc8beb0e062fc4334850117de0ad45ee85b1047e119c3214201812207e454b8bd309d6094409581e7040617443af8bdd01b2119c25287b50f621f9440492e9077d077e04881f917d62f4c38a87f9104e28841bb8bdd088a0ae45f78b6902831a0c2d88114821f154c087410180f6000407bcef704f6462c11c40b59842319462b8c291879029639785630519024605280911741029607b8041012231cc08081410eea029476e80a304021e5c60a81f1152e292c5d18ba5016a02c437e8665239a4c720a0c10103be305407b8e87022e010404881f11c56292c2518ba4820303dc048814102022e8c37e8ba7149619a479081f100821bd44178dbd1092136456082a117321a1410741418e2a03dc02086f50122095c8bc82150c5e16cc0a085cb23f21a445d3871f173210f432e4257812203dc08b804103e22e9c7158f211682292a10fc6650df20aac11f9015215e18fa080c09118e616b454b40f7812231cc5d44091812204040208271073244445f186370cea471c315838b01ee1dd40918da91dba028c2e587970d8601b4740844902ce2a0c26c8dbd0dfa2f7a07bc09104e22f8c33a8637238e0e2c8f7810101222f2c1cc827117c618ac33a86370c6238ac8e3838b049a010463980f70a3238446f8821786f24d5a100c6750c6e471c2da861105b9077e38a868b03be101c3a28f33067e4cdc21585390afd024608080911d0e18dc33a91c70716305410087751dba028c3cb8451016221dc19e82170e5a172c6d4809a842f13ec0208217263a14246de86fd178201945d94217a3d23f92100c0910cea18dc8e3838b23de024474386750c6e18c40808117238e0e2c1268c1509f6010463985cb040203dc28c8e111be24d5c1bc82d3179e095c5bb823f14e503de33a8637238e1c5495e91c32532085c29880810ab603da100c0911d0e19d431b86310202471c1c58c1509f601046398fe50a42) (q (ReplayFast.packedGroup 6 0x430c07a8225124608ec0568bb90cce31f45818b97184e317463b84ef152a40d42b087fd20be1efc1d08142815b0d7c0568c2718ba31dc8d784ef18f902b633e845b1f6a1a0414c8400812b0d7c33e85b504660c644118479012a2ee43338bf0812b2f9404a8c270b32310c50c881118b90256226845521c2048c056845b012a1a0426c92891e66342c9a840ad8e62130c4148c9a812b254c0ff408d9ca607f41e38085024619f404685d90bb64bd4111827d1b52094a046c50f236a0f1c042800903fa0c641af836906e200ac16584d91b5205f45958181015a03640ff8bef0cc22fc2042c5b517ee43a47944059801a0094042867d001207f438d845518e62fc45f28a9700b22884226861d011a2f1c4ae8523247236e43ae8d79059a2ae2046cbf109ce2fbc2d8868318aa0f1497e8bdc810b00340fe89db18e63d3c1648ca1010a491471a40858aba023433f8405255a242c4ed82f4804b009400684bd0b721f3c33c829f03fa0a0c02785b70056375c31b82310d4a43541c08d4a804b00340fe8095004a3914002406f83fa209c0024025804a003404a8727001201bc6348b031906309c2cc8703117a317423184dd010a32142d8859f172e0aac71983b90ffa0d842408c431ca64392042c72718d2309c62e84dd0012320c1bc870303fa2fdc855835f0c321c541bd8085053a01b4621822f1852083475988030ac220dc3a28681027901be0378025012a1c9c078800d0cfa00240fe811f17d62f4c39392d521c2167c59580d710ea21bc41a8831024a13643ab8cc3118a265482c4125a5aa438406b8b2b10ea20d4381812506be17642d787cd1752432c4628e4b156a0aac5ca412581ae4b548708ba90c3a049208fc0951c8a0032037c00d004a0254393810d03fa42ac30c8bf706be18ec07890e102620954037811f1826313457485e306f61cc40428c310cce10ec265838520c21f8c0708efb078101be5fb85b503fa136438a806f06f6330c751829d00da0e5c23d82eb045d047e0068025012a1c9c08681fd215618645fb835f01e2002408f8129187a315c91a866708c63f7c5c84129801a1c9c08690e10e0648d41bd829d00da08bc10681250cce2fec616837911162204401869f106e04f2092c12503e21454604412586f204942318881087604e48094125985a2dfc92587310fce21c208fc08506f5043691a80d681e3003445e809481af084489b8aa4812b035c5e880f10082035c63980950a320fe40068009004a04345e7811717961c8c4338755179a34bc5ce410d83fa01bc00240f181ae31cc5e9406f8e2a07f40f785b517ee42ac87485f306d201bc379802b1cfe034428e83a481af31cc04a851907f2003400481fd01ae001422a844d01e2310c62e8c7d1906309c91c8379244e382a078c1fd000a19f4004811f0a3207f4002844d07f2115433e80090b6a13f45fb90ab1c160d7c30c80531116200c3f98755175215d4333810481af03c437f804101ae31cc04a83f9001a19f400481fd021a0d7c5fb85d90b5e2f145f18ba70e4621843ff8fcb01b206bc2588afb156a1a1c0ed410d80822f140478ba681e3035c63980950a320fe4870800d0cfa00240fe8c5d160631f46418c270b32118c38183790e2a03c464285b1024a1764148810d1b6d04961bc835f244e0ee41628db681e300246418c2706f23174581867d0b6a13f45fb90e903c20da4037858b18ed035e639809507f203c402086ff0e4621843ff851921c2003433e800903fa009406b81251782118c23f8d3506be03642ec85af035e27ac14487330cc221541638ab4824b010437f872310ce20dc43087ff0cfa00240fe812508c611fc69a835f01b2176414881af025207c45d28f23107d04a61bc88c51b6e0b3455a4125973623145e140f198e60254006867d001207f401280f1023f2fac05ac51907f202d42ec85af05222ea45f2870321c20de423683b3197236dc2318ab5021b0b341629032816b0d7c5d4861d17ca0de405a846c81e3146406bc1fd03de16d45fb90ab21d20da4015811f0e2a032428e8f34816b10fc440409598e600340fe8025020600145e9800d004a31cc0fe8103000a2fc400681fd004a040c0028c7300122fac6398025001a07f40818005012a035c05a8be481af1c540fe81030cfa3efc9af92990bb61e6437683730c8a047c79a893725760cfc12980d7255209f4110819c81af0dfc0e5937b10f502d600681fd004a040c0028c731c4a1864639800d03fa00940818005012a1c5496a844d08aa002406b85c706e60dac91380b51caa36e4705848b06f235e41668aca81af19f40fe8af90bb216dc2538103000a19f430191b503122cac129827d0532112c7da85630ca502d638a85c7090d02560f785b517ee439c1b58dc11caa1c5437940918ac61892040c72f1d81009600681fd004a00146398009152e01645d78a2117a610ec30e837901222fdc040835f11022f1a048cbaf1442187421d858d17dd020600681fd04a10096413802480b33f945f5402d8ac64342012c00d03fa00940028c730012113422a8521093e2a5c5e98bf117ca2fac1d9837917de13f47054025801a19f40fe802d011a016438a852d004a4aa42da90ab17ee088c2f98f2a805b00b400681fd000a072422a8c730a42127c22689771b6100b60068009005a148424f87f9152e) (ReplayFast.packedGroup 6 0x1ce42ab8037000a045400d83ad06b603c42a584d501ba1c740a840dd800a04f427a8d43001a1f7a06dc5a50aae006c06d88b71212038444c40db803616942ab80370b56036c31d8122806f3eac01b40db81b6272c55e8ab505ca037206dc18313e6301406d82e51319060e070894505ca27da08ac22721f500de01b85a50a96155c00d91830b5606cc08a89d115e22b645718acb08ca0d840c1905703fa289a0c1d18315b2006c5718acb06c216942a58af108ca1cbc2ab89d1118643842d5881905ca46d455a8663078a3564438818d22e9045600d85a50aae460c2d581af022a20640c180e113fe0d844fd41838386248473b41158036054408a8183122206ec2d54115a306006c2d2854b035e06d401b85570b560d8448c89ff066a04544038da309ee26740ddc1c31ced06d66288c3506c230620d7c5a50a96155c8da8bdd003600dc2d28557230616ac4a98557022a201c9598151801a45aa08ac1e703661e4c3dc82cf001a0aa40fe8150806f16942a585570e72006c8c186810c6e3eb48558a33131e175489e916f116a3d9475180490b5e1bbc88c8843011e304c5fd89fb1832309408a8b6a805f00bc01b8cd8834f00341988bd2833b124493e402d88ce00b20c4c3d11a7627420c1c00d082a2ea20c0c019154e28540bfc00d16160c0c5d440d386e2061420f40338cfa16d48618247030a034c019847882fb056c00c8abe82b700345908303142a304a0abc5b30c5e344c0024153894212a46c8414380ee0f6c3cc82de817701dc33a81431e2e02ec1f183dd013a15f205dc0bb0a6e377205dc1530cea3c5c37685b51da602ea0a9c67525fa3eba0a8c9d51476465c59841438cea050c12f84210b6a1f0c8e18fae8287457c9078c3e828319d48b8413d814e45b209cc019024904a60b48125801a22ea091c00d00c1047e3d081570d81045e0068a6a821b3d24377803481eb389c3a040f18bf63ff2076c3ad211e0e6a056c3f322bd026e9108c00811f05fc8e94021a44239aa008c36d2689003600c80ad011e004400684ed013e29ea008c0ed0c5603b4006850f0246026c006902d00ea1a9460a86370cea23fc011801f0022008448a80f11582237c47392cf00ca1034471835f270e1d4437692bb25ea3e0c3a18a3c81e34384006902d00ea1a9460a88c3127624d4456872d0b62199442c883b1e4e087c46940ed801a143c81681230e3623fc04c80ed042a18bc90280091c82467c92a82a5182a365446b874327223c044a6815b02ba438426c889b11e617f446f40ed801a026c816809f013201c4010845d1e4e235c07688f311be239c469878101e2197c30b81fd255103c647f807700e218a4032835f082d03b645c800c8137008c780928b0ef1023e04d80ed001a01d4056808f0e4e026c3528637205a043479380f1013e008c1c988ff00ea24d4493891101ea395a086c08f272a026e00680230cb20034056808f0e4e026c48180f191fe01dc0389233022e237c47588e70e46218443387ff0fca30a447185550cf63dc420e843706be388447b409b801a1c9c81688ff1a6222ac80f809b1e4e03c408b88df11d613a417b40f1927a24ec49a8927125a246444e814111b5023e04780ed001a3f1481680750d4a18dc0788f271236027c011839311fe01d428c8e111be2237c10b88ea81eb260c49d40f1801a3f1481680750d4a305447f88ab114a3c9c46b8903109e28a2072c6f9134d023e056800d00461964072800d205a31cc47f809f013201dc038845d01e2237c47588e7011e0d7c1b0841681cb00340118659001a34c447f902d1156026c62f8f2711aa039450e80f11c5628a2078c9351276249c49e892f0766244206fd38f127902b600c800d18e61a9a04dcde90ae6198c49c400d8032003204aca0500a60e7c1d18d3e811b2ea45e38bb913e22f4c52e82b501bd021e604800b1409021634d918e80df1584146406b887e189202cc67d0b6a19142e48992808307642bd40258cc23e9a006c00d008219e401281fd0d590106020800d1f9a0104006806f004a0104285800d001219f40358059175d01ae28683c700d5016602c800d0cfa00240fe80250082142c510850b0ff200342eb8a97021620645e383610876256443e8def03022da45ee816d1aae354c195888680b3209c020c00d00b207f40028e53001a009402c81fd000a02140048041010e36a402c800d004a07f40028041001202140438319158202345f4907510c21e2c5e283c70cfa4aa403c817d156e27bc5b3809517b5023602c800d004a07f40028009008202140438319158202345df8be10e5a19846d483c703fa0014042867d0012010437a8a1d255236f439b807902fa1bf40a88793141a2bcc5c6809582da1aa2046c059001a00940fe800500120104042808706322b041e3867d1b5205f450e85cb04a609f414c808d0cc22ad45f38bd9178627b437e84650a65023637a8dbd1f6a1bf421f8ba2810f0e645a68d831fca026c27d83cd1da902160f7808480b3003401281fd001219f402c850f078e0c64870808d012a4b5422680ad1b5203d406b92a904a62cac043827d22fe0a6430c8fb5047902b600481fd06320f1c287867d1b524aa412983b70f3e09f42fb829d03950256012800d001207f402c83190a1e023487081230cfa425c2da8bf7021a08cc226835f012a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00d821b147a181c4de401b8016007c11b87110cea002c37385d51bd601340678183011a143428985d31d4602841ba80610a2e07f4904801917623afc12690cb24360d2c1af86eb09b2068400d874b0efe41ac04790130129033e0c1808d0a2637ac33a800b0dce174c050837506963afc7d785170c1a1cfc10c8031010f34dc01bc0610569002e046850d1bd619d42898f610016007c00d85d31d4600642ea80a106ea4a8c84e815f2226060c0fe8ebf049a1bcc067800d064e4e22005c6751ec6007c00d803702c6002a01bc08d1bd61bbc289803702de16cc2868291030616e42db85af0246023406c85131bd6143428b84d9003e060c01890cb010e0b0c0bf86d7086e0544161921b0902200c3fe87f3165a00340bd86510fba2d4c31684e4810f023428b8087122206ba043c08d003e19d42ce86d6801702342898deb0cea00dc8bf86ef02de16cc2868291030607b42dc85b70b5e3d8428b801f003605a4015893700c2486c018819f035e0b440058087142e282c4ff8109078a0d846fa41af9cf62b2a0cfcba905a2002c04389ff13aa281c1b082a9077105a62d98291024601c4488800b113900de01b8c0c82c7444c0af40378b6601542dc801f006d023604681a1002e006c2d38553003e37ac0b18a3325ce05a20b1c08d0036007c028816881431f4c2ea408d8342006c2d385571bd6154c33a917f003e29140b480192139007e0d08deb003619d40d78637003e175451986ef0dce01240b780478aa6144c2d3401f8cea18dc11386c908a6060c0fe8deb008606bc39586c321ee006c95181b5003e058c0068061033e3e4a00fc0470c6e00640d7872b0342006c0da85a70aa64a8c0fe8deb0306087484e8823003e05040f580a100c202320dac6750c6e089c2ce86c8835f18dc0d08deb003619d443285d5146616dc0248e5f12860dd20d0c637030637ac78181af254622d467180f7036a1e5c0d08d9c836b37ac0c18f03035e4a8c45a863701ee15dc67181a11db906be33a85930e7506ae15b82fe8327114c73b401b8c6e1fb433a801b0b36165436483e50d81006e33a819300350686091819f91fe22b444e893b12320c4449641938cea168200dc01b0d8106462db85d8831b00343ee41839bd618dc95786750b6a3f247d7417b83fa002400681a082b70ab4139415591ea2d220a9c2a9079234341b0815a82971c7409c413d83ce14fa078c1ad035602ac0784129911e04e2093c71d018d04964488004820f0044083411983fa00ca01ac5b5006a07d4104817b07b600aa083c1fd0009007613a801c818f0034293404b8096031c0cf8106822b1c740924109940e0de44fd40d5a6b20352078c40f024e3eca06ec34d1f1a135206dc10b0212014474740d589aa133205ac00d003245aa03bc08906e2107201dc71f20f6361a01bc00d114d004633e81fd006e4d1439d8411050208ec855935f0dce16bc0088e53116a002400c803b0e4a438401891b517e205545f7405983021874293403ba156048a01bc03b006e16d42dc86e704a6017c72988b500123c4c2dc86e703fa19f40c880591e82088c79a8340807700ec31c80370b6a19f439d854f243607f4413801900be040c8708e53236a00243738619116a3c4c19f8181249a149c8ff85fd0cc22fba02fc639027100ee01b85b5024500de0fe867d00be00dc01d4063a1ca2c0a01dc73b08220a0a01bc67d03fa017c72988b5006e018c413803b1eb2002439d84091256027c799829d03fa18e40048019086a3c3403b406383fa19f403140778cfa00342938a6b034e018405a406383222d5a01dc00d03fa017c1b4829d045a3d6487486390032394c33e803b0e7e1d0c03180770f36390c37981cb0a32148c23a84b518da057a03bc1fd00be0da48468037053a3d6487486391ca622d4004869b205a01fc08c8245104e00ac51f851880c71cfc14e81fd1eb20064729867d1c86072c3078128807707f414e822d1eb218e472988b50012006433e82f31c121c4c72181cb0a32429c092403783fa035402f4031801a0064535402f88ce1ad2011c23b032614ba00dc0190b4a155c39c91830b56160401b8005022a04f406e80db0046018c000801b1ad635e466b803b07ea1faa00dc0dd0b4a00dc2d5801b005e0b946c1402f8e7201d403b8f428037018c018802f0d72008c06e80db0b56460c2d28557006e001409e854b0e72006c87b83f117e6241427c8f3f1315018e01885ab0b4a155c8c18037000a006c085909d0386007c0514031806e1a34091402f8046037406d85ab230616942ab8037000a04f439c8115003616043f4802f00c603c40518771086205cc0188e1f1c22042c065814b2166054c0be40f1803e23fc84e8d7c80c740ec483402f8fd200dc38e801b0b56018c01788ff01e205ca031c5a50e72008c8e283b10ba500be2d59183003616942ab80370e72001408a813d01ba036c01187e90d3a1604017909d003e39da017c0011ada35ec66c802f1ae20d8c031402381ba036c2d591830b4a155c01b8005027a1ce408a871d0a96006c34e858110460154501837500021744011834b0fd200c407881731aee35ec66c802f07da018c27c8bf281e30b943468119133100c60008d7919ae35d401883ed0fd503762d28739230600dc00281150036037402a85d1075d03762d591830b4a) (ReplayFast.packedGroup 6 0xd40569225002a19cc389801908d214241d382e1008206d416040ad8b76170c09c850905d2096c41c4015802e00340388019002a004c16084690b6a454201ac019006901c600b903100e2021676f8ebd027101c676f80710a1204e2038c71308d2005c05781d900e2153498f8e3d0eed01c600b82470ce61c4c383813f11661d0c16c80d50219013e05980ac802f3b7c0918603120604e400b829d0a121c4c2348f0d1e32028a00bc1390a1205840ce804f0e2611a400b8071010a3c3426840858e2604840158f0d01460e0c2664071827214240b0819d1eba013c305809d07c201c40ce8017024200ac389867d0c8a0dac0c5827f244a132487f40718272013c0b0819d002e1424389846909a601c41a58e4d1d1612ec41c407188d204e4284871309a605840ce809d009e12546778365025e0e1c18d80851e25005e2848469002e3724174873921bd013e03881390a1205840ce804f0e26067c01381eb1d15067e33e8071033a013c015864506d6449a027c071002e013c174419d8e2611a4906416182721c4c234867d02c20054066804082c3003428481bd1aaa01c433e871308d23d740b082e103fa067a0b0c0710a123d740ce871300323a6c02786a10f3205820dec71308d22732056c50908d200ac056897483770484889802b1cca043412d419f876e00542bd418b8b6e4aaa0a4c72f0315042e0cf814902164a2c23485f8833f067c08541b5818a20e406441af89ba461a0d0c89509ba06020cfc469096506760388f5d0f3d066e1bc8e0a806740b401940778aba01da0c9c5bb0bb9060e006833082f718746974171801a22120b7c00d264105a6006912a82c719b4180415d8a9e11ba0acc1271605053e006865082971bdc26541478ce60df2097c4730d7d046e33190b682230f0c78540ff83fa394c00240f58b6217ba079c00d23fd033e19f82b71d5a14ec8fa40cb8df20ccc3348870806b4e246df4033806a00ca042c38d125616dc0a0404b810a2e3c00c804a810b003431c80848167153475e8469004e03ac0908cd50dd625a484940ad858203f44668498809700340254085960e00645518303111e2e3a025caa306062c1a01ec827015a02140258571007a2cd447883cb0e22408c2a5820506ee028c1a391610196181409780b30b4602c493a40b3a04600f41e5804b0165032e01e83cb0ae223c42b283490e2202b410283471fae1f343d9853c8167033c96c40ad807a02142b883cb20463ba2042c019007a15c459a87112046152c9a180ad052a15040598c07219239641a38085029e03cc06540b39402427417d40ad807a16cc2a58571268600644788b350e2203d40ac851325b202cc3d98c6d080602b2059c571007a23c459a80f502b24b6438880b3112202b2059c03d166a03d40ac92d90de2003405940f5809604e2059c019007a15c44788b350e22408c1a38e59242a02ca065c1710749021602580190ae200f44788b35226a147c8af8604809742c401ed023007a4b6407f804b0e12021435986bb08a61b12042c04b007a15c496c854b01964c04042404b81fe00f496c90230326408c01e92d90a9604e44ef804b019615c407a811b0dd21c542a093231fba04440af822b01620c3c0e384030bb1046e811803d25b204e42a589df0096032c2b88749014602c4006834122c2247a07ac03d25b2032c373864d01e904460af80b11f9e071c9c340ff8ae2463c09c8571009600f408d88b10dd24c8c43e8fdd0a96150496c8ea10162057a06dc0ff140d032e2b8854b0842109c663404b81b6012c14b864d0f660444374846b0916006406581848223152c08880db0ae23742088c57101b6046c458874b0dd24c8c7eb88ae81b700f496c85290ae2152c06d8567088e03d4374859681eb1a6c45840db8096152c2b89343007a4b6407a88b1084e036c2b240f5a5b214a42b8854b0dd2150400c80b38166457a06dc03d0ae222c4143869a81670524289886c809715c42a5804b0dd2367c2a0873b01662d1c2b890230e7e1d3c0e840b38c8e2d1a025c571009605e40068346809700f496c88b1084e15c43a4804b0a0a192c0068340809715c46c785670ac900f681185710a9602cc01e81c103364c8c2a286e9028e377a01ec54b0ae2012c37485412646058c059803d01b6056409c404b816600642a5857126861d044588159038a042c0ce8f1b06ee012c34d40db8a9615c49a190230e123bfc693851701b60d1a01ec5710166457401e811111260064085403d823615c48ae90230a9606fc01e8f3e8167003405940cf9e7e04e2059c54b0016033c0598fb90549033e00585710a96033c14a860501ea15142a085a30dd211dc3a4834711621db47eb817900fe37bc413869b038a145c00c815d0062149c0c087dd02a2069c4de836108760de42e78df6819f002c81185710a96033c8c7887d11621d2c00c932f0dd24c8c7eb88af00c2052c82a81bf038646d40b482bf01461ebc96a87870e7613644de85cf03021f740a881a706c2118c0f2901282d305740b1c7af0b49052e2b880cf231e04e2067c00b0a9610b46e9405d80ba2c0a04acf590009023e0a58965111e052c31c8964811b199c1c4404ba0ca11ac16f804b2649013622a8c94801719d46f7800a803f30941bc8c668037176c2e985b720f5002e31b8129001a19d400586e70baa)) (q (ReplayFast.packedGroup 6 0x648708715167a05540128eb916a900963848711006216c439687130e2a2d1423186fb0cc200946cf8f37161100a60148052812318641478b2880a71c2438a8b1c80531c24014805318fa30e43898c63177e1c4401886e701224d7c30c828f1839024638480291872014c63e86670e26318c5df8463033a0aa401087110062052400c90e10dce2a14090809118f619bc6388a0f02f61924070807b03ce000441185d881230aa420c40538e121c4c0148c63177e1c4401886e7028202ec1af8c7b0b620242014c709178e014c01487090e2200c4373814101760d7c04885b117dd0246231819d0552052438486fb0ea61cb45f7405380521c2438880310122317402980ad98b60ecc60440538e1202446168c5d087a052438887130a32014c27e8240812300a40ce82a900421c24388803102921c4c37d86e708c6024444588030fca02b4196812126be122430c844d017e388408c8b6a815b00a404880ad0292118c0ce82a90e121c4401887150e261bec0828753244e146422a844d1d7e382c10c85eb1bb104160a487130e12146422a844d197d02fe018851908aa11349138e0b197e28c400f40ad829200a404884630e121c4c3738489012e404c28c8cb6812300a4231819d0552008438487110062006487087130dce0d7c24480970242013c20c8c4102022fec27e818a809f0d840c040298e261c245e940218e121c4401881490e261b9c8658021005239e46268c61186205f41b08ae508fe319c401866f01761fcc3aa8c690cce1874082402980421c24388803102921c5437d804f167a2d3c5a48b310ac600a4594404f812200843848713219605240278c51185a158c384871100621c4c37d8c0900a602b47678ae70786203462d92af105642fc62e404f812200843848711006202fc0c08c3508720de4158861d18ee02ec33a804e817f1c240ce80910ac60aa4010871321961c4401881490032438437d811f017e16c46208c25003e0d4205fc56304b2265c05f411f812219bc384871100620524389851909fa04a40c04091833a0084384871321961c4401881490df62efc6378c39012216c463d80bb0a3213f460e8455089a066a048c72f05524a543a94021804219ec0c0804f8e121c4c28c921b2196067438880310292006487087150df61b9c02781b50c6e4b8c0a08991016a0d7c6a6847f0ffa20144048091023e2d1434c8c66823f0de47678e111b9a158c2f086e5169102466318b4f18de047c63d404fa436432c30e804f18c62d3c63d837905521da2027d21b219602445a28c670552013a048c43f0766316c0488c74836b321463e8b5518d231dc2d882a904b1008638487110062052438986710042146427e80bb18d231dc5d38c7d02530de43738563015a0f0c0948e0e80431c243898711029206d45df8c4d18a2158c34e85191812014c27e843f1c1e008470541b58e121c4c00c81a700221c240a487110062067438990cb0a3213f40c98891036a06045408a0b06f219a465c8fa6836b158c0358180833f1b9c37482850e7a3cba0cec70900322ae20aac15516a500965a28b5313aa118c01241938e12053e00c80f282931c4c38483f8820319bc080825e823f16c40a4411d87d20d6207cc07f04cd03b631b86a5053e07f452140af8c6e19f425e86ef0dce4a7408f8e2d1bce3edc05590f8813704746ed4087803228540a8400f8cea4bf405d800b001e0034030858501361dd46708087013223fc488892d127624bc48c8457078a10e431b8e168137141c31a4087801e3a1c00686750c6e021c15186c9016226f2043c7750145003e33a92fd01f219d431b86c90b0a002c93180b10472002c07c86750c6e1b242c2809b24c602c404c86c30d1e1a04043811f10ee4a6482280bb257a471c83d8dc1029e1bcc2e680af01da148400786231379053e72a8e4d068d03e631b80f8801f4a643cc85b90ba6003c2ea40af824602bc01840f98cea4bf433a85850016021c08f80f90d821a3c82280bb024600c400c8681015e00340a7411f8d26064a043c6370e221c2405d871500621b9c33a90ad2532174c2ea811f238647ac6a680870e221c2438a806100621c4c00580190d0202bc0a7c0f3034e00dc056814e815f05f461285b1015d064e54c86c081771a2c95785b50c6e05048c083ff017502f605e8004831714642f2417f89f62efa0b6c15f0271008e3df881302da008c6d9417b80322ac46318bbf0792283a0b0c8271661051e22b8c0110ad04fe33282ab04f104c638e812f8032053a094c73d0ca904863848019065e367c0c4411d884a028a086c00b25a9037617d803081ab10f4333818521560d7c30c8f0b023a116a059cad913a201ec51340af97f63064612802d183900ce01982f0815b158c71784670e060de4271881680e300640ac405f801a3bd2027c5b11f2e05ea020c13100be04a200bc17f1595005600a8511002d005676f813908d21c4c00b80ad00e202bc25c80b3002a003401a8509008206d402740b383b2170c0a3404f806a006416081bb03264542020c509002a003400b80710ce61c4c23480c11ee60104816804e815f02b400a800d002e01c401a8edf0ce61c4c34a88a910ba16ec59f802b019204e428488e101ba07a2056c00d00e2005c01a8edf015a1a544548b3f05d204e2056cedf0272003400b8edf00e2) (q (ReplayFast.packedGroup 6 0xfc00c803300920014816805503ae080c02b825f0c5e009602980250e3a1bd40a88169018e05bc08b836108ca016c88d404380020034030803300920014816805503ae16d410180570cde1c7483d8e4d1d16032437980d104c60f644868697056635342f38059008602a40538fb300b9016e43088630ffe11fc555825d00b501764de815f0ba2081c0c04059835239c409c405787523934648405580ae0154101800480ab015c0198179001a018406980890aba19c402a84850c7a1ebc20e4057801a018413a8125001a0184039803302ea0d5c0bc816b002e1c74000801920f6014c012805702020164190807f078605440b48d8502dd016601f800d00c2005c38e80011b7e06e40c5405788260c844dd40538032017a024d0c300c100ce019871d002e003403080010b6a19bc304804907ae32ac211801d05fa49b44da835f08c20ed41fc872310c21ffc23f80868093000400680330c120184337902d0b6a1544002926d07b641ec101817701923c3a019c0ff0e3a005c01f800d00c20064079815102d2031c3de84f1009218640194049803205a438e825f023a0d7c08b903521de017a019c46509e2006408a871d205a16d40e7862f00be045c0e6843f0dfa3b540c6845f202e2184019826f030603643ff8e71206a0d7c0c2810124d241ea01fc00d01760182019c6710d2e078a012c4f502fd007e00c80c6802f005c006856f00c1005e4138019020e45f401e871d0dea05440b4816f0016031c79888010b12017a000c033020e00cc010803d00020064012801f010e1c5438887130e12002c337815907f6045c30d801700323d8c8be40338e12000400c8711010e008401280310e262ba456c800b02b22b2c8ea828e802f069c0b484df0485000600f80211bda007c010866f1ec60004010800b010e006438487150e2200140fe917d060604cc5868b17161601640324001803e00040c2835f0e12008401e802500161c4c86587110062021c00c90e10dd6005c7e68033007e46d407084830ffa20040248b8b16ea3cc45cb404980462f7200bc7150e22009400f8021007a00040c289bb1c6242ac30c8ebf0e263a8c1af87090cde002c8658031010e0064870809717623d8c01f80e10906200c4028755002e3ccc3e18e65013a0124152822e802f1c2434088710e5e07c463b8d1918690006010800b004a1c240f3801f0cde1c4c3888031010e1c5400080171ec600fa00bc019034e031c00b818d09ba054c04840018042002c012870903fa007c33787130e2200c4043801904be3d8c4118649007e038400080db026e031a01fca07143227fc08482ed13f500a626e9010803f1c5403080210016021c01e80190e121c5438887130062432c90d801f190a05645aa8c690b622cb43fe8029188630a45d340298e120084005803d0e2631a400c8159010e1c4401890cb0e2a2d5459687fd02724384372880f05521bec373867b174e13741bc83b9035e12bc1af80d900c6044c9c385d9037e29fa00fc021007a1c2490d8019003e00a401f80531c8a289a029c0210e121c4c01e90cb0e2200c438a801900a6391451d40538b62438437d82a910aa20cc7228a7d118a299201fc70900222a3a014c70917de1c24010803d003e1c4c86587110062006487087150df6043401e921b00522c742d8921b0552214c41d82b520b100a6341803d00322bc45138ad91f9a03d48da8e84803f008401e870924361c44018800b0032438412a801f15e2017455a882715b203d44188bb113ad007e010803d0e12486c38880310032438438a8333003e2c645a481610d0603d441889d6803f0ccc010803d0e121c4c86587110062021c00c90e10552009402b8c4118ce309400f82ec804b209c010c709016a006438487110292008401f802910c2009438a90e10dce014c558806b0126199c0a58677105d024e00c816e80d70184049806b1551024e30c861b26be305a035c47d06c22a9a029c025004200643848711029200fc01488610ffe1c4c029847f06be03a400c87090e2200a438a830302de0a6c58a405388c6060a01fc0210e2a00fa012c0210e2a009401fc0610e12006405d80c6804b006438487110292008401488610ffe1c54030819f004a0d7c81a81688053446c08b402583261c540108061033e0f9c31d814900321c4c37d80e90e4621843ff8815030634d4445803f004a117c0498e2e804b04c4010c14900321c2487087150e221c4c37d86e70dd200c40ce8021005205740cf80250552014c056806b0e5a16c405f8c6308c6214c60e8837118902fe384871100621a0c330872d0e2602fc0be843f0c3a047c22d40bf8e121c4401882a908c6047c20c406b8d3a153c966803118f6319c33d8519184a04ac00f843f00d618744408e0b0ac20d7c22e910f0a82150c2ec80b107a63f7483d934302d902b602980210052067c384871100621c4c5df80ad1899014e38480b5004200a405f819f0e120414642872d00a6047e3c28120820b008475c8028817f067c3848711006216c475c8c8480a7067401282a9004200a40cf81490e121c4c37d86e7017e319c0298c84817f067401282a9004200a438487110062052400c90e10e261bec37380bf0cca3ae46348a911a660d7c24440bf855210642318eb918d1014e699835f028100960108029033e14940ce87090292) (ReplayFast.packedGroup 6 0x12422e41578e5e049422d80c682ab00c41b485d11eca11540928e171c0a17a46e7405f90b21fcc02f85d90baa04941af861908b60fdc06440a19ca23d8c134802d015e1cbc00c90e110e2206c47685610002099c12480750e8a1a0432780a11d1604f60a78e2f007d0286397801921c221643aa800b014218640aa801e81a709a400080130016428c3a240af88ca02d2009c02d1ec6099c9b782490d2a24341348001221a0d4c13385bb0a063a247458013060900be06d802f01a50156216813c805b430c74a80af00c619f47b181571ca603cc063818d001200c42d8868300aa00b40a88015007d056e09f91ae82af03b47dc4155829e083c0684153878a018a0a5c1e717a90236046807b011d05260f98212828f01740678496803b02dc059801c828b0ef40c0414386f206020a0c4e3030104fe2778180827b14941f0401d8a86007209bc547003904d62a4801c82670f3c00e413187ae0072078c56d003903b62a8801c819f153400e40bb8a96007205bc471003900f691a803c80ef19ec03b40a98e7203c204dc009006101e621f818080d706c409c40058df20014649403781c20b0c0a84021866a065c05380790552451c141400f830a0d7c0a28180801718dc005800d00d5002e057800b001e008401b86750f2e0a8c05d809b1cee1d1201bc00b0042058c1338715067e457406786d4804300340998036801f003c0104037806e220c0d280b71d4100de4478037015202dc11b40a980c602a4224800b0c5600c400c8e771d4230047b68d370e8a0084589801d078a063201bc00b0152112431580b11cee3a846008f6d028e1d148ae8031004234dc589803681533c9c00c888f015102ee00c904501534afc086406ba08a01ac05d806280d703b40358665012501ae07f80ed0c5600c42d8863b0032035c007800121c204d4054806b0262056a09ac00f012618ac018801921c200042d8813e81db18ec07641338c5619d431b91c7043102ce2bc801c800b001405940df800a037a06bc00501ad04c60029292825f001490c412b800a0622094c0050bd9049e0028336824b00142264123800a2caa04bc005012d04860028952823f00148ed411d800a2ec208bc0052215045600291b48227001469d410f800a2462086c00511850426002889c820f001449e4105800a240a080c00518d103fe0028b6881d3001461640db800a2cc2069c005186103460028bb88193001462140c3800a283a05fc005143102f60028ab8815b001455240a9800a2a72053c005163902560028a908127001452e4091800a22b2047c00516e902360028a48811300145cb4083800a2d5203fc00513e101b600289dc80d700145134065800a274200bc0cb0fea005a031c00517dd00f619f86d5007a0adc38a8325035638e41a18f1280c31be443a88011d5e0e1409e86e280bf19ec1b4819080bb11ac00e405b88160072002c00d000901662a0801c80af224c00e405595ca0602029c5090185010609a8180807f285400c81a6806700f400e40078a9e0072002c03f00c240b42da866f00660104002800703e6015438e810f027101066f680338cde40b400c804100ae0c0c04780330886001a019c0330032015c380818106062ac427d872310ce1d54029843f000a07f41fd82930d55015e003866f205a1c7402b84430271015e33785b500aa40b404a81f31b8207f4029801900661c740c08455026604e4079841b012610fc02b872f0da6330400e8ee30ba215342b081430a81015e21f86f511fa0a2c22d40538032049a019c0190e3a06043108033018d00d6638801c806705cc00c8619076a060430f832302e100a630e8180804b10ec0c0401d942a04ba00bc08d0301001e2da866f00aa001c38e8017017600cc00c80010bfe40b402980f302a20454063811709e2186c88d886110d21ffc416802500520d7c080805f003a10fc01a8591005606cc934402990c21ffc27880bb00321c74063903508fa222c0b4818d0846060a012c71d0032005c079815109e202ec0638053022e446c43087ff0c3619bc0f98af9000a0d7c00e9035084605a2003c0bb0cde014c00b871d00020064003920d08c203cc0a880c7022e2be4278911b06be3b5a003c71d002e00cc00c85b5000219bc2ff902d000e22bc03f802501423c5c7458e4d0de60bcc99a8519022a01b40b24025800e22bc340871d002e02ec337902d0b6a014c00080190c3203cc0a880c7022e015427886fd20ea017c43088e50ffe063400e86a31d15001e38e801700a6001c4da83f9004a186439188610ffe007605d80170e3a00640798151018e017c0d3843f18523a9422f818d06be00740b4402580a6001c27e80170e3a146405d801902a2031c08b805f034e186c0144007a05a16d4000866f0032014c05d824700aa3a2c00b800707aa0f6c01240079b7e0c6c190801900a602ec1238033002e16d4000866f0bfe34ac02b802508e616d41b4835d02021d247be84b706060594003896680af36fc18d801901761c7455889f502b2017c4658ee280ab080c05e40538002048c34a8f3310a222a42d9800d221a055c10183531d1227640ea84c08093157404187f10359010e15e8d208067224402a800d002e00fc019804900c2000400c8005205a075c2da820300ae010c02985d106964d8c01240538002003403085b5002e)))) (q (q (ReplayFast.packedGroup 6 0x2c00f81a7005a006405e8117008a1cb437c887101a222f440d800b006e00f41e284671c5e35640c380c2807b21c43fa80d900ba033c0a3849b09b20d7c092906107ee063c1e180c300de016201bc02d003202f408b80450e5a1be4438882d01a222f406c80f3005710f46a8808100550096006802d003202f408b804500c61cb4012803301a2053c01b83c3010e1be400580f9003d00de396802d0066053c00c80bd022e1be439b87b910e220143c8803d006e01fa01ec001005a006405e8117010e3f2c03f80a7007e0aa405b80b3059e016409a81e70e921ce40b5831f22ce1aa2012c025008a0344016814f003202f408b80d302a1009633e800b005a00f403180450e7600941e2802d003202f408b86f90e5a21c442c881b1076014c34080f50135014e000887d0e8a047c51a40258016032401280da80a3046407f404580160282015c05d019e46f200bc01702aa099c4f48138802f002c00b801e801f1be443a8eaf059e079c0074017801a029c04980150552005c015807e80831cbc39680b300b6018a015c005016a19a401582c30256010439780af008749347d34041858619a40798005016a038437c80b70166007402c816b078601040c6805b00c61cb4437887510623abc82c82cf029600c2020c07b0f1e254200bc015005600140498669010e053c03f869d0082001c068810d00c61cb400b40418e5e02bc02f8fa680571a74002802b004a029a015c10513be04e2012c5550175005600c80bc800b3b7c0128005018204e2002cedf004a156c48e81390a120b84002879f036d001600c80251dbe408448e800b0ab604e4170835f019e1cbc00a8004804b3b7c09c84691dbe010401580511d7a0334075805306d6002c0f981fd20f63994746918b012201cc04c902d021e04240838459026e018c03d8025078a351a015c00b0056040c022402b9dbe02140158041008604e428480fd00a64c243eb8115012a0634063835f06d64a2c217913d0c5e0024012866f01ee018c908872d000a03c41cb83c50236116465d8872800b06340638025012a045422a800520c201fc03d809280873b7c01581390a1238fc912402b801a00ac75e8f46805700ac020800d1e8e03ec029836b008640b42da8074808700340158f4701f6025c06280411dbe018c03485b90c8a01cc0214069808200340158f4700a60dac07d806900e601d6726922480d33b7c0318041001a00ac7a380fb012e031402182bd2449010e396805306d63b7c23488bf1cca01d40878109026e0f1402180910cfa244a021c0430df201a204bc00d02063d1a022cedf027100ae006825b018a01141b98645244a0114006825b00820dcc1b580c51e8e053401581dd267208d2022c0411dbe014c09c4041801a11a439c855b0926123c0938041118e064437786e70b7216cc022825b0f323ce40854045801a3d1c94e82e88083049c06284930e72003402880410ba61bbc36f86448083049c2ad800d1de2033c24784930ab2154c76f861903fa4d8400c812b008a18dc3178229024a115404b803101720014020834f003e0b9c0ab868300c5049e00a8edf091e38fc0058559012e156c9b080cf0e72124c2ec855308aa04942e9872f08d2049c09c80fd000a03cc115887102ce20b40d9858f0ac240e20aec2c3018d056e043812f009e11fa08ec711006102a606b802d0239004e016801304ce322c1e58c030b4602a202ac05520ed0556337801281f3013c78540bb803202f405d872f0032438400082a9021a018c0688087078a11940aa80f9006105562d890e320b103e6024812101a201fc39c913d0b6600248c585ff01f10436050804900320454011807f01a202f40a7801f0df2043406a806703fa024a086c72f0e62033c086406790b203543f981e712a207dc03340238aa6008c086c739003216d402480010bfe01fc09080d101fe046432480f99a2e024a011c019017a00640248553017605440c6846500fe038401187fd009e4aca050c019012b031c333818c8093157400c818d0032002c0248667018d012600c8095009203b405080d3809e056a050c55b02a102562ab80f280ef1a0479682b3006203d403140498e72004c00c80d6808723640864039805a024a01ac0330ade0cfc8ad89a100c5006e009802d0cde099a009c035005a002c0098e51012d004e016800b1ec609a41338013078600e4377865b003619540a7832100ea1a5c00086f12732010c03b8e4d06d20122021c72f00160494021405f827e02d2021c01921c200043a48561249a21e201cc02d1ec6099c0218249253a006c00983c304d21cbc00c90e1001600e41928f330612193c728814f00be158c06380d1007e035423a8fe120e5017e870872f010e0344926834480731cbc00d801904d243847b18871103600b413380390087004c1e1802d1ec603e201cc249015e00040b58fd50a55006e01680190239004e0168019023a006c0168269015e1cbc0098f630032438400682670c76002c42c88710eaa206c297816b00860ca410c86ef0072195c34086971ca2065478b861901e6031c107818c803700b400c811d0035009e0058019012a0ccc0ac401b801a004c7188075005a09a4057872f1ec600648708267001623b44388561103614bc0b580d30142009c2e082af0caa1a0402f8155003618640ab80499ae6) (ReplayFast.packedGroup 5 0x4bec78583fd1116404c2b080e3078615ac230881f026a1d9c0b583eb00f9004e00c818d00324384004805300060c3406b87310cde16d406a815103fa013c088926c8013002c00c80c7002600240a78019031a3f34031809b00660f1400c8003061a035c39880450d06416441d90bb10b20194367812c8027002400c80f3012600540318033000608fc02280192176039441d8339002619040c640138d021a0c08e87468013053c011930080070064001803301e6014c0158003006603fc02280190012006c095803d10e220143fa879101a2005c0058093034e01fc03d895107860094067805d0026261c09b402582a204847e5401390e220b406c802480070054016807f0006158407f815500c600e4199801b0df200240688e4f00d602ba001c0ff02aa018c004801b00720ccc2ab86f9002e00ac0228035004e00c438883cb069218bc83b85b300aa04140098c031e5a322c6ef831d016202ac001908f09b21bcc0a4885b08c203bc06c8d5900c203a2013c0ff22ba0554031803906661be40138009002e00ac02286830b62216443a883b01ea00ba01ac0ff0036002401a806b000100d607f815502d6006c2ab800b0e8a0414009869b084e161c09c4027805a002407f8017008a002c00c8107004e03240ac8101017e1be423381550036155c01a80630106393c6ac82a90ac205ac20c80310e22004a016c00d00320024089802b008a00dc01e8053012621c43fa802d01a100f600c86f9017900de00c80bd003203cc0688037001203fc00b8139007a154c28985f5072e0414051403d80561be402280190012044c4388805015e002407f801702b500de01586f9008a0064004811310b220ec09c809f013a15dc01b874500ee034201bc0190012044c022802b0df221c43c886e900024b7c02380d90366024c0cc807b031900b6033815312a100ae397872d00c600ac07693008057002439680630c9200b4004806d011a002c044808f0e5e00cc015804a805b1cbc019801901e61cbc019801b00fe002404980d100f61cbc019801b00121cb4031800b0c92007c015c43d0099009601e802a801301140288025011e006406b80ad0df2002c031872d005a012c42c8755011210f4004803100523492016c019015a1be400580890e5a00cc1e289d71062416404d402580c6009401b800d000a0064029802d034d014e005801e805b006405e802d022e1be4022872d0e6e1ee442c883b01a2029c15482cf03ce014c019805d019e03cc02f83c300b215840a0828c80bf1cb4785905906be23bc0184053805a006405e81170df21cb4438881b000a0f1445e813c806f009403180050032)) (q (ReplayFast.packedGroup 4 0x4384008872d0002045443888050e6e1ee405e8121010e03fc15584a5001a079c0538003090610641af80dc8007006405e80870002118c2328013007d00060068001061a000a000c0150016138400a82c302a200140008e5301250006008801501fe04e4015806304aa005437c82c30152004407f8731000a16d4438880510de1efc409813900020124016818506be00bc92691af1116002401f402f802200cc4f4812f235d00b6338926d078604c43b98561068d00ae08286f9058602a439888590f5a21bc4188005009200ac049813b062608fc0b580310cf618bc89e803b03ce039c385826a8057394c00240039122000a008c00b002201c40ae801180220112014c0070e75009e1af8bf6802300443348092804b010400240138df200640948001000a002c0098063024603fc01287c90e6e198400f4025800a001c0044023800a002c01985550a1a21f439789df03461a0447f80df0f8a041a004c0b300120072009c0b300b5002624e8748800b006405e80450032000c18680d700121cc406886f910de1efc009800500a600340d38141014a0a342b080a700ae05ac19d83168037050c014814480270054001801921c2011418680d700121604029800b024a004c031818d02a21cc443787bf10ea200442c87f301a604fc027828d070a) (q (ReplayFast.packedGroup 3 0x45c043807f0586048400180930df2003405382a90012032c2c188051d5e0b3c0f38185001e0d7c0a792b30065002600286710e5e00940198131007e053c48684db1f9600c41e4880303ce1f940c2835f00f2006a001c007000619cc39780290009000e00a800d014e0aa416180010242021c08b86f9000e004439b88710f72201416781e7000a022c00180270905001e031800900324384008872d0002045439b87b90f2602f4090807f010e04140028013007e005c33f802308c21194003801d016600340b58059004204cc5ab4023803243840008115017a04e4011801100fe010c043401380c61cb40d040098032) (ReplayFast.packedGroup 0 0x50a80011e9e0012000c00b003e00040088007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33633 : (runProg 6 (evenMask 217) (s33633,get4 s33633 0) p33633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h23 h28 h32 h46 h64 h79 h84 h94 h96 h100 h114 h127 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5016,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1952,(R Z5665 u100 100),Z1952,Z1952⟩,⟨Z2651,Z7810,Z2651,Z2651⟩⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),Z5864,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2825⟩,⟨⟨Z484,(R (R Z4462 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1397 28),Z5413,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2262,Z6867,Z2262,Z2262⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z649 u79 79),(R (R Z4831 u32 32) u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5552,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2454,Z7215,Z2454,Z2454⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),Z5198,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),(R Z5700 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2683⟩,⟨⟨(R u71 Z329 71),(R (R Z4202 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,(R Z5328 u100 100),Z1224,Z1224⟩,⟨Z2194,Z6219,Z2194,Z2194⟩,Z2884⟩,⟨⟨Z523,Z4584,Z523,Z523⟩,⟨Z1490,(R Z5445 u100 100),Z1490,Z1490⟩,⟨(R Z2293 u100 100),Z6897,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u28 Z3091 28)⟩,⟨⟨Z689,Z4863,Z689,Z689⟩,⟨Z1825,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1825,Z1825⟩,⟨Z2495,Z7339,Z2495,Z2495⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1038 23),Z5224,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5748,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2743⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,(R Z5355 u100 100),Z1282,Z1282⟩,⟨Z2226,Z6683,Z2226,Z2226⟩,(R Z2925 u128 128)⟩,⟨⟨(R u28 Z560 28),Z4735,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5474,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2342 u125 125),Z6976,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u127 Z3256 127)⟩,⟨⟨Z799,(R Z4925 u100 100),Z799,Z799⟩,⟨Z1844,(R (R Z5612 u32 32) u96 96),Z1844,Z1844⟩,⟨(R u121 Z2550 121),Z7599,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3859,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1084,(R Z5254 u100 100),Z1084,Z1084⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,(R u62 Z2774 62)⟩,⟨⟨Z459,(R (R Z4426 u32 32) u96 96),Z459,Z459⟩,⟨(R u28 Z1347 28),Z5379,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z6760,Z2246,Z2246⟩,(R u57 Z2946 57)⟩,⟨⟨Z594,Z4795,Z594,Z594⟩,⟨Z1723,(R (R Z5514 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2401,Z7078,Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u65 Z854 65),(R (R Z4980 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1921,(R (R Z5634 u32 32) u96 96),Z1921,Z1921⟩,⟨Z2617,Z7667,Z2617,Z2617⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z909 114),Z5033,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1961,(R Z5670 u100 100),Z1961,Z1961⟩,⟨Z2658,Z7822,Z2658,Z2658⟩⟩,⟨⟨Z291,(R Z4002 u100 100),Z291,Z291⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5304,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2166,Z6015,Z2166,Z2166⟩,Z2852⟩,⟨⟨Z488,(R Z4476 u100 100),Z488,Z488⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5429,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2272,Z6884,Z2272,Z2272⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z654,(R (R Z4836 u32 32) u96 96),Z654,Z654⟩,⟨Z1808,Z5562,Z1808,Z1808⟩,⟨Z2472,Z7267,Z2472,Z2472⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1009 84),(R (R Z5209 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2016 71),Z5713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2692 u20 20) u50 50)⟩,⟨⟨(R u71 Z363 71),Z4242,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5341 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6427,Z2207,Z2207⟩,Z2897⟩,⟨⟨(R Z541 u79 79),Z4638,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5452 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z6920,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R Z699 u94 94),Z4874,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1829,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1829,Z1829⟩,⟨(R Z2504 u128 128),Z7417,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z5233,Z1067,Z1067⟩,⟨Z2059,Z5756,Z2059,Z2059⟩,Z2749⟩,⟨⟨(R u65 Z421 65),(R Z4322 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1299 28),(R Z5360 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2233,Z6713,Z2233,Z2233⟩,(R Z2930 u128 128)⟩,⟨⟨(R u28 Z566 28),Z4747,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2347 u125 125),Z7025,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4939 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5617 u32 32) u96 96),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u114 Z2590 114),Z7612,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z3863,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1098,Z5259,Z1098,Z1098⟩,⟨(R u121 Z2112 121),Z5814,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z2787 62)⟩,⟨⟨Z469,(R (R Z4434 u32 32) u96 96),Z469,Z469⟩,⟨Z1379,Z5388,Z1379,Z1379⟩,⟨Z2250,Z6788,Z2250,Z2250⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z598 u92 92),(R Z4801 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u114 Z1744 114),(R (R Z5519 u32 32) u96 96),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z7147,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3375⟩,⟨⟨(R Z885 u20 20),(R (R Z4984 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,(R (R Z5644 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2623,Z7674,Z2623,Z2623⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),Z5048,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,(R Z5677 u100 100),Z1968,Z1968⟩,⟨Z2662,Z7828,Z2662,Z2662⟩⟩,⟨⟨Z295,Z4036,Z295,Z295⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5310,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2177,Z6043,Z2177,Z2177⟩,Z2857⟩,⟨⟨Z492,(R Z4508 u100 100),Z492,Z492⟩,⟨Z1459,(R (R Z5434 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2280,Z6888,Z2280,Z2280⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z664,(R Z4842 u100 100),Z664,Z664⟩,⟨(R Z1816 u100 100),Z5579,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7288,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5213,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2022 71),Z5723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u71 Z367 71),(R (R Z4262 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,Z6587,Z2214,Z2214⟩,(R Z2904 u64 64)⟩,⟨⟨Z546,Z4698,Z546,Z546⟩,⟨(R u62 Z1510 62),Z5462,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2323,Z6927,Z2323,Z2323⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z704 u94 94),Z4886,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1833,(R (R Z5601 u32 32) u96 96),Z1833,Z1833⟩,⟨(R u57 Z2518 57),Z7479,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R (R Z5238 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2072,Z5766,Z2072,Z2072⟩,Z2761⟩,⟨⟨(R u65 Z428 65),(R (R Z4370 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5365,Z1322,Z1322⟩,⟨Z2238,Z6732,Z2238,Z2238⟩,(R u57 Z2937 57)⟩,⟨⟨Z577,(R Z4772 u100 100),Z577,Z577⟩,⟨(R u65 Z1695 65),Z5500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),Z7059,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3321⟩,⟨⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,(R (R Z5622 u32 32) u96 96),Z1900,Z1900⟩,⟨(R u114 Z2602 114),Z7619,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z5829,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z2806 126)⟩,⟨⟨Z476,(R (R Z4442 u32 32) u96 96),Z476,Z476⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨Z2254,Z6813,Z2254,Z2254⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4810,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u114 Z1757 114),Z5538,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u127 Z2430 127),Z7156,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3415⟩,⟨⟨(R u84 Z892 84),(R (R Z4989 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,(R (R Z5650 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2635,Z7683,Z2635,Z2635⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),Z5054,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1973,(R Z5685 u100 100),Z1973,Z1973⟩,⟨Z2666,Z7838,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z318 71),(R Z4076 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5322,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z6095,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4548,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1472,(R (R Z5439 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2289 u100 100),Z6893,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z678 u46 46),Z4852,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1821,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1821,Z1821⟩,⟨Z2487,Z7300,Z2487,Z2487⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5219,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨Z386,Z4284,Z386,Z386⟩,⟨(R u121 Z1276 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6639,Z2222,Z2222⟩,Z2911⟩,⟨⟨(R u28 Z554 28),Z4712,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z4899,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1837,(R (R Z5606 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7557,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,(R (R Z5243 u32 32) u96 96),Z1078,Z1078⟩,⟨(R Z2079 u100 100),Z5783,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z2769 u125 125)⟩,⟨⟨Z440,Z4412,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5371,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,(R u57 Z2941 57)⟩,⟨⟨Z585,(R Z4787 u100 100),Z585,Z585⟩,⟨(R u65 Z1703 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z7064,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3351⟩,⟨⟨(R u65 Z847 65),(R Z4967 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,(R (R Z5628 u32 32) u96 96),Z1909,Z1909⟩,⟨(R (R u114 Z2611 114) u122 122),Z7623,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3644⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z2813 126)⟩,⟨⟨Z480,(R (R Z4454 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1390 u92 92),Z5401,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2258,Z6859,Z2258,Z2258⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z635,(R (R Z4827 u32 32) u96 96),Z635,Z635⟩,⟨Z1773,Z5544,Z1773,Z1773⟩,⟨(R u127 Z2439 127),Z7163,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3425⟩,⟨⟨(R u84 Z901 84),(R Z4999 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1948 u46 46),(R Z5660 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2644,Z7799,Z2644,Z2644⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5017,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1953,(R Z5667 u100 100),Z1953,Z1953⟩,⟨Z2652,Z7813,Z2652,Z2652⟩⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,⟨(R Z1128 u94 94),Z5294,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),Z5866,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z2826⟩,⟨⟨Z485,(R (R Z4464 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1398 28),Z5415,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2264,Z6874,Z2264,Z2264⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z651 u79 79),(R (R Z4833 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1802,Z5556,Z1802,Z1802⟩,⟨Z2459,Z7221,Z2459,Z2459⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),Z5204,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2010 71),(R Z5702 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2689 u20 20) u50 50)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4204 u32 32) u96 96),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u84 Z1227 84),Z5333,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2196,Z6335,Z2196,Z2196⟩,Z2885⟩,⟨⟨Z529,Z4594,Z529,Z529⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5447 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2294 u100 100),Z6898,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R Z3092 u64 64)⟩,⟨⟨Z691,Z4864,Z691,Z691⟩,⟨Z1826,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1826,Z1826⟩,⟨Z2498,Z7349,Z2498,Z2498⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u5 5),Z5230,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5750,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2744⟩,⟨⟨(R u1 Z405 1),Z4308,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R Z5356 u100 100),Z1288,Z1288⟩,⟨Z2228,Z6691,Z2228,Z2228⟩,(R Z2926 u128 128)⟩,⟨⟨(R u28 Z562 28),(R (R Z4738 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R Z2344 u125 125),Z7012,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u127 Z3257 127)⟩,⟨⟨Z802,Z4927,Z802,Z802⟩,⟨Z1871,(R (R Z5613 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u121 Z2551 121),Z7605,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3860,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1086,(R Z5255 u100 100),Z1086,Z1086⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z2780 62)⟩,⟨⟨Z460,(R (R Z4428 u32 32) u96 96),Z460,Z460⟩,⟨(R u28 Z1349 28),Z5380,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2247,Z6764,Z2247,Z2247⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z595 u92 92),Z4796,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1734,(R (R Z5516 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2402,Z7101,Z2402,Z2402⟩,Z3359⟩,⟨⟨(R u65 Z856 65),(R (R Z4981 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1922,(R (R Z5635 u32 32) u96 96),Z1922,Z1922⟩,⟨Z2619,Z7669,Z2619,Z2619⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z910 114),Z5034,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1962,(R Z5672 u100 100),Z1962,Z1962⟩,⟨Z2659,Z7823,Z2659,Z2659⟩⟩,⟨⟨Z292,Z4010,Z292,Z292⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5305,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2171,Z6029,Z2171,Z2171⟩,(R u127 Z2853 127)⟩,⟨⟨Z489,(R Z4478 u100 100),Z489,Z489⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R (R Z5431 u32 32) u96 96) u100 100),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2274,Z6885,Z2274,Z2274⟩,(R u121 Z3046 121)⟩,⟨⟨Z655,(R Z4838 u100 100),Z655,Z655⟩,⟨(R Z1813 u100 100),Z5564,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7273,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1012 84),(R Z5210 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),Z5714,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u114 Z2693 114)⟩,⟨⟨(R u71 Z364 71),Z4244,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5342 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6435,Z2210,Z2210⟩,(R Z2899 u64 64)⟩,⟨⟨Z543,Z4640,Z543,Z543⟩,⟨(R Z1499 u125 125),Z5457,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2318 u46 46),Z6923,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z701 u94 94),Z4880,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1830,(R (R Z5598 u32 32) u96 96),Z1830,Z1830⟩,⟨(R Z2505 u128 128),Z7428,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5235 u32 32) u96 96) u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2064,Z5757,Z2064,Z2064⟩,Z2755⟩,⟨⟨(R u65 Z422 65),Z4340,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),(R Z5361 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2235,Z6715,Z2235,Z2235⟩,(R u57 Z2933 57)⟩,⟨⟨Z573,Z4749,Z573,Z573⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),Z7041,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4940 u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5618 u32 32) u96 96),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u114 Z2592 114),Z7613,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨(R u121 Z2115 121),Z5819,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z2792 62)⟩,⟨⟨Z470,(R (R Z4436 u32 32) u96 96),Z470,Z470⟩,⟨Z1381,Z5390,Z1381,Z1381⟩,⟨Z2251,Z6810,Z2251,Z2251⟩,(R u121 Z2957 121)⟩,⟨⟨Z599,Z4803,Z599,Z599⟩,⟨(R u114 Z1746 114),(R Z5530 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u63 63),Z7148,(R (R (R Z2427 u15 15) u39 39) u63 63),(R (R (R Z2427 u15 15) u39 39) u63 63)⟩,Z3376⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z4986 u32 32) u96 96),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1927,(R (R Z5645 u32 32) u96 96),Z1927,Z1927⟩,⟨Z2629,Z7675,Z2629,Z2629⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),Z5049,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,(R Z5678 u100 100),Z1969,Z1969⟩,⟨Z2663,Z7833,Z2663,Z2663⟩⟩,⟨⟨Z296,Z4042,Z296,Z296⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5314 u32 32) u96 96),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2180,Z6081,Z2180,Z2180⟩,(R u127 Z2859 127)⟩,⟨⟨Z493,Z4540,Z493,Z493⟩,⟨Z1461,(R (R Z5435 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2281,Z6889,Z2281,Z2281⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z675 u46 46),(R Z4844 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1817,Z5581,Z1817,Z1817⟩,⟨Z2481,Z7295,Z2481,Z2481⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),Z5214,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2023 71),Z5729,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z368 71),(R (R Z4264 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6603,Z2217,Z2217⟩,Z2907⟩,⟨⟨(R u28 Z549 28),Z4700,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1518 62),Z5464,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2325,Z6928,Z2325,Z2325⟩,(R u62 Z3181 62)⟩,⟨⟨Z758,Z4887,Z758,Z758⟩,⟨Z1834,(R (R Z5603 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7495,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R (R Z5239 u32 32) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,Z2764⟩,⟨⟨(R u65 Z430 65),(R (R Z4372 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5366,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2239,Z6733,Z2239,Z2239⟩,(R u57 Z2938 57)⟩,⟨⟨Z579,Z4774,Z579,Z579⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),Z7060,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3326⟩,⟨⟨(R u65 Z840 65),(R (R Z4953 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R (R Z5623 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R u114 Z2607 114) u122 122),Z7620,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5268,Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z2807 126)⟩,⟨⟨Z477,(R (R Z4444 u32 32) u96 96),Z477,Z477⟩,⟨Z1387,Z5398,Z1387,Z1387⟩,⟨Z2255,Z6823,Z2255,Z2255⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4813 u32 32) u96 96),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u114 Z1758 114),Z5539,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2432,Z7158,Z2432,Z2432⟩,Z3418⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R Z4992 u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1934,(R Z5653 u100 100),Z1934,Z1934⟩,⟨Z2637,Z7783,Z2637,Z2637⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R Z5195 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,(R Z5690 u100 100),Z1974,Z1974⟩,⟨Z2671,Z7842,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4112,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),Z5324,(R (R (R Z1208 u8 8) u20 20) u32 32),(R (R (R Z1208 u8 8) u20 20) u32 32)⟩,⟨(R Z2187 u122 122),Z6151,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z2874 u87 87)⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4556,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1484,(R (R Z5440 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2290 u100 100),Z6894,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z679,Z4856,Z679,Z679⟩,⟨Z1822,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1822,Z1822⟩,⟨Z2489,Z7303,Z2489,Z2489⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z2042,Z5744,Z2042,Z2042⟩,Z2719⟩,⟨⟨Z387,Z4286,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5352 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z6653,Z2223,Z2223⟩,Z2914⟩,⟨⟨Z555,Z4716,Z555,Z555⟩,⟨(R u23 Z1564 23),Z5470,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),Z4901,(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨Z1838,(R (R Z5608 u32 32) u96 96),Z1838,Z1838⟩,⟨(R u121 Z2544 121),Z7562,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5244 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2080,Z5784,Z2080,Z2080⟩,(R Z2770 u125 125)⟩,⟨⟨Z452,Z4416,Z452,Z452⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,(R u57 Z2942 57)⟩,⟨⟨Z587,Z4790,Z587,Z587⟩,⟨(R u65 Z1704 65),(R (R Z5511 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z7070,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3352⟩,⟨⟨(R u65 Z849 65),Z4975,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R (R Z5629 u32 32) u96 96),Z1914,Z1914⟩,⟨(R (R u114 Z2612 114) u122 122),Z7637,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3645⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R Z1123 u94 94),Z5282,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z481,(R (R Z4456 u32 32) u96 96),Z481,Z481⟩,⟨(R Z1391 u92 92),Z5409,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2259,Z6861,Z2259,Z2259⟩,Z3018⟩,⟨⟨Z644,(R (R Z4828 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1787 u3 3) u39 39),Z5547,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u127 Z2441 127),Z7165,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3427⟩,⟨⟨(R u84 Z902 84),(R Z5000 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1949 u46 46),(R Z5661 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2645,Z7801,Z2645,Z2645⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨Z1955,(R Z5668 u100 100),Z1955,Z1955⟩,⟨Z2656,Z7818,Z2656,Z2656⟩⟩,⟨⟨Z289,(R (R Z3998 u32 32) u96 96),Z289,Z289⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5296,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R Z2162 u46 46),Z5869,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u23 Z2832 23)⟩,⟨⟨Z486,(R Z4472 u100 100),Z486,Z486⟩,⟨(R u28 Z1404 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,Z6876,Z2269,Z2269⟩,(R u57 Z3033 57)⟩,⟨⟨Z652,(R (R Z4834 u32 32) u96 96),Z652,Z652⟩,⟨Z1803,Z5557,Z1803,Z1803⟩,⟨Z2461,Z7232,Z2461,Z2461⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),Z5205,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2012 71),(R Z5703 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2690 u20 20) u50 50)⟩,⟨⟨(R u71 Z361 71),Z4212,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5338,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2198,Z6387,Z2198,Z2198⟩,Z2888⟩,⟨⟨Z535,Z4596,Z535,Z535⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5449 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z693,Z4866,Z693,Z693⟩,⟨Z1827,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1827,Z1827⟩,⟨(R Z2501 u128 128),Z7366,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,Z5231,Z1056,Z1056⟩,⟨(R (R Z2055 u8 8) u39 39),Z5753,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2746⟩,⟨⟨(R u65 Z415 65),(R (R Z4318 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1290 28),(R Z5358 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2230,Z6695,Z2230,Z2230⟩,(R Z2928 u128 128)⟩,⟨⟨(R u28 Z563 28),(R Z4739 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2345 u125 125),Z7017,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4932,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1879,(R (R Z5614 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u114 Z2587 114),Z7606,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3594⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3861,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1088,(R Z5256 u100 100),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z2781 62)⟩,⟨⟨Z461,(R (R Z4430 u32 32) u96 96),Z461,Z461⟩,⟨Z1358,Z5383,Z1358,Z1358⟩,⟨Z2248,Z6785,Z2248,Z2248⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z596 u92 92),Z4797,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1735 u50 50),(R (R Z5517 u32 32) u96 96),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2423 u15 15) u39 39),Z7112,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3372⟩,⟨⟨Z859,(R (R Z4982 u32 32) u96 96),Z859,Z859⟩,⟨Z1923,(R (R Z5636 u32 32) u96 96),Z1923,Z1923⟩,⟨Z2620,Z7671,Z2620,Z2620⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3719,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z917,Z5037,Z917,Z917⟩,⟨Z1963,(R Z5673 u100 100),Z1963,Z1963⟩,⟨Z2660,Z7825,Z2660,Z2660⟩⟩,⟨⟨Z293,Z4014,Z293,Z293⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5307,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2173,Z6031,Z2173,Z2173⟩,Z2854⟩,⟨⟨Z490,(R Z4486 u100 100),Z490,Z490⟩,⟨Z1447,(R (R Z5432 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2275,Z6886,Z2275,Z2275⟩,(R u121 Z3047 121)⟩,⟨⟨Z657,(R Z4839 u100 100),Z657,Z657⟩,⟨(R Z1814 u100 100),Z5567,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7274,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u84 Z1015 84),Z5211,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 Z365 71),Z4248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6473,Z2212,Z2212⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z544 u79 79),Z4644,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1507 62),Z5460,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2319 u46 46),Z6924,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z702 u94 94),Z4881,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1831,(R (R Z5599 u32 32) u96 96),Z1831,Z1831⟩,⟨(R Z2506 u128 128),Z7430,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u87 87),(R (R Z5236 u32 32) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2070,Z5759,Z2070,Z2070⟩,Z2757⟩,⟨⟨(R u65 Z424 65),Z4356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z5363,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z6716,Z2236,Z2236⟩,(R u57 Z2935 57)⟩,⟨⟨Z574,Z4768,Z574,Z574⟩,⟨(R u65 Z1692 65),Z5490,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2380 126),Z7049,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4947,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1898,(R (R Z5620 u32 32) u96 96),Z1898,Z1898⟩,⟨(R u114 Z2596 114),Z7614,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3611⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1102,Z5264,Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z5820,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z2800 126)⟩,⟨⟨Z472,(R (R Z4438 u32 32) u96 96),Z472,Z472⟩,⟨Z1384,Z5393,Z1384,Z1384⟩,⟨Z2252,Z6811,Z2252,Z2252⟩,(R u121 Z2961 121)⟩,⟨⟨Z609,Z4804,Z609,Z609⟩,⟨(R u114 Z1755 114),Z5532,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2428,Z7150,Z2428,Z2428⟩,Z3412⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z4987 u32 32) u96 96),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1928,(R (R Z5647 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2632,Z7676,Z2632,Z2632⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z5051,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1971,(R Z5680 u100 100),Z1971,Z1971⟩,⟨Z2664,Z7834,Z2664,Z2664⟩⟩,⟨⟨Z297,(R (R Z4070 u32 32) u96 96),Z297,Z297⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5318,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R Z2183 u122 122),Z6083,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u127 Z2862 127)⟩,⟨⟨Z503,Z4542,Z503,Z503⟩,⟨Z1469,(R (R Z5436 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2284,Z6890,Z2284,Z2284⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z676 u46 46),(R Z4846 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1819,Z5582,Z1819,Z1819⟩,⟨Z2484,Z7298,Z2484,Z2484⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5215,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2024,Z5730,Z2024,Z2024⟩,(R u114 Z2703 114)⟩,⟨⟨(R u71 Z369 71),(R Z4266 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6611,Z2219,Z2219⟩,Z2908⟩,⟨⟨Z551,Z4704,Z551,Z551⟩,⟨(R u62 Z1519 62),Z5465,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,(R u62 Z3192 62)⟩,⟨⟨Z771,Z4895,Z771,Z771⟩,⟨Z1835,(R (R Z5604 u32 32) u96 96),Z1835,Z1835⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7506,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5240 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z2077 u100 100),Z5780,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z431 65),Z4392,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5369,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2240,Z6736,Z2240,Z2240⟩,(R u57 Z2939 57)⟩,⟨⟨Z581,Z4780,Z581,Z581⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z7061,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3335⟩,⟨⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R (R Z5625 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R u114 Z2608 114) u122 122),Z7621,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5273,Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z478,(R (R Z4450 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1388 u92 92),Z5399,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z631,Z4822,Z631,Z631⟩,⟨(R Z1760 u100 100),Z5540,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2433 127),Z7159,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3422⟩,⟨⟨(R u114 Z897 114),(R Z4997 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1937,(R Z5655 u100 100),Z1937,Z1937⟩,⟨Z2638,Z7797,Z2638,Z2638⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R Z5196 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,(R Z5691 u100 100),Z1975,Z1975⟩,⟨Z2672,Z7844,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5325,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u122 122),Z6155,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2878⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4562,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1485,(R (R Z5441 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2291,Z6895,Z2291,Z2291⟩,Z3071⟩,⟨⟨Z680,Z4857,Z680,Z680⟩,⟨Z1823,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1823,Z1823⟩,⟨Z2491,Z7326,Z2491,Z2491⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1025 23),(R (R Z5222 u32 32) u96 96),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,Z2740⟩,⟨⟨(R u1 Z389 1),Z4288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5353 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6673,Z2224,Z2224⟩,Z2920⟩,⟨⟨(R u28 Z556 28),Z4724,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1576 u15 15) u32 32) u63 63),Z5471,(R (R (R Z1576 u15 15) u32 32) u63 63),(R (R (R Z1576 u15 15) u32 32) u63 63)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,(R u127 Z3254 127)⟩,⟨⟨Z795,Z4921,Z795,Z795⟩,⟨Z1839,(R (R Z5609 u32 32) u96 96),Z1839,Z1839⟩,⟨(R u121 Z2547 121),Z7572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R (R Z5245 u32 32) u96 96),Z1081,Z1081⟩,⟨(R Z2081 u100 100),Z5786,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2771 u125 125)⟩,⟨⟨Z453,(R (R (R Z4422 u32 32) u96 96) u100 100),Z453,Z453⟩,⟨(R u28 Z1343 28),Z5377,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,(R u57 Z2943 57)⟩,⟨⟨Z590,Z4792,Z590,Z590⟩,⟨Z1706,(R (R Z5512 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z7074,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3353⟩,⟨⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R (R Z5630 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2613,Z7654,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3881,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1124 u94 94),Z5283,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z482,(R (R Z4458 u32 32) u96 96),Z482,Z482⟩,⟨(R Z1392 u92 92),Z5410,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2260,Z6864,Z2260,Z2260⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z646 u79 79),(R (R Z4829 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5548,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u127 Z2444 127),Z7168,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3428⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5009,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1950 u46 46),(R Z5663 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2646,Z7804,Z2646,Z2646⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z908 114),Z5027,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1957,(R Z5669 u100 100),Z1957,Z1957⟩,⟨Z2657,Z7821,Z2657,Z2657⟩⟩,⟨⟨Z290,(R (R Z4000 u32 32) u96 96),Z290,Z290⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5303,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2164,Z5999,Z2164,Z2164⟩,(R u23 Z2838 23)⟩,⟨⟨Z487,(R Z4474 u100 100),Z487,Z487⟩,⟨(R u28 Z1410 28),Z5424,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2271,Z6879,Z2271,Z2271⟩,(R u57 Z3034 57)⟩,⟨⟨Z653,(R (R Z4835 u32 32) u96 96),Z653,Z653⟩,⟨Z1805,Z5559,Z1805,Z1805⟩,⟨Z2463,Z7265,Z2463,Z2463⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5206,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2013 71),(R Z5705 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2691 u20 20)⟩,⟨⟨(R u71 Z362 71),Z4240,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2200,Z6425,Z2200,Z2200⟩,Z2890⟩,⟨⟨(R Z540 u79 79),Z4616,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5451 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z696,Z4869,Z696,Z696⟩,⟨Z1828,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1828,Z1828⟩,⟨(R Z2503 u128 128),Z7384,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,Z5232,Z1058,Z1058⟩,⟨Z2058,Z5754,Z2058,Z2058⟩,Z2748⟩,⟨⟨(R u65 Z418 65),(R (R Z4320 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R Z5359 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2232,Z6699,Z2232,Z2232⟩,(R Z2929 u128 128)⟩,⟨⟨Z564,Z4746,Z564,Z564⟩,⟨(R u1 Z1666 1),Z5481,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2346 u125 125),Z7022,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z806 u79 79),Z4935,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5615 u32 32) u96 96),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u114 Z2589 114),Z7607,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3862,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1090,Z5258,Z1090,Z1090⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z2786 62)⟩,⟨⟨Z467,(R (R Z4432 u32 32) u96 96),Z467,Z467⟩,⟨Z1378,Z5387,Z1378,Z1378⟩,⟨Z2249,Z6786,Z2249,Z2249⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z597 u92 92),(R (R Z4800 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1743,(R (R Z5518 u32 32) u96 96),Z1743,Z1743⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),Z7146,(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,Z3373⟩,⟨⟨Z864,(R (R Z4983 u32 32) u96 96),Z864,Z864⟩,⟨Z1924,(R (R Z5643 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2621,Z7673,Z2621,Z2621⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z941 u3 3) u20 20),Z5040,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1966,(R Z5676 u100 100),Z1966,Z1966⟩,⟨Z2661,Z7827,Z2661,Z2661⟩⟩,⟨⟨Z294,Z4022,Z294,Z294⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5308,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2175,Z6041,Z2175,Z2175⟩,(R u127 Z2856 127)⟩,⟨⟨Z491,(R Z4494 u100 100),Z491,Z491⟩,⟨Z1450,(R (R Z5433 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2278,Z6887,Z2278,Z2278⟩,(R u121 Z3048 121)⟩,⟨⟨Z663,(R Z4840 u100 100),Z663,Z663⟩,⟨(R Z1815 u100 100),Z5570,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7283,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5212,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2021 71),Z5722,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u71 Z366 71),Z4254,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,Z6477,Z2213,Z2213⟩,(R Z2903 u64 64)⟩,⟨⟨(R Z545 u79 79),Z4668,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1509 62),Z5461,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u46 46),Z6925,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z703 u94 94),Z4885,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1832,(R (R Z5600 u32 32) u96 96),Z1832,Z1832⟩,⟨Z2507,Z7470,Z2507,Z2507⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u87 87),(R (R Z5237 u32 32) u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2071,Z5765,Z2071,Z2071⟩,Z2758⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5364,Z1313,Z1313⟩,⟨Z2237,Z6731,Z2237,Z2237⟩,(R u57 Z2936 57)⟩,⟨⟨Z576,(R (R Z4771 u32 32) u96 96),Z576,Z576⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2382 126),Z7056,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),Z4948,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z5621 u32 32) u96 96),Z1899,Z1899⟩,⟨(R u114 Z2598 114),Z7618,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3613⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3873,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1103,Z5265,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨Z473,(R (R Z4440 u32 32) u96 96),Z473,Z473⟩,⟨Z1385,Z5394,Z1385,Z1385⟩,⟨Z2253,Z6812,Z2253,Z2253⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4806,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1756,Z5533,Z1756,Z1756⟩,⟨Z2429,Z7154,Z2429,Z2429⟩,Z3413⟩,⟨⟨(R u84 Z891 84),(R (R Z4988 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1930,(R (R Z5648 u32 32) u96 96),Z1930,Z1930⟩,⟨Z2634,Z7677,Z2634,Z2634⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5052,Z958,Z958⟩,⟨Z1972,(R Z5684 u100 100),Z1972,Z1972⟩,⟨Z2665,Z7835,Z2665,Z2665⟩⟩,⟨⟨Z298,(R (R Z4072 u32 32) u96 96),Z298,Z298⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5320,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R Z2185 u122 122),Z6087,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u127 Z2865 127)⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4544,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1470,(R (R Z5438 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2287,Z6892,Z2287,Z2287⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z677 u46 46),(R Z4847 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1820,Z5584,Z1820,Z1820⟩,⟨Z2485,Z7299,Z2485,Z2485⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5218,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2030,Z5734,Z2030,Z2030⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u71 Z370 71),(R Z4268 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6615,Z2220,Z2220⟩,Z2910⟩,⟨⟨(R u28 Z552 28),Z4710,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1520 62),Z5466,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2330,Z6938,Z2330,Z2330⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),Z4896,(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1836,(R (R Z5605 u32 32) u96 96),Z1836,Z1836⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7548,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R Z5242 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z5781,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z2767 u125 125)⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),Z5370,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2241,Z6744,Z2241,Z2241⟩,(R u57 Z2940 57)⟩,⟨⟨Z583,(R (R Z4786 u32 32) u96 96),Z583,Z583⟩,⟨(R u65 Z1701 65),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z7063,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3337⟩,⟨⟨(R u65 Z845 65),(R (R Z4966 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,(R (R Z5627 u32 32) u96 96),Z1905,Z1905⟩,⟨(R (R u114 Z2610 114) u122 122),Z7622,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5274,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z5835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z2812 126)⟩,⟨⟨Z479,(R (R Z4452 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1389 u92 92),Z5400,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2257,Z6858,Z2257,Z2257⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z632,(R (R (R Z4826 u32 32) u96 96) u100 100),Z632,Z632⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R u127 Z2435 127),Z7161,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3424⟩,⟨⟨(R u114 Z899 114),(R Z4998 u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1945 u46 46),(R Z5656 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2640,Z7798,Z2640,Z2640⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),Z5197,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1976,(R Z5699 u100 100),Z1976,Z1976⟩,⟨Z2674,Z7849,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),Z4196,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),(R (R Z5327 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2189,Z6209,Z2189,Z2189⟩,Z2881⟩,⟨⟨Z522,Z4564,Z522,Z522⟩,⟨Z1487,(R Z5444 u100 100),Z1487,Z1487⟩,⟨(R Z2292 u100 100),Z6896,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u28 Z3080 28)⟩,⟨⟨Z683,Z4861,Z683,Z683⟩,⟨Z1824,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1824,Z1824⟩,⟨Z2493,Z7337,Z2493,Z2493⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5223 u100 100),Z1032,Z1032⟩,⟨Z2047,Z5747,Z2047,Z2047⟩,Z2741⟩,⟨⟨(R u1 Z392 1),Z4302,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5354 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6675,Z2225,Z2225⟩,Z2923⟩,⟨⟨(R u28 Z558 28),Z4734,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u127 Z1592 127),Z5473,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2339,Z6975,Z2339,Z2339⟩,(R u127 Z3255 127)⟩,⟨⟨Z797,(R (R Z4924 u32 32) u96 96),Z797,Z797⟩,⟨Z1843,(R (R Z5610 u32 32) u96 96),Z1843,Z1843⟩,⟨(R u121 Z2548 121),Z7582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1082,(R Z5248 u100 100),Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z5791,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2772⟩,⟨⟨Z456,(R (R (R Z4424 u32 32) u96 96) u100 100),Z456,Z456⟩,⟨(R u28 Z1346 28),Z5378,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z593 u92 92),Z4794,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1712,(R (R Z5513 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2396,Z7075,Z2396,Z2396⟩,Z3355⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,(R (R Z5633 u32 32) u96 96),Z1920,Z1920⟩,⟨Z2616,Z7661,Z2616,Z2616⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z3976,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1126 u94 94),Z5289,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),Z5863,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z2818 126)⟩,⟨⟨Z483,(R (R Z4460 u32 32) u96 96),Z483,Z483⟩,⟨Z1393,Z5412,Z1393,Z1393⟩,⟨Z2261,Z6865,Z2261,Z2261⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z647 u79 79),(R (R Z4830 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5549,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2449 u79 79),Z7197,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3430⟩,⟨⟨(R u84 Z904 84),Z5010,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,(R Z5664 u100 100),Z1951,Z1951⟩,⟨Z2649,Z7808,Z2649,Z2649⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33633 ok33633)
