import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s29697 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7453250308979743342630) (lf 286725)) (node (lf 125906229502117) (lf 8855355982071061905448) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 8855392020763685584954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1130512369932877872) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 24740957888517) (lf 112159246352438) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351106279510458404) (lf 9371900847131911159852) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898670284) (lf 9371954907919625748556) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175177937) (lf 7305631303900850290696) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161207443) (lf 1117015862219309152) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 8412634130898297126964) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454570708) (lf 1144042956669141082) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1026906483659063324) (lf 2080595991) (lf 2080595991)) (node (lf 12953452704) (lf 1035933474257109046) (lf 12953452704) (lf 12953452704)) (node (lf 7181475939) (lf 138000118136852) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 6051252714582900473878) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 7453367404769078444074) (lf 1597579)) (node (lf 783718705347707014) (lf 8634085125178692206632) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 7896161332227578953792) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 1130517869235929162) (lf 16175177933) (lf 16175177933))) (node (node (lf 253969) (lf 128652189450294) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 8486529189186280128556) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1053958868151517268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 117658348609670) (lf 9150341751067296202780) (lf 117658348609670) (lf 117658348609670)) (node (lf 7986405399) (lf 8265105214304626065460) (lf 7986405399) (lf 7986405399)) (node (lf 745549) (lf 9150666047623862812768) (lf 745549) (lf 745549)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 6509830173) (lf 774711498508697640) (lf 6509830173) (lf 6509830173)) (node (lf 6778560579) (lf 1008922871206674486) (lf 6778560579) (lf 6778560579)) (node (lf 195719848296484) (lf 1130514567211335702) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490135) (lf 7231916392896497319958) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 954855489039663144) (lf 8191327260602071187536) (lf 11074117765)) (node (lf 11342766245) (lf 8633886968994110799916) (lf 11342766245) (lf 11342766245)) (node (lf 7449747535) (lf 1144019866924826688) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 675614712372822024) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 112159514902604) (lf 1433735) (lf 1433735)) (node (lf 1958063) (lf 963869282075590708) (lf 1958063) (lf 1958063)) (node (lf 135804250415255) (lf 8855491114249139077204) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 8633886960198017777692) (lf 32437673631771) (lf 32437673631771)) (node (lf 991285) (lf 8634085131775761973300) (lf 991285) (lf 991285)) (node (lf 69825364451415) (lf 1130488177992351752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 882793492458504212) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 8633886966795087544360) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 125351037190198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012120989734) (lf 1130494776672829472) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539301) (lf 6051252716781923729434) (lf 3539301) (lf 3539301)))) (node (node (node (lf 756683911430455428) (lf 1144008871808172039) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267570048622602) (lf 837764094731173932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 9150539935839179931724) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 6051207670890045292552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 8855274923874838855732) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901719) (lf 1026943867054456922) (lf 8120901719) (lf 8120901719)) (node (lf 16712130777) (lf 8191327221019652587528) (lf 16712130777) (lf 16712130777))) (node (node (lf 837756402512576650) (lf 8633913981795782049820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953542815) (lf 9150666023434607001652) (lf 12953542815) (lf 12953542815)) (node (lf 1144037465621446814) (lf 137998104690700) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309873) (lf 972885277557686292) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 1144006672784998440) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352519) (lf 1144039658134208566) (lf 5973352519) (lf 5973352519)) (node (lf 16175128745) (lf 1130511269750145062) (lf 16175128745) (lf 16175128745)) (node (lf 3375473) (lf 6494001601647080685604) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8191147093527231856678) (lf 548899)) (node (lf 8412526040113757855906) (lf 8412670153098246389800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129206509478091) (lf 1053944574500356154) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 1130525564072607792) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 117656804573238) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8486466138791496826924) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 9372062994310682837068) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 6125057697579801018376) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3557007381) (lf 1080989263955099748) (lf 3557007381) (lf 3557007381)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 6376087635) (lf 8486529217773582450784) (lf 6376087635) (lf 6376087635)) (node (lf 3252619) (lf 7674521151578461880332) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 1144000075715526684) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1144019866924613686) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 138003608223764) (lf 15772459235) (lf 15772459235)) (node (lf 3408201) (lf 7453205264187376533526) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 85771235835932) (lf 7674728336952530599984) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8855473075661373751336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8634031095177303195712) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1130525566220091472) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 139647305891894) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8634112148975479734316) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497220) (lf 8412724220483030745172) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371))) (node (node (lf 2214780937) (lf 8486276978811053899804) (lf 2214780937) (lf 2214780937)) (node (lf 8120623157) (lf 8855401024664405458996) (lf 8120623157) (lf 8120623157)) (node (lf 794653) (lf 9150621013826612281444) (lf 794653) (lf 794653)) (node (lf 3326223) (lf 882787994900283412) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954589) (lf 8633850937998068514856) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778691653) (lf 1080980466318344246) (lf 6778691653) (lf 6778691653)) (node (lf 15906676901) (lf 1130491477735243802) (lf 15906676901) (lf 15906676901)) (node (lf 3277151) (lf 7674728322658879438870) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1035920282332479528) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 864785690750533676) (lf 11879653541) (lf 11879653541)) (node (lf 6375989319) (lf 8634103152771341254720) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 747672307484491784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695919) (lf 116557561413716) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 1035926877187260468) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 8781532959386884407304) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 864776894657511452) (lf 50031738740763) (lf 50031738740763)) (node (lf 991273) (lf 8486529193584326639668) (lf 991273) (lf 991273)) (node (lf 105785658228184424664121374) (lf 1130494775062216712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 909817289648668692) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 837761893560401960) (lf 11476967587) (lf 11476967587)) (node (lf 6912925767) (lf 136347495645238) (lf 6912925767) (lf 6912925767)) (node (lf 16040911015) (lf 1130517866417356832) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 7453223280784909303834) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 864790093561856052) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 7822284272944942678060) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 1008918473160212556) (lf 6510223437) (lf 6510223437)) (node (lf 9372022478413690945710) (lf 7231799291609604079624) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940557) (lf 125353654517850) (lf 14026940557) (lf 14026940557)) (node (lf 106114751733905) (lf 7896071253637961613364) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901717) (lf 1117015860944044122) (lf 8120901717) (lf 8120901717)) (node (lf 2056379) (lf 720652908340871180) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 864776896402423836) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114292399) (lf 954865381221548086) (lf 17114292399) (lf 17114292399)) (node (lf 1843297) (lf 1130493675819008012) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 972888576092618772) (lf 3522869) (lf 3522869))) (node (node (lf 95119098552483) (lf 8855274917277769089064) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436383241) (lf 1144040757645852726) (lf 5436383241) (lf 5436383241)) (node (lf 16711983273) (lf 1130522264866586662) (lf 16711983273) (lf 16711983273)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7969876236634862157862) (lf 1204357)) (node (lf 8412526040113757855876) (lf 8486466136592473571368) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053955576194228362) (lf 8855464078357723643962) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9224444023324234301610) (lf 1130517868833275972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 123154362794038) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 1053936877918961708) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 7453223270889304653832) (lf 679987) (lf 679987))) (node (node (lf 3691175955) (lf 1080990361923141643) (lf 3691175955) (lf 3691175955)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 9371972933313251541088) (lf 6107521051) (lf 6107521051)) (node (lf 3416479) (lf 6272613637970259607564) (lf 3416479) (lf 3416479))) (node (node (lf 1302683) (lf 8634103132980131954716) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 1008918473160097846) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130491477466808342) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7453223278585886048278) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1053928084040663068) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 22542605918217) (lf 9372026945722454507560) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 8265105220901695832128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 630578715964833800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 954868683179196480) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8855491092258906521644) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 7231916385199915925512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 729111) (lf 7084360458003596869660) (lf 729111) (lf 729111)) (node (lf 450601) (lf 1026919677798596660) (lf 450601) (lf 450601)) (node (lf 12839366270349736509468) (lf 8855491124144743727206) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162395) (lf 972859988789870612) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454621) (lf 810740295527727144) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 1008923970718318646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130500273828397082) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 7969885235038023893014) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 1080956278606266408) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 94564040228908) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 9371999937318829768768) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 891787497707831304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731789) (lf 1080980467862077524) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 1144013269854765108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1080981565830021206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 8191246156226359771144) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897410068490) (lf 85767947206684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627285393434) (lf 9371972909123995729972) (lf 172627285393434) (lf 172627285393434)) (node (lf 140202833862871) (lf 1130512367248523272) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309867) (lf 909820588183601172) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 963862685005824040) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 1053965465221333046) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 1130496975964553252) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 7453250302382673575962) (lf 3441003) (lf 3441003)))) (node (node (node (lf 614411) (lf 98965106933812) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 8633995055385167888428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901350691461298487312) (lf 1080976068271882316) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 202317723713584) (lf 7969669054559328321544) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879587985) (lf 131950724382810) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320616) (lf 8486367063997741006900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794713) (lf 1117018059967332442) (lf 794713) (lf 794713)) (node (lf 2089087) (lf 792710503452540940) (lf 2089087) (lf 2089087))) (node (node (lf 10738704538) (lf 918820091930968092) (lf 10738704538) (lf 10738704538)) (node (lf 139650863153310) (lf 1116994970222805046) (lf 139650863153310) (lf 139650863153310)) (node (lf 123710025179297) (lf 1130512367516958732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 999917870841004052) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 8633941009990616088616) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477224662940811272) (lf 1117024657037197366) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 136354878750888) (lf 1130511270018580522) (lf 136354878750888) (lf 136354878750888)) (node (lf 3424627) (lf 7674638258362913259556) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 810733703893778460) (lf 8191246172719034187814) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1080956277062582312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 9371981919621785370682) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726117) (lf 1130517868967493702) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046280383705464964) (lf 126452897726518) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 8412724198492798189612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 6494001586253917896712) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 1117024658043895920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16376045746) (lf 8855392017465150701620) (lf 16376045746) (lf 16376045746)) (node (lf 50033349713947) (lf 9371981940512506298464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 1826975) (lf 8855491083462813499420) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 1117004865827602486) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7674593214670058078230) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 92368036872232) (lf 8191291226307494019142) (lf 4630814725)) (node (lf 3288670245) (lf 7896017206044386557996) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1035933474257322048) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 7231754255613330292744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 954875280248963148) (lf 1302667) (lf 1302667)) (node (lf 1433771) (lf 837768490630168628) (lf 1433771) (lf 1433771)) (node (lf 103367511432038939215052822) (lf 9371972926716181774420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007221) (lf 7969786148149640167432) (lf 2007221) (lf 2007221))) (node (node (lf 270345) (lf 810733700873879580) (lf 270345) (lf 270345)) (node (lf 532533) (lf 1116991671688183860) (lf 532533) (lf 532533)) (node (lf 53332690034719) (lf 1130480481410842632) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 765696601867108372) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453079196) (lf 7896017203845363302440) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 1080981565829988406) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1130517866014703642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 7969930271034297679894) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2751602697) (lf 94567328858156) (lf 2751602697) (lf 2751602697)) (node (lf 58827831894059) (lf 1053936877918666796) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 8412670172889455689804) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 999873890375335944) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473609) (lf 1008923973335646294) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8264979113515059462196) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401685) (lf 8486529212276024311894) (lf 5973401685) (lf 5973401685)) (node (lf 17114783959) (lf 8781559980984648679432) (lf 17114783959) (lf 17114783959))) (node (node (lf 6862900449933387776138) (lf 1080949679992520732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824091) (lf 9371981916323250487348) (lf 12550824091) (lf 12550824091)) (node (lf 140202699579599) (lf 1130522262853320712) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178801) (lf 1071953475719790612) (lf 3178801) (lf 3178801))) (node (node (lf 8338730055520019054755) (lf 1035920280117493800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1035953265466703926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128805) (lf 1130525563267301412) (lf 16175128805) (lf 16175128805)) (node (lf 3244399) (lf 7453223284083444187168) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1663115) (lf 1116991671687872519) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 8486511192379956658252) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 6493947543058389352456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812111379) (lf 1026943869403299936) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827363070096) (lf 7822338320538517733428) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136903762043093) (lf 1117019159478976602) (lf 136903762043093) (lf 136903762043093)) (node (lf 210015244632158) (lf 936825693675880460) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1302559) (lf 8265096193911231774748) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 963875879145439286) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 1130534357749841932) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522881) (lf 7231817313704694988822) (lf 3522881) (lf 3522881))) (node (node (lf 125905692598437) (lf 918826689000734760) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130522265135022122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 7969885242734605287460) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 7674611237864660615206) (lf 286727)) (node (lf 125905692565637) (lf 7896161319033439420456) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 9371900854828492554298) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407546245323) (lf 1130514568956166192) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42333143932933) (lf 112159514787894) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351104630041640972) (lf 963864884297777196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 8486529206778466173004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175177905) (lf 7453205256490795139080) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013756563) (lf 1144037459715145824) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8486421107193269551156) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 1117024657037197402) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195139) (lf 5903633720499123699724) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1035913683048022044) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1053947873035026486) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 138000520839188) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 6272613643467817746454) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 7674755355251759988778) (lf 1335443)) (node (lf 8486285992611741450374) (lf 8855446054063609479208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 954868680159297600) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 1130522267282505802) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 131950455947318) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 8634103141776224976940) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1080980466318393428) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 7969741112153366380552) (lf 2023603) (lf 2023603))) (node (node (lf 2214780949) (lf 774704901438930972) (lf 2214780949) (lf 2214780949)) (node (lf 4362526773) (lf 8412679166894570913844) (lf 4362526773) (lf 4362526773)) (node (lf 745501) (lf 9372026976508780085344) (lf 745501) (lf 745501)) (node (lf 3244303) (lf 693636807732150292) (lf 3244303) (lf 3244303))) (node (node (lf 6510092321) (lf 7822194198753371848744) (lf 6510092321) (lf 6510092321)) (node (lf 55531042021443) (lf 1026937269984591926) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789605) (lf 1130517865746268182) (lf 15369789605) (lf 15369789605)) (node (lf 3473755) (lf 7674638250666331865110) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 963862688294420520) (lf 8781650092559614853200) (lf 13221601413)) (node (lf 11879653543) (lf 8855247897879028072492) (lf 11879653543) (lf 11879653543)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567638062) (lf 693629111150739464) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695879) (lf 1035940071326973963) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 98962086740020) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 9150639019429028773972) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 7674728314962298044424) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 8855247889082935050268) (lf 50029859676187) (lf 50029859676187)) (node (lf 532521) (lf 8855446060660679245876) (lf 532521) (lf 532521)) (node (lf 69825364451359) (lf 1103469878763061256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 909815090625380372) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8855247895680004816936) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 126450683035702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 1130496975696117792) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 6125039693076896153626) (lf 3359079) (lf 3359079)))) (node (node (node (lf 92368171745412) (lf 1144008872681259052) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 8412553061706957799468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 9371900864724097204300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 6124994647185017716744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 1144031962157006934) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 9150422829054728552500) (lf 106114751766673) (lf 106114751766673)) (node (lf 729175) (lf 1035951066443415642) (lf 729175) (lf 729175)) (node (lf 136905708437720) (lf 8781623031379431981064) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1286173) (lf 8855274910680699322396) (lf 1286173) (lf 1286173)) (node (lf 17114341563) (lf 9372026952319524274228) (lf 17114341563) (lf 17114341563)) (node (lf 1144037465621381278) (lf 1130485979237498892) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326257) (lf 936857579513495572) (lf 3326257) (lf 3326257))) (node (node (lf 55528894341157) (lf 837761895707918376) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 1053968763756265526) (lf 5436399625) (lf 5436399625)) (node (lf 16711999657) (lf 1130512369261789222) (lf 16711999657) (lf 16711999657)) (node (lf 3408241) (lf 7231871364596804927524) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 8781442903887011250214) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 8634031081983163662376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129206375243971) (lf 8412724206189379584058) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 1130534360165761072) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 117657073008694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1008900880974168108) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 963886874530332756) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 1053968763756265479) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 6376087627) (lf 8634103170363527299168) (lf 6376087627) (lf 6376087627)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391))) (node (node (lf 1319071) (lf 8634085118581622439964) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 954875276826345526) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 138004682096660) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 7674566193072293806102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 7674737344151785357360) (lf 872488965)) (node (lf 1384489) (lf 8855491090059883266088) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 9150539929242110165056) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1130534362313244752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 647215) (lf 102263910252602) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8855473077860397006892) (lf 7449468971) (lf 7449468971)) (node (lf 134154915848388) (lf 8486511196778003169364) (lf 134154915848388) (lf 134154915848388)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795))) (node (node (lf 270359) (lf 8855211860285916020764) (lf 270359) (lf 270359)) (node (lf 4362526761) (lf 9150548929844295155764) (lf 4362526761) (lf 4362526761)) (node (lf 696397) (lf 9371981942711529554020) (lf 696397) (lf 696397)) (node (lf 3227925) (lf 891795194289242132) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 8855211866882985787432) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778560517) (lf 1117009263874179126) (lf 6778560517) (lf 6778560517)) (node (lf 15369543845) (lf 1130493676758532122) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 7969876227838769135638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1035920280117379083) (lf 319495) (lf 319495)) (node (lf 11342749833) (lf 918828887084285996) (lf 11342749833) (lf 11342749833)) (node (lf 7449731143) (lf 9371972915721065496640) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 765686706262409224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581133446) (lf 1008922873824018516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 1053941275965177908) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 9372062998708729348180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7453376393276635529224) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 918820090991263772) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 8634103146174271488052) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1130496974085505032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 972867685371379732) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 864783491727278120) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 139646433181750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 1130525562998865952) (lf 16577781959) (lf 16577781959)) (node (lf 3506535) (lf 7453232287984164061210) (lf 3506535) (lf 3506535)))) (node (node (node (lf 106507) (lf 954862086109429812) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 8265006130714777223212) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965261) (lf 1026932871938129996) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 126450683035659) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607913) (lf 864790090541957172) (lf 132504104607913) (lf 132504104607913)) (node (lf 729173) (lf 1144037459110920282) (lf 729173) (lf 729173)) (node (lf 2056429) (lf 738667307118788620) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114292383) (lf 1008908577555300406) (lf 17114292383) (lf 17114292383)) (node (lf 53332689952801) (lf 1130494775330652172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 999910174259494932) (lf 3359035) (lf 3359035))) (node (node (lf 99517145063587) (lf 9371783751342576058408) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973254153) (lf 1080992560946430006) (lf 5973254153) (lf 5973254153)) (node (lf 16712081577) (lf 1130525563401519142) (lf 16712081577) (lf 16712081577)) (node (lf 3506545) (lf 7453250307880231714852) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335429) (lf 9328869383) (lf 8191237165519779430438) (lf 1335429)) (node (lf 1368103) (lf 1008898681950912552) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 9150611983537613340730) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224435015574619766954) (lf 1130525565414785092) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112711552966797) (lf 123154631229494) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1080958476085837868) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8634040113371674230868) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 7674584199774221926408) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3691241495) (lf 1117019159478976523) (lf 3691241495) (lf 3691241495)) (node (lf 3557072917) (lf 8412670159695316156468) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 8634112177562782056544) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 7453205258689818394636) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 8634112140179386712092) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1026932871938015286) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 8191093041535610290198) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 3288670247) (lf 810742494550982700) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697804) (lf 8634040102376557953088) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856929871) (lf 5534653800828964536328) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 105562176700480) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 9371999926323713490988) (lf 1450159) (lf 1450159)) (node (lf 103367511432038939215151174) (lf 9371954912317672259668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 7305703361494888349704) (lf 2040053) (lf 2040053))) (node (node (lf 270357) (lf 7527082315773431414812) (lf 270357) (lf 270357)) (node (lf 8120623145) (lf 1035926877187555380) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 9371999958209550696550) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 1071939182068416532) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 7084360464600666636328) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1026938369496236086) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 1130511268944838682) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490145) (lf 8191246163922941165590) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 1008900880973873196) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966989007) (lf 7896161338824648720460) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 909801896485748744) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 7084387492795500675124) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061472918) (lf 1117010363385856086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 7674755336560062316552) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1008892084880850972) (lf 87421711769747) (lf 87421711769747)) (node (lf 172627285327898) (lf 8634112153373526245428) (lf 172627285327898) (lf 172627285327898)) (node (lf 123710025162911) (lf 1103492968507588616) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391789) (lf 972870983906312212) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 92365016973352) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1080987063388209206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 1130500274499485732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 7453277323980437848090) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155211) (lf 1035926877187244043) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 7896161321232462676012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 1117004865827717196) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 8191029983444245594120) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027071633) (lf 136348502523994) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 8633941016587685855284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120967257) (lf 1144039658134208602) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640414) (lf 882782497342128140) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87971467575436) (lf 8265060165114212745244) (lf 87971467575436) (lf 87971467575436)) (node (lf 1144019870952046750) (lf 1144016568389681206) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 123710025113761) (lf 1130514566540247052) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 8855301938875533361192) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229060987322376) (lf 1144046255204073526) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 136355549855912) (lf 1130512369530224682) (lf 136355549855912) (lf 136355549855912)) (node (lf 3506547) (lf 7305793448880598712356) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597575) (lf 810733704162213916) (lf 7969903258232626429990) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1116985074618417192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 9371999934020294885434) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 1130522267014070342) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 126450682740747) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 8486511174787770613804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 963886882651390098) (lf 1008922871206723668) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007219) (lf 7231871349203642138632) (lf 2007219) (lf 2007219))) (node (node (lf 86871553228934) (lf 6641584557038233780252) (lf 86871553228934) (lf 86871553228934)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 12765570287405265141786) (lf 8855491120846208843872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244301) (lf 7674593209172499939340) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 9150638988642703196188) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1144026463994478646) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 1130511268676403222) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359063) (lf 7231889371298733047830) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 92368305307688) (lf 8781587036667273412678) (lf 9463472261)) (node (lf 2751766537) (lf 810742496966901804) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 1053947873035239488) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 7305541231908302716936) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 954875280517398604) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 864790088797044788) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 8634112170965712289876) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8191147077034557440008) (lf 2023543) (lf 2023543))) (node (node (lf 729121) (lf 8264952078723155656732) (lf 729121) (lf 729121)) (node (lf 8120705077) (lf 1144013269855060020) (lf 8120705077) (lf 8120705077)) (node (lf 53332690001999) (lf 137997836255240) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 909811792090447892) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 810740297943646248) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 1117010363385823286) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 1130522264061280282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 8191291199919214952470) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335881) (lf 1035922479140667403) (lf 335881) (lf 335881)) (node (lf 58827831861283) (lf 1080958476085542956) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 1071931485487005704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957257) (lf 1026938371845161046) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783081) (lf 8412553066105004310580) (lf 106114751783081) (lf 106114751783081)) (node (lf 5973401685) (lf 8634112172065223917654) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 7969930263337716285448) (lf 16577781975) (lf 16577781975))) (node (node (lf 711654513434574986) (lf 1116978477548355612) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12550758555) (lf 8855491096656953032756) (lf 12550758555) (lf 12550758555)) (node (lf 140202699579551) (lf 1130525561388253192) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211569) (lf 891820483057057812) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 1053934678895411240) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 1053967664244621366) (lf 5436399685) (lf 5436399685)) (node (lf 16711999717) (lf 1130534359360454692) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 7453232291282698944544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 1116991672695062580) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 8634085144969901506636) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 7453178234893030866952) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 7896125296833490157620) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1144040757645852762) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783983) (lf 972854491231715340) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214846491) (lf 8486457122796149047324) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 105559156588598) (lf 4362477601) (lf 4362477601)) (node (lf 123709957996704) (lf 137998775795732) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 8265060171711282511912) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 8633941019886220738618) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 1130525563669954602) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424633) (lf 7674755351953225105444) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 7453277330577507614758) (lf 286731)) (node (lf 125906229436549) (lf 954855486019764264) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 1008908577555562554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 1130517867491098672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217805837) (lf 116557292929078) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8265105209906579554348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080978823360118928) (lf 9371972922318135263308) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057660081) (lf 7674566185375712411656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 1035953267681312868) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 8633995059783214399540) (lf 12550840499) (lf 12550840499)) (node (lf 136354476007638) (lf 1144046255204073562) (lf 136354476007638) (lf 136354476007638)) (node (lf 3219847) (lf 7231799293808627335180) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 1053928081825939484) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1080969471201902646) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 134703730999316) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7231844335302459260950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 7969903260431649685546) (lf 1597587)) (node (lf 1035920284480454790) (lf 9150593959243499175976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1130525565817438282) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 136348502523958) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 1117009263874228308) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056419) (lf 8191102041038283653128) (lf 2056419) (lf 2056419))) (node (node (lf 1543675913) (lf 7895981168451274506268) (lf 1543675913) (lf 1543675913)) (node (lf 3691421737) (lf 8486466143189543338036) (lf 3691421737) (lf 3691421737)) (node (lf 794709) (lf 9372063005305799114848) (lf 794709) (lf 794709)) (node (lf 3260687) (lf 720658405899026452) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 8412490009113151242280) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5704884293) (lf 1035944469373550646) (lf 5704884293) (lf 5704884293)) (node (lf 125909316706469) (lf 1130525562327777302) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178845) (lf 7305793441184017317910) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221798021) (lf 1008898684568207400) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 9150395803058917769260) (lf 11342766217) (lf 11342766217)) (node (lf 6375989323) (lf 8634085138372831739968) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 720650709317615624) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 1008905279020384308) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 9371999948313946046548) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7969876220142187741192) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437539397651) (lf 9150395794262824747036) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120705065) (lf 9150593965840568942644) (lf 8120705065) (lf 8120705065)) (node (lf 69825364418639) (lf 1130491476527284232) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 936836688792256532) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 9150395800859894513704) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 128649974726710) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007335) (lf 1130500274231050272) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 6272613645666841002010) (lf 3408231) (lf 3408231)))) (node (node (node (lf 92368641532038) (lf 98965106638900) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082665643) (lf 8486340038001930223660) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 963882476483821644) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 6272568599774962565128) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715085) (lf 123154362794074) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 7527136372163099492404) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 1053965465221333082) (lf 8120901719) (lf 8120901719)) (node (lf 2089211) (lf 675616911396077580) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 7527136358968959959068) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341551) (lf 9372062981116543303732) (lf 17114341551) (lf 17114341551)) (node (lf 9371954918370892693662) (lf 1130488178260787212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391797) (lf 972886377069330452) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 8264979106917989695528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270537) (lf 1080990361923141686) (lf 5973270537) (lf 5973270537)) (node (lf 16712081637) (lf 1130514568285077542) (lf 16712081637) (lf 16712081637)) (node (lf 3441009) (lf 7453232293481722200100) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 7305793449980110340134) (lf 1106053)) (node (lf 8412526037914533249156) (lf 8855392010868080934952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 927853687049044106) (lf 8855446063959214129210) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023324234498250) (lf 1130512371275055172) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479126669) (lf 9060433974) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 1026915279752085548) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 8265105231896812109908) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7231862342004387381256) (lf 974899) (lf 974899))) (node (node (lf 5704687637) (lf 1053968763756265483) (lf 5704687637) (lf 5704687637)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 6376087579) (lf 8855464099248444571744) (lf 6376087579) (lf 6376087579)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 963882476215304246) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 7969714098252183502870) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 7674755358550294872112) (lf 2483101701)) (node (lf 26940786663461) (lf 9150638995239772962856) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 9371900858127027437632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1130525566756962392) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1008908580441292858) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150620983040286703660) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8634085149367948017748) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7453250292487068925960) (lf 1859763) (lf 1859763))) (node (node (lf 188425) (lf 810733698457960476) (lf 188425) (lf 188425)) (node (lf 532535) (lf 9371909858729212428340) (lf 532535) (lf 532535)) (node (lf 696349) (lf 9150639028225121796196) (lf 696349) (lf 696349)) (node (lf 3227927) (lf 909809593067159572) (lf 3227927) (lf 3227927))) (node (node (lf 106113677893777) (lf 9150359772062875484200) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 1144030862041055286) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1130494776270176282) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 8191237156723686408214) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1053934680841994280) (lf 581639) (lf 581639)) (node (lf 11879653513) (lf 954857684640120876) (lf 11879653513) (lf 11879653513)) (node (lf 7449862223) (lf 8634112159970596012096) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 792708304429285384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1080962874132054068) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8191327264458147414166) (lf 1008923970718351446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7674737322161552801800) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 954848888547098652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 8855464075059188760628) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658223678075989245982) (lf 1130500272620437512) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 909818389160312852) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 918826688061030440) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 1026943867054456886) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 1130534359092019232) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 7674593216869081333786) (lf 3359083) (lf 3359083)))) (node (node (node (lf 221195) (lf 963869285364187188) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 7822338316140471222316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 1035940071327088716) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7453160220494521352200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 128649974726663) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 8265006135112823734324) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 1035953265466703962) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 747674506507747340) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397517) (lf 9150449837458353291292) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565599940766) (lf 1035930175722176566) (lf 105565599940766) (lf 105565599940766)) (node (lf 12986944728738332016672) (lf 1130496974353940492) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391803) (lf 972891874627551252) (lf 3391803) (lf 3391803))) (node (node (lf 125905424130211) (lf 864783493472190504) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973352457) (lf 1117021358502264886) (lf 5973352457) (lf 5973352457)) (node (lf 136355549855972) (lf 1130534359494672422) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359091) (lf 7674611236765148987428) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 126452897726475) (lf 7674737338654227218470) (lf 1597573)) (node (lf 56628540153895) (lf 1035920280117788712) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 8634112156672061128762) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444022773874507946) (lf 1130534361507938372) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 6346382602072256233604) (lf 125353386082358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1116987273641672748) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8855401042256591503444) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 7969732104954111623176) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 1144040757645852683) (lf 5838725143) (lf 5838725143)) (node (lf 1387137825643986964) (lf 8486457135990288580660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909905947) (lf 8855473106447699329120) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))) (node (node (lf 1302679) (lf 8855473069064303984668) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 1053954470104891446) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 1130494776001740822) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 6494001593950499291158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 7969930296323065118788) (lf 2483200005)) (node (lf 26940786663433) (lf 6862999537914772619308) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062962225558880396) (lf 1008911876090445888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574823) (lf 6124949611188743929864) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 1035933474257109003) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 9150666019036560490540) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 8634103163766457532500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 7453277314084833198088) (lf 2007269) (lf 2007269))) (node (node (lf 172041) (lf 7822230220953321111580) (lf 172041) (lf 172041)) (node (lf 991287) (lf 1053941275965472820) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 9372026979807314968678) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 738675003700232212) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745649808) (lf 7527082322370501181480) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 1035945568885194806) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 1130512368456482842) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 94564040146951) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 1026915279751790636) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040730831) (lf 954875277229064268) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 936823494652624904) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 117656804606038) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 7527109350565335220276) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1144031961552732246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 7969903241739952013320) (lf 16712130775) (lf 16712130775))) (node (node (lf 102815008792731) (lf 1026906483658768412) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 8855473082258443518004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862863) (lf 1130514566271811592) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 909823886718533652) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 1008898681950617640) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575395639430) (lf 1117015860944044086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 1130512369127571492) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539307) (lf 8191246166121964421146) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1269899) (lf 1053941277911760948) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 954857685043019820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595533) (lf 1144026463994593356) (lf 132505178595533) (lf 132505178595533)) (node (lf 202317723467824) (lf 8781325793804024987656) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027202705) (lf 136348770959450) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827497320592) (lf 8855301945472603127860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 991321) (lf 1053968763756265562) (lf 991321) (lf 991321)) (node (lf 210015244697710) (lf 891789696731086860) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10537353356) (lf 9150503880653881835548) (lf 10537353356) (lf 10537353356)) (node (lf 139650863055006) (lf 918839882200645686) (lf 139650863055006) (lf 139650863055006)) (node (lf 123709622460577) (lf 1130517865075179532) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440961) (lf 6051225692985136201750) (lf 3440961) (lf 3440961))) (node (node (lf 99517413531813) (lf 9150449844055423057960) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061658427400) (lf 1144050653250650166) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 136355549839528) (lf 1130514568553513002) (lf 136355549839528) (lf 136355549839528)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 85771235541020) (lf 8191291208715307974694) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1144006672785293352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9372026955618059157562) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 1130525565549002822) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 128651921014838) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 8855446056262632734764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1026937269984641108) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 756690502929416220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16376045732) (lf 9371900851529957670964) (lf 16376045732) (lf 16376045732)) (node (lf 794715) (lf 9150639026026098540640) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 53328528793629) (lf 9371999917527620468764) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 963886874261880886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 1130512368188047382) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408215) (lf 7305676347593705472022) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 864783496760524840) (lf 8191327255104513048646) (lf 11074084997)) (node (lf 3288670217) (lf 8264952087519248678956) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 1080969471202115648) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 7453115184498247565320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695883) (lf 963882479772155980) (lf 1695883) (lf 1695883)) (node (lf 1433767) (lf 918833285130797108) (lf 1433767) (lf 1433767)) (node (lf 122610110881943) (lf 8855473099850629562452) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 8781442887394336833544) (lf 8523817079) (lf 8523817079))) (node (node (lf 729097) (lf 8412526031313100505116) (lf 729097) (lf 729097)) (node (lf 434217) (lf 8412724202890844700724) (lf 434217) (lf 434217)) (node (lf 69825498701911) (lf 1103464381204840456) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 972862187813158932) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453062800) (lf 8264952085320225423400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276964839618) (lf 1144031961552699446) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219110) (lf 1130525562596212762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 8781587010278994346006) (lf 3457381) (lf 3457381)))) (node (node (node (lf 756683911430455428) (lf 1035922481624170540) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90067113590792198824411146) (lf 1116987273641377836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 8634031101774372962380) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 5682272789415183171592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 8486340042399976734772) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288983) (lf 8855473100950141190230) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 837756402579759242) (lf 1144000075715231772) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1126002723126591642) (lf 9150639001836842729524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621446862) (lf 1130534357481406472) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244337) (lf 909834881834975252) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 1080956277062287400) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270597) (lf 1080989262411497526) (lf 5973270597) (lf 5973270597)) (node (lf 15504023721) (lf 1130496976098770982) (lf 15504023721) (lf 15504023721)) (node (lf 3309935) (lf 7453250305681208459296) (lf 3309935) (lf 3309935)))) (node (node (node (lf 24740957921293) (lf 1116991672963498036) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 6051252706886319079432) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 1035951066443415563) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 918833286070501428) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 1080992560946430042) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114718431) (lf 999876089398591500) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1008911876090232886) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709555343520) (lf 137999044263956) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162439) (lf 7674539171474529533974) (lf 3162439) (lf 3162439))) (node (node (lf 125906229469349) (lf 8412634124301227360296) (lf 125906229469349) (lf 125906229469349)) (node (lf 58829979623499) (lf 954865381624414266) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 1130534359763107882) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 7969930278730879074340) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 7674638259462424887334) (lf 286739)) (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113813212455107) (lf 1035930175722438714) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 1130522265537675312) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 116557561364534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8412679162496524402732) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 9371999943915899535436) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16174948529) (lf 7969714090555602108424) (lf 16174948529) (lf 16174948529))) (node (node (lf 945853788618670227) (lf 1035953265466703883) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12148170915) (lf 8855355988668131672116) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007636) (lf 1144050653250650202) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1116978477548650524) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1116998268757737526) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 138002265882644) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 7305631311597431685142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 963856091493089308) (lf 7453367408067613327408) (lf 1597603)) (node (lf 1035923583082487942) (lf 8486529186987256873000) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323589) (lf 8412670166292385923136) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 136348770959414) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 9371972904725949218860) (lf 7449485359) (lf 7449485359)) (node (lf 134154915848402) (lf 1144030862041104468) (lf 134154915848402) (lf 134154915848402)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 188437) (lf 774704903854850076) (lf 188437) (lf 188437)) (node (lf 450613) (lf 8634040095779488186420) (lf 450613) (lf 450613)) (node (lf 794701) (lf 8855473108646722584676) (lf 794701) (lf 794701)) (node (lf 3293455) (lf 765694402843820052) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910173) (lf 8486276985408123666472) (lf 106113677910173) (lf 106113677910173)) (node (lf 6778626117) (lf 1053958868151468086) (lf 6778626117) (lf 6778626117)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933)) (node (lf 3211615) (lf 7453367393773962166294) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 1026913083077722152) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 837764092583657516) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 738665108095533064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695903) (lf 1117004866834595916) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 1026919677798301748) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068439) (lf 9150666041026793046100) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 8191237149027105013768) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 9371756723147742019612) (lf 50031738724379) (lf 50031738724379)) (node (lf 991297) (lf 9371954894725486215220) (lf 991297) (lf 991297)) (node (lf 105784551419033653416149022) (lf 1130493675550572552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 882795691481792532) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 9371756729744811786280) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 131948912263222) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130514567882424352) (lf 16040911047) (lf 16040911047)) (node (lf 3424615) (lf 7453205266386399789082) (lf 3424615) (lf 3424615)))) (node (node (node (lf 92368641532036) (lf 98965375074356) (lf 92368641532036) (lf 92368641532036)) (node (lf 129204361732267) (lf 9371783753541599313964) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965263) (lf 8265105227498765598796) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 6493929528659879837704) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 123154631229530) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 7822284277342989189172) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1080987063388209242) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 693631310173995020) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 7822284264148849655836) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341535) (lf 864793387331960886) (lf 17114341535) (lf 17114341535)) (node (lf 1144036915261587614) (lf 1130491476795719692) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3473717) (lf 936859778536783892) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414891845003001860) (lf 8486340035802906968104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352517) (lf 1117019159478976566) (lf 5973352517) (lf 5973352517)) (node (lf 16175112361) (lf 1130517866820010022) (lf 16175112361) (lf 16175112361)) (node (lf 3457393) (lf 7674593222366639472676) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 7674728331454972461094) (lf 1138821)) (node (lf 8412526040113556504708) (lf 9371900844932887904296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 9371954898024021098554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234498218) (lf 1130514570298343492) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552868493) (lf 9328869430) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1035922479141044268) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 8412679184486756958292) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7305649318299359805448) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371454885892) (lf 1080990363466727526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 837768498751226002) (lf 954862083089530932) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586635) (lf 9150612004428334268512) (lf 6107586635) (lf 6107586635)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 9371954881531346681884) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 112156226453558) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1103469879702585366) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 8191075027137100775446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 7969903263730184568880) (lf 1409392645)) (node (lf 2751782949) (lf 9371999924124690235432) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697860) (lf 963875879414054976) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856929895) (lf 1130534363252768862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 1035930175722176523) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 9371981911925203976236) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8855446078252865290324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7674611221371986198536) (lf 1728691) (lf 1728691))) (node (node (lf 5972877321) (lf 6862999529118679597084) (lf 5972877321) (lf 5972877321)) (node (lf 8120705079) (lf 1008905279020679220) (lf 8120705079) (lf 8120705079)) (node (lf 630813) (lf 9371999957110039068772) (lf 630813) (lf 630813)) (node (lf 3277079) (lf 936831191234035732) (lf 3277079) (lf 3277079))) (node (node (lf 123705863938193) (lf 9371720700947792756776) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 117653784674358) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 1130496975293464602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 7674737329858134196246) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 1053934681110429736) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 963864884029079596) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448523) (lf 9150620994035402981440) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 882780298318872584) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140957193) (lf 1035944469373550603) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191848) (lf 1116991671687888948) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571222) (lf 1053959967663145046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7969885227341442498568) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 963856087936057372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393450) (lf 9150611980239078457396) (lf 172627285393450) (lf 172627285393450)) (node (lf 123710025162959) (lf 1130511267736879112) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 792726996127137812) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 954855485616865320) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1035951066443415606) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1130494776941264932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 8191102050933888303130) (lf 3391851) (lf 3391851)))) (node (node (node (lf 352267) (lf 963869285632622644) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 918828888023990316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096337) (lf 1053954470105006156) (lf 7584096337) (lf 7584096337)) (node (lf 202317723713616) (lf 7674521149379438624776) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940553) (lf 128652189450330) (lf 14026940553) (lf 14026940553)) (node (lf 7084346957107568115856) (lf 8412580087702768582708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967257) (lf 1053967664244621402) (lf 8120967257) (lf 8120967257)) (node (lf 16779215084) (lf 765688905285664780) (lf 16779215084) (lf 16779215084))) (node (node (lf 87971467575436) (lf 7822338307344378200092) (lf 87971467575436) (lf 87971467575436)) (node (lf 139650863153326) (lf 1080966172666970166) (lf 139650863153326) (lf 139650863153326)) (node (lf 123710025179345) (lf 1130500272888872972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 999913472794427412) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 8265006128515753967656) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658427460) (lf 1144042956669141046) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 131956832239784) (lf 1130500274902138922) (lf 131956832239784) (lf 131956832239784)) (node (lf 3391859) (lf 7453277329477995986980) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 7969885243834116915238) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1053934678895706152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8855473085556978401338) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 1130514570432561222) (lf 16175177963) (lf 16175177963))) (node (node (lf 7526974222789667537028) (lf 125353654517814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1144008871808548908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 9150548947436481200212) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 6272640657369000624136) (lf 2056437) (lf 2056437))) (node (node (lf 5838921751) (lf 1080992560946429959) (lf 5838921751) (lf 5838921751)) (node (lf 134152566751396) (lf 8634031088580233429044) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 9371981903129110954012) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1080976068271767606) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 1130496975025029142) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342673) (lf 7231871356900223533078) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 810740300963545128) (lf 7969930297422576746566) (lf 4630683653)) (node (lf 2751782921) (lf 7822230229749414133804) (lf 2751782921) (lf 2751782921)) (node (lf 1062963875027648652) (lf 1026926274868363328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574799) (lf 6493884492663606050824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 9372026947921477763116) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 8855464092651374805076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007253) (lf 7674638242969750470664) (lf 2007253) (lf 2007253))) (node (node (lf 729109) (lf 7896017197248293535772) (lf 729109) (lf 729109)) (node (lf 4362510377) (lf 1080962874132348980) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701915) (lf 9372026982006338224234) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 747682203089190932) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 7822230227550390878248) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 1053959967663112246) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 1130514567479771162) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 94567060422700) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1035922479140749356) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 8265096220299510841420) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 972852292208459784) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 117657073041494) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 7896044232040197341236) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 8191264170624869285896) (lf 17114783975) (lf 17114783975))) (node (node (lf 102814874558611) (lf 1053928081825644572) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824107) (lf 9150620987438333214772) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862815) (lf 1130517864806744072) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522861) (lf 972874282441244692) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 1026913080728535080) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442438) (lf 1144037459110920246) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870067985174806694) (lf 1130514568150859812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 8191327230915257237530) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1400971) (lf 1053941278180196404) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 8412724216084984234060) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 6125012661583527231496) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 139647037456474) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 9150449850652492824628) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709622509781) (lf 1080990361923141722) (lf 123709622509781) (lf 123709622509781)) (node (lf 210015244697694) (lf 909804095509004300) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10738704524) (lf 954848888949997596) (lf 10738704524) (lf 10738704524)) (node (lf 139650460401822) (lf 954868679756480566) (lf 139650460401822) (lf 139650460401822)) (node (lf 123709958062288) (lf 1130525561656688652) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473729) (lf 6272586621870053474326) (lf 3473729) (lf 3473729))) (node (node (lf 95119098552453) (lf 7822338313941447966760) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477229061658411016) (lf 7822284280641524072506) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1925227) (lf 1130517867088445482) (lf 1925227) (lf 1925227)) (node (lf 3375481) (lf 7674737337554715590692) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 837755301926486044) (lf 7453277332776530870314) (lf 1335435)) (node (lf 127004935774371) (lf 8412724196293774934056) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388872717) (lf 918839883140268096) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 1130534361642156102) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 128649974431755) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 9371954890327439704108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973385299) (lf 1035944469373599828) (lf 5973385299) (lf 5973385299)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 756690505345335324) (lf 117657878806662) (lf 117657878806662)) (node (lf 3691307031) (lf 963869282344288308) (lf 3691307031) (lf 3691307031)) (node (lf 745557) (lf 9371999954911015813216) (lf 745557) (lf 745557)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 4362346525) (lf 6641602578033813061672) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 116554273030198) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1103492969447112726) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 7453250300183650320406) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 918826692020633640) (lf 8191291228506517274698) (lf 13221568645)) (node (lf 97318121824421) (lf 8486313016404165951532) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 1116998268757950528) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 7674476113383164837896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302663) (lf 112159246467148) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 954862082686631988) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 9371981933915436531796) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7305793433487435923464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 8486511179185817124916) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701855) (lf 1130485978969063432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 765699900402040852) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 8486313014205142695976) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 123151745499190) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238163494748198) (lf 1130534358689366042) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 8781650060673777647638) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79174032212100) (lf 1053936880133685292) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1144008871808253996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 8855392030659290234956) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 5903633718300100444168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766697) (lf 8633913994989921583156) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769431) (lf 8855491115348650704982) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307161176) (lf 8781587002582412951560) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 837755303000948874) (lf 837755298638151708) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953542831) (lf 9371999930721760002100) (lf 12953542831) (lf 12953542831)) (node (lf 1008928926440472734) (lf 134699569807372) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260721) (lf 936856480001851412) (lf 3260721) (lf 3260721))) (node (node (lf 55528357437477) (lf 1116985074618122280) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 1117018059967332406) (lf 4765294601) (lf 4765294601)) (node (lf 16712081639) (lf 1130500274633703462) (lf 16712081639) (lf 16712081639)) (node (lf 3342703) (lf 7453277327278972731424) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42333143965709) (lf 105562176487478) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 9150593979034708475980) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7231844327605877866504) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 8265060178308352278580) (lf 3959857203) (lf 3959857203)) (node (lf 123159866687700) (lf 1117021358502264922) (lf 123159866687700) (lf 123159866687700)) (node (lf 1148555360443678942) (lf 1071933684510261260) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375612447) (lf 1008892084881145884) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 1026926274868150326) (lf 12953460897) (lf 12953460897)) (node (lf 6913040483) (lf 137999446966292) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8191048005539336503318) (lf 3211591) (lf 3211591))) (node (node (lf 99517413499013) (lf 8633995053186144632872) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 8265096210403906191418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1130511270421233712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473785) (lf 6494019617145101828134) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p29697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ac3e850eb8dd21b9c108c077042143868728379124a028c372806f21c238bc87380bb01920a8415e82b31bda382c02590eaa1c301bc872837921c2249405186e90dca43a41bb50f181a603646bc8d5d21df00ec02f50e988921b9c05d80c905420af4159831b1bda382c6df804b0ebe145c38580d321d2389a876c423082143a62088e2b084635e2870d0e521c238bc6d38049124a028c372837921d202ec06482a105660ae47058dfd00de43ae0d2870b1b9a419471550e9924a439e37486e506ed420603c9080a1c3369c02489250dd21b9422490e100e2145c6df90e506f20ddc03a86e902ba028c06482a10566382c0d2875f1b9a034c0b68d78a1cb1ba4372836ea1c71c343a250e18a6e150429989250dd21b9c37286a70d3a389c03c909309aa2a142868dbf02ba058401284150192113c1b990d3836215ea492c6e70d4e1a7405c80c7033206540c8818b1c5e36fc6e685410a6e145c8698e272126104426a8925150a05cc211857aa1bf202c3e7c8050f9d43765538380a1b31ba43728aa785660dda51ac745015a1c34393431b8dd24362108c2b904e1028e37486e502f2028c55383768147028c6df81811b4e01440bc822506e20c6c08d42098412004c108431b84561ba435486970022008c1058ddb0636078451d81491469028e86d8dcd02f2028c05086e900ea05740b0816302da004407e8d8b1af2369c01780870e321c143ad90dd045604940318d5ca1bb436c6e681790152028437486e5154e0dcc1bc837f059a382a86dc1790dd205ec0be8dbf1b4e01d486c50d7838a085a553c1790dd21b9405d80c9057a0acc15c90db1bda382c6fe8e2f038a158c1b781790152028c050837921ba0b346df875902f61c046e68749036209740a48141124d089637486e506de0de486790c9044a08ac86b80bb018a032415082bd05660ae46f68e0b1bfa012c0e2806f154e028416687590e021d2412e90db1c5e158c86e8dbf029205ec0a08dcd0362249a86ec6e902ba05840d880fd1b9a05f46d350db8dd206140c18da71b7e436607e8160954f08ac1bc86e5034a37343858e2b20ca38bc224875f01b23574553805e8ebf0b3439dc0ad0eb2200438f470b8dce038416687590e021c7c056843b087a43420d2c6e90dca037416687590ebe1c04385871f0e7602b42248e2f0ac615a40d2816321a605746df50d7a192089437486e506de1bac37386a50d2e0ddc05c80c7033206440c58e2f21aa389c20a838d0b5e09241c050d59b7e3734869851702e2249a869c1651b1511263738449088a434670f90931c4d432637486e5017e03041bb4225844a434415e82b31bda382c11990c8a1a3433c37486e506ee06540c58da71b9a43440948d5ca1a32a9c03050cf8dd21b94866c0b3219702d41bb50c9935a0cd44d050c780a60af470ac1c7044108962ed8e15001a00440098aa7044a35746f690c713420c7c6d38195023538562ed85e5219216ac70a86e500c6357486389a1135e26ac36483e9100f201c37a50c98d521a5c18b80631aba431c4d08327133d018e0278062a18f08dc11d8ded1bb61f9e02982bd038e088a389c7130fcd42ce05a80ed20a70e041b94aa78dd61a9434b803d007e16ba551c0e300bd2a8635e86f5151b414c36f4a8781c6018253cc1fd2121298e37489a580ea05821b8d0b30dca2a9c52a86c9218e2a941b887ef0e22202c37a43718dd21b941b78a8d154e0dc41bb8199035638bc2bc854109f62a1a1b8c6e90dca298c52a8303154e1b2454686e715461a7434b82bd0566382c1b88aa10b0a1a4c2468a7909fa1b8a1b8cded0bc608cc4d2436f86e203141b741d383a2074c35850c7866a2952862c6b70ddd430e2378674a183023421b50bf8d7e1b7a85ec6bd0ded1d964028764a1771b2c1e484b2a1731acc24884f9094d42de36486f6a16b18d41e4903aa1672a6428e8a8ca1631acc37147f18fe21a4a857c47d0d1142b602d84e31ce142ae3fe87f08f3720243cd50a985da0b7406550a78cee1bba852c023004a165a851c1170969428635286990ddd427e15c826ca13b18941da842ea1371bcc403c66f0913201c40487e08903120405b8488a1330d7484bc07703920ae413744c3898a130c0835095809e092c03144d38726134a849c07908ae0e4c20a50918d720c5a847c2d10e7e4236400875886bb1ba41ae508b8dca1bba844c0b7018e06da3c1c05507a61b6c1e8472f8f061f6c397508787a6170e2e185cb0d61073618283168397072c0e686b0a10b015422b83d0a10701e43738d5b2103116420a507f809e03cc02f507d88c2032a83dc18d0abd41e621d8470a0ef03ac0c481b6a0eb03ac839c04f00bd06f6372906520cd06e60de80b3037141c635986d10dc515ce2b9906f88a6121a60dc6e50dce1ba460d506d8bea17bc36986e2848f013c076824700c141ae027824b00c1134e03c84570819133626986a1099941a622984870166158a833cd550a2e356a830c079071a41822b0c45100aa0e2c1e9455d8ac2031c2ae5065831a15cc2298562a0c7013c077805ea0c31084227840ca0bf11441e8505d840a07cc014505b8ff2416640287b8a0af18a437750558b021a4a829c7f720a32024403504f89261254014504d86060d3a825c1cf056e08a2824c4dd08d24112823c4e109de2ec2822c3c907dd) (ReplayFast.packedGroup 6 0x446e3a181830e12439e39180ac851701cc37486e7057209c4145824e9c0f1fd43c04dff832a439a3a2c7450f561e1255bc6e90dce34c460b825705a129c6025804d1bc50c6e0e28218813f376c0518a710636033488d805121de377c0ca91211bde07145588db100a2033404f82ad009608ac37486e51a9a035c06d8dc51c0a41941278e0900822adc3828741043216c42dc83771c0203242b083d71bfe12fc1f58e06956f01cc887874b0f222adc8768e030bf2145c12f840304ee447620b8098a1db01cc37390eca237366488d812d1a99446e538831b019a445e02790eea22b095c60b507f871212c41e5431b94e201cc051910f1bb6377c156804b04560c6c0bc8195032236646d8806d22350c6e53880731bb6377c051911f224237bc87380c101920c6c83f911c8637071488782ad009608ac3738ab11b620c6c10c85b10b72380484991171c0602b42fc87210e0a1e444318e090a2e10141c183d290c71b9488a431b956236c488782ad00961b943a187090e4602b418d81831b8a382483288631c09448603986e90dce0ae4138828b04ea004c00c905300be093a88fc6e90dce01b40378db11bde298c15c802304e944766cc910f055a012c115911b815a1c8c3848743063e012c37486e7042e435c0df8def22230ae413a507f80e60c6c87f8aaba1c23712538c0a3221e376c6ef82ad009608ac37486e520aa35bc875806b1bde0dbc538907f222202b41bb80bb01920c6c6e28aab1b3243fc0c285151c1244660d8856295570714156804b0dca2ac488b8db11c02060c2dc8e09043241945558e04863705ec0be8db10636366288bc6e5156236c40c18e09222b13142b3507fa1921ba4372836f038a01ac156804b04561b9c39087230e0a1c243a5874321ae08642dc8e012126380c2fc825f04fa374c12583811a9a0c7c0c58d99027a048425f8e0694e3432486786e90dca41548758def1ade376c6ef80a301a203540678dc51c0a35340c5837701924454538803d20fd29c66b786a90d2e0c5c6e9827d14e238042dc8a57064e28fa538cd6f0dd61b9c84985611c0637fc21a85f9083a29c288ac6eb0dce1a9434e85d70bc2424c2428435222700fc02f511180d605e40c580ad01a23712887c6e7088e112c886ce032126380255bc44d089e11447018e010bf20e2428b8404956301d418d4aab809601ac22082ad0e861c2439180d5015a05e43a087050f22218c22c845d1c0638042fc841b07121002431c6e50ac6159c2b884c51c0e0f84700485f8dce1b945558ab71561217637386e510c6217c31c885c956f18e455b400380de09ec0698002a20b1ba43729104a0d700f4835510b810e0b34884c719220f200c3ad510583160dda3b0c079089e032a396c72d0fea1c8a386c70d0ec11d7e3af8dbd030a36323afc18103063692001c2a70dce0b343af87590006012402687011b2e36743a4909304be17e46d0510380da01bc6d7510181c203646ab50ff9b6206046cc50fd9b5e06046cb50fb8f22100287cc18b21eb1ba4372838106dd436e3ed8736a1ab08e411d8d4ca0a71ba437280b301ca414a859c6e90dca095c4f5863913cd37b637386e5135226bc31c89a69bb70af442ac6e90dca0dbc1bb818b0701028e37586e90dce028c859807321aa298415e88550532073c13a4a61a1aa376c6f6822f21aa028c37586e90dca29840bc90db1b9a215c14c8da785720dda530cded0dd21b9487a8e0b056629841bb80a321660a246fe82a900de012c0cc81951c5e369c22480ad0e461c243a1831f21ad298605190b321ea382c42b8dcd14c21ba437280d71aba013c01d836f05be018287ad0d51bda42cc03980a304ee1bac37486e705860a6415c82750026008c0d28dbf00da43d487980dd01c203646e68e2b20fe357287bc4cb023943d637482b90dce42cc03982750032298421c84490196066471750f3854a012c37486e521e31d7c874c37906dd439615e8376a1c305b428a50d5a1aa362e6ae81351b1543568598041009e298402f405d809e0172859c0a320aa215642b8854a157200c39950558dd61ba4373829b053e01dc15c8d7894c3028c37586e90dce1b9405780b3016a0dcc1718a6105360a7c6bcc1c904e9298605186e901661b9405a837305c603941c040a3a1d637f4051885510ae382c13d8d7901ca43ac6fe885510ae382c051827b1af209e46ed90c91b16010409a805f1ab92496056873310c3200c390485783161ba437282b306fe0dca42acdcd044a06540958da68e171ba437290b28a2b1ba4190c07502b9089637486e521ba0dba0d2c19114c5028e0d286e90dca028c1bb41a5834a249411240a381460af41598ded0466382a051c6e90dca0c840d280a306dd069637386a70d3a06640ca8191031638bc6d390d51c4e424c28a40a386f243ac6fe86e9064229843738a9104b2215c42c8855014601bc37290e7016a03241598e0b0e1606947158dcd20ca38bc22490f10ebd145670f84d509622a0a190c0a321d637f403786e90dce1b94870886110c6299c5598259044a43941bc832101920af41598ded1c16297c38581a51c5637348328e2f21d20c7c6d3437190121fb2190d0eb1bfa1ba437290e106ee089611283710dca1b9c55985810dd2299c8758dfd033206540c88e2f1b4e36fc52f85170a2a0d3419085fb20aa)) (q (ReplayFast.packedGroup 6 0x1c40258ab104ee001c05680cd01b2034c6a58d6d2246265a003c27700e2012c37486e50e421c8c38287090e661e443a18219000e00248678377029e0ffc05d8163082e021404d8d6c95471ba4373827f80ee0ae4138827f12174154028803b154506760ca814110ba2ac4051809f054e08ac6ed819d0a7e17e45328dad121637aa532c06f0096071418d825f0e822656401874a9217028c6ed822b013e05040ca819d0a7e17e412886eb0dce145c67a8a910bc60a640fa8cff166a1b9c431c329178914fe037819510ba1b9c8498ab100a236dc6f28e250306113487980cd051703640698d5521de35ca0cec06f10ba1b9c8498ab1054e08ac13b827904f60674335866d05920b2c1458db71bca38940c1804b0636113451a428b84561b9c22385f912160a2c025886311d90a2e11584470bf2242c03786e7051601cc29f87090e860c6c6f38dad1b9e03a422885170082121c61d8929812a1f660d883808a7f01cc37387230fb202b432281830a7e05fc2a18dab1b7233946d48c3b008203a40d88094921701bc6bb8dd91bd638a40398041009603a404c831b082e10a43a08e130e0a0e1c87d419d90ba2ac4153822b033a111c2fc86410fb21c243a1890b1bd6245e025831a921708ac37389170bc2242c4948cf4922f1b9c48b8cfd12530c6c431c5171b59067613d827904ee01bc42e86e721262ac41538d731b6e37946eb8e2500960c6c020844d03061d043a187050e121ccc39187d9015a19040708257033a388242ec45d10c5067603986e721262ac46db80e908a2025443181631c4a060c0a680f91b0d05060ca8ab10146027c153822b1bb61bac352869d0bae05040ce807310ba09dc13c863712521a2407490ed132a17e470b8dd70082092c04c8d5508520f7c7074995a24229c43738cf50c821f643848743063636b42888de48c6f09e413b806f14e20a9c11586e70dca19b460c82c90596095c6268d3319ea265431b80e921da299405681490a8636f4554d06507012996039806f14e21c8439187050e121e443a1831b1bc637946e783890802010488e499580de29c46f38e191b720c6c225911f0e8524a637486e7222a34c242ec19d028201bc6ed8a710d3a1a942eb81951562028c04f82a704561bac42e8dad038a0c6c39f87410e021c143ac874b04be17e46db90ed0d1236e4070866d156d2176375814104a2217414c819d00de376c538869d0d4a175c051809f054e08ac3728a650d1224a455489950cda30646f38e19038a0c6c225824b0e82440438290f30e96052412f863119f5265603986e7132a024c20880c91bfd2aa603786e91c4244846f280e10cda43cc67b8149182d2996375814104a2217414c819d00de376c538869d0d4a175c0ca8ab10146027c153822b01d243b48908a65125237940e2831b0e821c143a5825f04ba2aa44ca912310bd2aa611586e50c6233ec12581491aaa036487949298dce24a2532c6eb04a20a64153822b0dce19ac125885f125317e42888cf490bf37946aa831b01b2423a42ec19d028201bc6ed869d0d4a175c0ca8ab1013e08ac05186eb0dd21b9c3728a8f14ca2aa4557885f0bf218f434480e921da37946db8149028e43cc49480dd01b2448c0de8dc6833b05040378ddb14e21a7435285d7032a2ac4051809f054e08ac37586e920aa2ab40b98df11c5a09ec0698a8f14ca37fc42f892901921a240a3885d1b5a36a454d819d21e538b60378d6b1aca359c18d80dd02f628d242ec6e90dce21745478a651552217c49485f908f2051c2088db69be31b9c37284390882113422591211ae2386470e8079082209ec2b1847910bd2ab60ca809f01461b946f88aad088211342258e1920ca38726f8cab100a21b94353869d019a038406c80d31aea34e4832912300be41dc008857521ed2ab655680b51bfd2ab682a81411bb61a7435285d7032a2ac404f822b01461bac556868910be09ec6b88d651aea19b41f18995224634e242fc6e70dca2aa4557863110bd2ab6538819515620a9c37286a70d3a1a5c832828b04f62a3c55791270dc6132c5568a890a821384716428b80de35ac6b28d7722360c6a0a0cddb14e21a7435285d7032a2ac4051809f054e050413f8df31a96112c06c828b1ada00ac1f183e507be37dc6fc8df120c237d489480f3224d44a66b68daf22061b9c0b98dc302ce44944c983fd1305449e0ca8ab10aea05d40db512582f6059c056808922271c7c400871685170a2c0a08ddb04fe352c6f9807307c60f7c6fb8df101d210a40218098851705046ed827f1a9637cc0ca8ab10dd6415414c807300820f8c1f283df1bee37e46f880e9085237fc04b80c9090615d40b8427f8dd21b9c03b82b904e20a2c82a414180a21ba4373814100ee0ae4138827520aa004c55141419bb629c434e86a50bae065455880a3013e0a9c11586eb220637746d78df30896444c07791230282092c14c8dd10382086439f87010eb2265c6b680d304fe0b424cbc073007602520a0c2a704561bac37386e504960a646e881c104321d0c3848723183205044c98631132d05060a08147015a0b2c5474c198dd21b9c3728c190c6230524cac6e919ee305c0a38994a247014402f803b02e9444e6f980511bee37fc1ed80b5222637c2876c44f21d94486223844b1c2d447e384814921cd1c3e056870f0e51) (ReplayFast.packedGroup 6 0x14fe06383768a2b1b9c8498515057214fc6f945158dce424c03c86e90dca1a9c34e8377018e066420a84d5004e09d46f98dfb0b7212c466d442384c237d213fc1bd028209fc6d081271b0d09fe6ed814121ea441406480bb04a20de4051809f0dce105401281a5084609fc6ca44238d3a1a9437390930bae094411586eb0dca108c344846521da41943af85150b660fc470e844d000516ce373853f8b720c7c5f1451584a236746b1844b0005108e153822b0dce108c6ce85b91a62299431b827b1ac5108e18f853e87e31b9c03c9093082235c42118e18869b05f40c08da885a31d2c88382d0837b0fc405184470282027c11586e90dce1b9487a836f219e062c88283790176032415c81bd1b2e17e428a80031ac643846c6834d04ee09e46c98041012a06c42b18da50a2e16cc5e2434d8bf201c4153822b069a29922d9c6e70d521a5c18c8543864e2cd228ac0a3028243d488282b9037a365c2fc80c903161ba4372836f013e1b9c2d9851521c206c482a8d630ac609ec6d28ab30a862a422d9c0a10146050487a9105057206f46cb85f907e2111c038809f054e08ac37586e51b1a1d7c83286890b66368a0dec14121ea441415c80c903161ba4372836f07e2027c05186eb0dce06f40c08185063e1c4487e875f0bf241943448db90cda2faa388c6e50a2a06c42b181271b1116ce33685b2837b050487a910505721ba4372836f06f2062c0cd83f10096028c22383f900e2027c153822b0dce0c7c09687111a9617e400190d7178a34e43a190e10e12350439181bd220202b2388d0f5220a0ae437486e506de0de486790c9088e08ac37586e704960a6487787110bf2000c52c82791ad11c460938d808a7f1b9c3728bef17d618d45f143f18146050404f8ddb1b2a09846ee85f904ff09fc096824b1a910c5e3728181030a36b46f591190a2909fe6ee86eb0dce1aa434b82991b9e0c5c13c8a41064e2962130c2b910a905066ed86e90dce09fc0a081951562028c04f82a70456376c37586e72206265c1f885610a7e379403c909314e2378c225870504c218bc31c87110d1243b422790611ad610446f0827b0066105c168910901151c5640187188e231ba43728d05183a095c0a485b58e760b42130cddb013e1c1405185b504c11c1607080d31bce43b46b542618146376c37390931bc6112c538809f054e08ac375870505a21d643808261152233f482a90ed0d111c1637390931bc609e413d8dcf1ad6092c8768d4907c6379a2dac6e70dca19b431a8de721da41546b5827b156514fe0518ddb032a2ac40a083f10ac2265c881809f04561b9c2da90930a7e09e46eb824b0b6f355409a8d868b6b028c2dc81c5013e0a9c11586e90dca385c2da85b704be1d24380875906de0de416782cd0cda034c70c90ed1ae116de05185b9013e08ac37486e50c7618bc31c870521da41546b88a9714ce034c2db4705813e08ac37586e90dca1a2470c8d05183a03842dbc14921e516d605185b9013e0a9c11586eb0dd21b9413c827b1baa35c412590ed0d12386488084410cda16cc31c8257183916ce0e2804b0dd21b9c3728cfd0e221c043ac90e905a515863738dad1b6e16e48498db487e3265c0ca8ab1220605042d8809f1bb6028c37586e70dca17e41f88dad0b7236d442e8dbd0b6609e413d8dab1aca092c0208d410b6a15843448cfd1a6e150429b8cdf1a3612fc2bb456180a211442b083d71b6612fc1f58dba8b6b01cc13b86e70dca19ac3368635059236e462880e908a224a424345b3832a2ac40e282a704561ba437386e504be1d24380875906de0de416782cd0c6a0364559890b1a810fc60518997032a050404f8ddb07e22ac488185f90b6a37ac42e8de30b6617e428886eb0dce16dc0ed827905322a422dac4470b62014415386eb0dce1b9435386970306145c680863519fa1a242f38cef0b6a378c228856107ae378425f83a9155916d637388ed07120f2420287910e0a1c843d380ad0a8e033406e80d90ad237046a4912320ed098638f874904be09840e181491b9e02b412580d91a910fc605189970bf2065455891030282027c2da83f1069a09e428885b68e231c7c3a480ad0292098a2dbc6e70dca340431a8cfd0bd6179c67f8cef0b3a42f428cd0510f6d127e70c885d1c5106f60de8d44869b16d42db81c50bf20a9c11586eb0dd21b9c372825f0e921c043ac836f06f20b3c31a8ab31a02306c14c81f90a320d340ed8d2f0b3a0dc634983710f6d0fc60a080a30b7216d42db8997038a012c2fc8447032a2ac4881809f054e08ac37586e90dce1b940c185171a02302431a834d19fa1a242f585e708ca33fc6778aa301b20fc4548825f053207d43a58b350e0a0ca43a0821687e31b9c353869704f216743db87b90e2a1c443f687890d260fc41fa849f073e135c556c4a519412a8e02580ad0e3e1c8c38087090eb21d0c169832f21ad265e0ca8ab122060504051809f054e08ac6ed86e90dce1b946ee8daf009616e46f9909310ba265c6fa8dfb088e060c28b80ad0e3e1c043ac836f06f20b4c31a862f1a01067602080948283065455880a3013e0a9c1158ddb0dce0504849885d033a2a8c6ee8dfb1b5e37d4226873380e2265c025819510ba37ec37486e503061ccc878499780a2033406c80d31a9643bc6b64733832a21746fd85170306))) (q (q (ReplayFast.packedGroup 6 0x1b94604856314560e0c1c48d551aff1b9c66fc0790829306615082ab055a37746f3807701ea28c686480ca9457112c3728c090ace12b42b1804707960f942dc8cde945328a451586391461305e3748c19182d35f615382ad1bbd35d6064873a9acf1b946ba90651acd30561e386a50d3a1b9437386e914b2175c6be90651b8e37346e085f9182935f67108e2b0bf235c26bdc6e51b8a41947024d798dca35e48328dc314ce359a6bccd7514ce37da52cc6e50dce29626b8c3c70d4a1a7437386e91ae2379a24fc49f1b4535561f283e31c4615bc7104a59856a2962097cc090dca378c42e845d1b2a159c25d812f1bd1337e6f4856f1bcd1d7e352869d0dce1ba439f850d1c5e35548498e1d1af6337c6bc817b0292372c42b8e091bb6000c3af8deb0bae16e44f34d799c5e302437286e91af243946f54d798556112c0368047038a35bc2dc8d791469337e06780db19bd35ee2868d6b1bf535e611a8e089ae3175c60ac5b91829299e1578a669adf302486c4d6b98121b943748da69ad335a442b8dc89ad301e4373844f01ea34c669884149acb00ac0454d3381ae03646998dc69ac708d418b4d558a1a14447124d3781b2033c6b74d2f8dce34ba699c8571c0534be03c8415003634ba67dc6e70dd201dc13a801919f534be37380791a5e104267dc6eb0dce1ba403b827104ea032c0e48cfa9a63006c065473b8dca302439d473f98121cfa697c47d019533ee074829e99ef1ba403b86e7057609d4013845b0829337e6bb90ed1c511ca639480ac99b7369428b8da0989b0c6c2238dfc983b1b9c868485582ba21546df4c1b8bf21012604c139031606540968d9096db448470f84431c4d1c7e38f80ac956f440c6d781c514692ace5598db0946b28d410c4ab3818e031437286e714b11fbe40287ef0d252ac68828dca955b1a1c17b4449889a11224d4c68705e5218637286e9056626a2381c00b015a21843814aa38f561d42543c67d0cc129c637386e91ba637bc03b8d78945f07245174a6780e61b9c374828904e1296633e86649483444c056472d80ee1cb2517c6e70dd201dc14382728d2f014c34b425d80de09720d2c023034927c615782748e5b1b9c374872c8edb20143b6474f8fb61d3a427c7510f561c720cec07301ce0a3c0ce484d90ae36c2387c70f0f2d1cb60e782b704e919fe33f86648d2f0ac470a415d8dce1cb434b86a902ba0c64565415d867a0572396c33102b91b8e28e8b4082bb1a5c35486e70e5a05744f889db06460c644e0415d82ba1b8c0938d7c82bb2134373872d142e213c374818702ba06c428e8a208ff71ff43fd46e38dce1cb437189c1132f1aa434b83188e4f1c9c05646e3909a1b9c374872d109e1b8c6c6818702c200444cb4a2d90ae41524cbcd7b026a41d469f46e392161b9c3968a170d2e1a741a08a2d0dc6265c28f8a0a932f1b9c3968a170dca28bc27e84f9144215744cb484d8dce1ba4396884f148236a44858191034a05746c88d7f002205dc373884d150e04946a24a41825604cc6bd890b1af926be3d087b510211d263a4908d059926ae5d3852517a11cb639689aa935b1b1c29e86f6935724a437286e9135606541bb49ab92521b9437483771b1a062c0958da8935306441bb499f8076038c83949978a6e36f2485c18f15611cb649486e50dd201d40c88ab102ba242c1b9872d00f605dc42b8d83024e3662494c2c10566000a396c1910dca1ba439682db06ed1cb60c8872d1add242e0c886e50dd20b0c00188ed85820dda3dcc30306a11cb687083808e231b9437382c108aa19ec33242618d2e1aa4388872d01461ee413089ad13420ca418c899e90ab36bc2fc8db68f730b0c6ed87110f711c2e03080b301d61c2a3dcc233047208f46e78d490f4f00f4031476ba0ce35023afc2331bd51cfe37282c10e771ba41bb472d8dd20b043728377058643e238cc45501951c46161800305822152384c7090e2235840b28d648e2305ac0b38d7c8e1335fc6d481691acd1c166e3817d1b410d361a68d8d02f63642380c1791b8605ec0be8daf1562365a31bc25f015a21843a5442390021d221f8c03d21290c6e3738df5212637ca18bc04b054e02b439187090e861c7c38087590dd21b9c372831b21e616c4859836f145e0de431a82d2859f01dc15c86e90dce09c413b90f285171fd43a142618dce1b944d78ded1352177c31889aa837b1b9c6aa90931aa105063738447089637948498de2813f0124056872d0231000e6ed80a30456027c0a081bd04c2379437390931bc6112c6ca80490e0a0a9c37486e521ea0dbc0c5910506f2032415c83171bba000c0378d6b015a43b438f8de70e0219b43ac82d284c309840a080a3013e376c37486e70dca1a9434e90c921ea0dbc86791050176032415c828b212610542eb8015071a0b3c6ce8d9b07be017c69f42cf86f208ac18f82cf025a017c6a542cf80960a9c37486e521ae1cfc38087590c6e038406983f10b722fa45b6863104ae0b3a145c1410dd21b941b78379219e43240258261037a028c04f82a704563684211831f038a085c39f87010eb20a2c31bc2a70dd21b9416682d304ae18c45b945b390121daa28ac0f30aea06ea13fc38d086d098637486e506de050413f851504c2365a28ac27f037a05046ed80a30dce1a9434e84232126175c28a82611bb9) (ReplayFast.packedGroup 6 0x2b2380c7730f2919fe6ee8d6d02ce247c117906b1ba118f60038d411a8a1dac6a38d3901f600c40b380d1010e053c31dc71710021cc2056c0071a92352c15485f9015a357218dc31b1bf5091e37386e913e1087601e8246815b01c402580070dce1ba415a80591aae027c21d80ad0e461fd43a1863b043a06fc0e282751a9518ee15a86e50dce16c454346338312032a158c2b10dca1b9c2e48a868ac310ec2238e2a882b00fc831431b8bf238ba167c03d20c508c639280ac82c30c7c4ab414181ea114c065412f89623192045ca41011501861268060824b00ec83a409f800e351406f8d5680cf00fc126806680bf032c007805e800f1b943748c0921ca302437286e70dd2027c03c800702c200945148414800f001c60486e50dd204946d38dae824b35bc0038db11b5a08d4373809f212636d41fc815d0d4a1a7439f80a30006175c2b090b3134e415487683e31b71027e60486e70dd2027c03a81610046444404f8c09121635bc003815d0e7e028c33f812f21c2415413081250bf209ec6b9412f825e001c0ae87010bf21c1204fcc090dca1ba46d38c090dca1ba404f412f825e05041678c090dca1ba487241419812035c06d81410efa08c2167c12f00f2302437386e9059e05840128d7508290b3e0978d6f0dce424c00380470d4a1a746d68db51b6208d415287330146000c2eb844b0b722adc42582ce825f302437286e921ca04bc0a088610461050606c80d7000e21346d4412f98121b94374812f05420dda097cc090dce1ba4097807502c2008c888873b1ade001c0ae804700ae1b94374873f0146000c33f844b088e050431d86330c7a0c6c11a89eb04ae217a39dc73b05721d7c03780711be91d7e003815d1ade04bc39d82b9058219fc0518929024a17e46b18de4825f35bc0038db11b6e36b43af8445088e10ec6de812f1b711d7e11a80071b6e01c460486e50dd20b3c04fc8ed013d1cce3739093000e302422d8d7f004a0e345318db307be36d233fce031bde17e470544498ae21342118cc0901ae03645558d36824b242c6c081251b2d027e003885480b3115433f400798121b9c04f8007019a036406d8d6f1a6e381403990ed1a66112405180030462380422887911bde17e402c8a1688930b0422a8a30800f027c6048d6f000e10e4055873f0146376c00187810892112c0a08791189a08d4399472182c606d2224c00708921c843738e2b1c52112c223875f212638823c0d10f1c15001e6b7809f0f021cfc0518ddb0006279c003823d0e67011c02b86a50d3a1b9437386e913c6287450b863904ae17e43188a1510be424c2eb40079ade1cfc6ed89e70006028c3c08721013e01b409f8c09008e1a9434e86e50dce21746ba87911bba08d450e8a170c7218c450a85d7078e0c6c39990fd015a001c2da4a2981920dda42ecd6b1bed1e063908d6f013e30243738e050e7e382c6ed80031bbe08c4700878108a21e446f785f9046e285a3c8c2b919f508c66ed8ddf0006382c352869d0dd61b9c37483c70b72175c67a8c07142a08c43c882510bf2095c7018a8f21da0a6a3c8cdef057229c2390c721087a110421d873f18391e06373910c8e4311946b7809f0dd61cfc3448ddb14c2000c51483e31ade1cfc6ed8a6100061e044f384650dd61a24036813f1812011c39080ad030643fc42e8e088e43302437286e90e42200c3c88a591b4e37ba52cc6e72126380c04f806d0bf2100c2358cfc945716ec3f787c4945319b411e8a1893cf35f45304961815a104439047878552435a33fc6e50dce0ad433f475f88721b94604856316da3864830856f1c1a0fac70d431781ea0c5a24fc77f0823200c3c8431780ee0abc06542e780f210420a1c2e70195027e604875f013e033406b80d9019e036c6bd8d670566215c0398dc908a628c204fc09f1bb6258404fc09f02861d7c37285330f0e35bc18b906521e90c5e316800300da30243738de71c0a386424f8235212606047108447062e0b3c6fb47878e7e028a097c0a30dca0b0460486e915520dca04fc09f1bb61b94604809f0dd20ac41bb409f88ca050c3af86e5181235d42b18567095a1bac374873f0146110486c86891afa000c3c0885d097615f488282b9013e19b409781810292365411a89e8825f1104036812f07da08d418b8df8813f01b409f8ddf21fe366407d831f013d1e0623286eb0d121a9434e86e50dce378c70085d7046a19b451441438286376c1f18143078e35d43af806d008e1a9434e86e50dd21e1c05185d7089628ac6be87810fea1c8c056817b029235ec0018a5920ca37042dc823513cd296634e83c70d4a175c3758de70d1216e460b478787c6050c3af86e5181235d42b186e714b21e1c22183df1aaa01e420a82c1071a19946978e1094b31b9437382a10cca19ec6f382a51c091e1e1f181430ebe1b946048d750ace12b402386e70dd20b041b986650cd20de433585b10cf629646f38e05079608d43c382d30ee61d8a52cc383071235fc710414382862586158873a828735d43af806d1812011c52c80a308960f8c60c8a2b0f021fd439180ad02f6050c42b8dc70efb0acc6b441439aea2964051844b00da30241f18c19008e1d7c51587810fea1c8c0568143029205ec3be88010e2e04fc37286e70dd20fe460a8d7900f600ac04483fd1ae2258483281729457)) (q (ReplayFast.packedGroup 6 0x108c12f402b8e2e036413d802b0fb6021c168816908d63d9a4f8c26312bf0d2c1b6470583ca0714092818b0e0a1304400470581b20a8c037827b00561c12400c1351ded1fd60ba81b4898304942608721826a3d0a33fc1950235058637e8566829b05340b08262898304940f2813501ca062c06c80071b0a04f4390812d1ed23d2479684c1037615d47b386ef13ce0fa47ae44c18316001c6c2804101ca03640e2806f06f21cc43778277013210ac08d87f30c4a16ac217412583ca0714151806f024a1304789827b01a628c2260c4c1019a034c71e906b1e2a200477b44c1838a0a8c03784c10cfe38f2260c0eb20d6130233fc27b146113060e282a313e219fc2604125824a267c7414721838a0a8c13c895f0983097c19687f50e99049607284c101c204942db8d531da6394c4008e91008228bc37745a585821bfa260c0e503ca04942db8d531ca620047488041146a09dc04c8127026e39b476a87211aa616dc0c5811b0242040407f87f30982189435885a5085d28d60e282a300de28c612f87310e9a0a2c1968216945f0a54215809893e301bc4af873104f63c52168c2a305a2097a3f9c02301fe0c6410741e583ca1fcc4f84a298b560f0a349c7a10d251fce11c83f11fc907960f28fdb0fe604e474f4a1d87160f0a3f9c1e51fb603744cf8f1902ce0dec000c27b054601bc3f980010e61213e01881c3010e213c12f495f80de09e40e1873083cb0a8c4af8f1904f6034c0f289f1045603ac7a68169005e021c38b842304be070c7f28a15807a01720f2cf1903ca3f947a683fd026a3a7a0f2c0d304f60a8c03780310386097c398874d0e7a0ce40f249f1847a3a7a4f5c391071e1ac24f3c041052a10b404c49e383061c7a4afc99f124f3a7c09a8f4c923f0a54377480986da0dbc16088058db2154437f4801854609e401a87fd83860c4c12f81e50e7a1d32241c0f309051fd614587868e630a8c39847f380d6442a045c06b01151fc60258a348fdb034489247e980aa421a3efc07118351f76222907e8fb701ac6b247d7855229923e9c0b520a50536036814c842f012c10b425f80de097a0a7c06d029d05460368150810f01ac043440180e210021e5c04d0795086602582188437012c10d4119809204621ffc07107fd100e0388402811301ac044426380de098a202c07108091f1e3fe87f08f771ff43e3479f8ffa1e7a3dac7fd0f751d4e402875280171fd4005473d8fea1cf2395c7f50e551c7e400871e8f1f20043eb477b90021e3a3bcc77b0ef11dc63bd87708ed31dec3b447578ef61d5a3d9c7b50f651e863da87a08f331ed43cc478d8f6a1e323e6c7e90fa51f263f487c88f171fa43c547bd8fd21ef2383c8090e0d1f0e40487cc8f5b20243e147738ee61f7a3d5c7730f591e5e3b987968f531eac3ee47a58fb61ea2349c7f30d251c1e3f686928a631e94298400b8e0e002a430c2b90c920d8c13a478780961e1a42fc0e30076017242ec077213d215602a905e8ae703cc2b9440d80f2103204ec0730139026603980988443014c110440f80f2103a209c0790825183e373860e8453014c114422380a6088a113c053044d09d603b827484db01dc136426f80ee09ba138c07704e109ce03b82728dff1b9437f44a78d6e129a309c6e70c250f4e02a83d28237014408d412180a20482032c04f00c9025e0398096812b01cc04a409b80e6026a08fc051023d0476028811c8b5f1ad42d744ab8d6e12aa252c6b7094912a635b84a88c231b9c30846158dce1852306c6e70c190c6635c8318863b1ae418e415b80ea056a0acc07502b1057e03a815e87ab01541ea43d780aa0f5a1e8c05507a101861fc8060848f01dc12341bd800e06f20e6c6b9039921361c99084909700fc83a480380a6412a3cac0071ab51e460038d588f03001c6ab477d800e35423b5c0071a9d1d7e0038d4c8ea3001c6a5474f800e35223a5c0071a8d1d260038d448e87001c69f473f800e34ea39dc0071a711cde0038d408e670b0438c47318e92097a392c6250ddd1c8e30d86ee8e4310ac377471d80a2062408d470b8c520a62384c70902ce059477b47099e2605a47a1470584be1d2c3a888030f561d6c38e82cd010e0de4390467f84f609e478a463da20e1d2a1fec03d20e90f662ba8486863706342b881b682f301541ec41618e9e1cda056c233046e3ad2030c861219e432415986e50dd20ddc05690eb0172091c009807110ae05e40ca8199145e299c13b8061000e18f469f40ad85661b943748377032a1b9c056816106362f141fe824d05661b943748377032a1b9c5e2867f07fb001c69f831f1a910c6e056815d05661b943748377032a066466d851702562ac20b0c0ad02ba0acc42b86e702e60584384898482c31b943748377033206543738cdb0a2e37ac1fe8160815b215c15986e50dd20ddc05c8179032a02b4126885705661b943748377017205e40ca80ad063619fe01d90c90e150c6e15986e50dd20ddc161831b1566215218dc85705661b943748377017205e40ca80ad049a215c0b9831b05661b943748377017205e40ca80ad018e0dbc86786e70cfe17e4530866505ca1c244af8257124d19fe33f8dc287fb2ac40b38d7686370acc37286e906ee06640ca86eb07fa336c28b8ab11bd60c6c6bb831f00b2059c219894a815b001c69f8d49063e) (ReplayFast.packedGroup 6 0x187c30c87a3122127c6100909093531a9c254870892bf147c467490d8dce1bba45ac305063122be1da84a8913707f418e487385b2245435e84f50dbd216e24884a6905f0ed42d7471b8e36243240ac6b90ddd1e8e48685ff8c6217fa3b8c5890c1909fe35c827e8b1b0bac1c0458b8d6a1c921a9c58d0b1600a216cc8eb06a61e8c3e686e505b2243438d89070d6a1bbc312852111850b66372877082870b640a147d581a21bfa3bcc7fd0af50d4e1a98709919e147c47546798ca2193c06587fd08fe15ea28dc65101950d4e1a986e50d6e1f541a9870911fa146c35b87790dfe193c32886e5102a01a43fe857b0cf21bba3fec1af0352032a3bcc6a306a61b943bc47d5905e1bbc310852f11851de635b806b00de1bbc30f8623082a241c42d87d50eae0a0c0ed81e3212221ca1a9c70911fa146c372835311d61dc6290851f1186233c30d90c48a3701b403885330aa223ac46f848f0a350d4e486891711860d4c34a86bb0db21b4446f87fd12250d4e48689110e1223f4372807100de1bfc31682c10bfe198c3ea84550ef21dc42bd8353033622d41be82c91136216c1978629115d249e16086628ffb1b9440087f90f9e1ff248bc52111d522be2118912909f1b94391480189ca1b7a3fec71b0e4a241a3fac2e507011cf6134860e8e131c2437285250e551cbe35a86ee86a701b4037835306c622ba395d0c5119d1c8617286888e3701c403782f48e1301c4035806f0a4e230c314861b0c4a216c48689070b0218043ea87570506076c0f1831d10e5174e3fd87d0882b01c4037861f0c2e241c48682f58b02180213fc61d0ddd001602587851c0e438c8738005043109f603980e50195079e173827f19bd07961908f7e8233012425887dd0e5e04620dac6b90d6a08320a6c58f0c19043e3148434819f09244d440a182060c140ac406781da019a043c20904160c1c18c40358c320792015c02b014240045308a35010e408c01a80d5082a3c72043cf51026e049c8128f9f0aea10540ba9076806b08747f581c100963f44811822f1ea208747f5806d01f200d4189884b2042105478e8169083e022438d872b0e7a002c043810e814300ac0f380cd0142035c06d80cf0e4229040038709100201cc0c4805105660dfc3998917028206ec23b837505ea1bfc14980d18d2a1bba050c0a103ce249c01582a9109e0874066806520e608ac01d8c150fea034460b40a1924e0aa401580a11cf63cec10e8fc9045e09f420a8f0e8143079c066802b014205344f885d2829b15d41bf818b0375028601589f103ce028406f812b1f6902860508f89024e3d0a050c1e70142033449382a9038a00ac3fe80d505660dfc0da818b029906d642b8e6d1e5a367c783821d10be3e441158a66829b06d40b1814c8ba7174c7b481271f6d174e09b81311e59079e4af81e702721c822e7c5cf0ba61ac24afc1e712be04d479d495f8056079c49380f105660dfc0c581b503760dd44af8174948304d47b3495f8e120acc0398917087215544af8183026a3daa4afc2b312bd1c2609681351e59079e0f38709109f290474147098056249c3848fc702663cea384c21d01da0aa488b87090fea213c7a481331fb11fd677b81331e25079e01580f1124e1fd473d8e530316049c73680511556079c0ba47fd81e20aa47698f67043a3fec01a822f0ffa09f413b8f21109600ec04c842f05660dfc31082f4872f0e5c1ca86b0924f249c7a687f502663f6a3fac02b01da10541bf818b0fe9306624884a4982f3c4c13e8fd8982b3d0c0688ef69813193c37f4aad88be0f4a532c0f51559245e028819501951f5e0cb811a8ee7186c30941e786fe354c2db82b3055201cc53280cb1d2210e4117895f03063b5c0f3845d1db23b2c2dc87d7122e09dc3a382f50ee619ac3204c07803a19fa5b6c6490c2127c61bf82b303160db438e80ff06b9257e15481c500de012c3938aa313e1053607d895f02992ade15a867d05e518ce0288632955703c455546858d0a1bba559c687090d2ac60cc836c94cb0dfc15980e700820a3c5324aab86fe062c0da4aa986c2032a0a0c2b303320502543c19903cd09f6017827c94e3192c0654a6780760dfc15980ed006a1ff413b8a6581320bd4398c6210ddd10560769116805700ac7e984151d6a04d47aa4415a00a29948028731019a407c154899f08291cc6802901f0552267c78f87311fbe059c42783f11fdd1cc680282a90e6241d2399c19500a21cca532c22b045e1e9c7f74a638b620f4a20acf1f01aa40b420a9027006641cc7aa803d1fde09f613e87fc8e6300f47aa8fef02d2213a015c02b0e62298675681351ea129664f583c28e631cc451acfdd02663d42398c7311f3e03ac3a6c71d002241ca398c1271ea10e8e2308a3483cf0b0483e41e58b12184a043c3a303cd00ae0f282a500de0714015827b01a6097c3a6828b04661cc41968786805707940438f0f046629640158139133e39ea52cc0e51e7604d488b8e7a810f021c52c81331ded2966043899f027229060998e52946b1bf4168484f84fa213a518c2ff069d28be20f80888fb70f0c312843283cb3f2c0f290008e2f13141e847058d021bba260c027078100ae0158fc688471acc37742d18582199a092c5a506d9021e0f282330057049439084c1024a079438280f3038a0a8c400827b0056)))) (q (q (q (ReplayFast.packedGroup 6 0x5b404a48c9892e0e6c35848c58a5a2ea245ec6b920ad22b61b680cb104706cc41148ab88f61de2411c47b0af520664558819021a208a455c10b021221aa454c6e90ddd229e36b86fe91170ea442cc5810b35214e1d3859a906b062c67a48318bf6437c379482d8dca1b9c051866185821982415c6310b02237c2fd482986124242413c5810f6e1f0c2fd48258c5e16142fd481f8c52024c14d481783be0b1414247db8c4e1bba29dc7b50fc9079603980770c4e080414e416b80e601dc16f81f5052d01a6034816b115a206c40f8523115505ae28e88aa82cf17e4805407d8fca1eec18f85bc80d30794034881b02ce05ac29d807d216114ee40b84fd0a5a214a03ec0bb017201f20b5cd851036301c0b588270a7620c412b80af001e01dc83981171e4e04d4732453b9b0a209c05780790042003c03b8035105620b485884fd104a41cc1e1811707523ca409a8e6882d7222c6c28c07017602e4414814702d601f4858416b80ea01cc6c3808500ee13f40b585750ae2229c29d87db118a22f412b81171eed1f6e03c80730042003c3ed84308a7702bc007907300f2008403b80750bee00d46bd802b078622f408b853a905702f405d807900ee1a7c36986d11af920a605d80b906ee1b4485884fd1ad1059e0348d8111ea206c291883480d3360403481659202147447a40699afe01a2091c1df0b4101a6091806911160794603816721720594413416782ce360c41541679116079460380bd017602e405781b702d6051c1bb88e702ce23245b681a1021623c4243846f1e89059605e80b900ea235c2af88a8824701a40f28c07017202bc03c8021001e01dc6bf81650246239c41488d711de42e401a88c9036e0f0c47481a102160ea47a04123911601e403a8077005602e4057800f0a2e06dc0b588171062048c01a831d07020924043416b80ea01cc6c38d77063e05ac79141658bee059c44580b9015e003c03a8165102e051c0db90731b1a0c7c6bb416584ae02e405781b702ca35aa0b3c0b9015e21640db81669b2311ac3374d898cc6204e37f83768a7701cc03a81451182145c72e8f7d07d23de20a2c1451e1210647824145883610747d440699afe01a2040c0bb01720dda03ec6d106ed01a625680bd0172157c0f28c07015e0084007807507a241cc0db8d89022e3634034882b0a6a20a2034c18300f201cc0348077028e051442c881311ce14ec0d08f831e063e247c3825304aa01f404083890e0536367b981391cb9362608b8f8f027239ca454c147114f3dfc18f8fce911702ec00f82210bc608a2340c681090d221e179838083cb0794447851d1125207627f90b083cb36044538c07017a02e401080751036207444781471b0a222c44384fd21621b4c36881791152159c2a081e51fae12bc7ea4887910e206c40e8147015e003c03a90730216390c0968f229b0b13ec3954d819b02361419a881d0a46223a6bdc07900ee00d40398021001e186c6bd4b6d8c2e2db26c3cf01063e3c2a6c2c81b066a224a6c0c529066a36026c1c5251049360640e8d7f80e601d40ba4d7d8c26185430b86669af70f0c21a47678f7a1d9a6bcc07300ee0b946b9481b80e601d46bc412380f201dc03a881b006a20c412b8f771e72048c7e2481b903609dc007801f00ea083c41681e31e6a3f040918f7482d705ac7b94d6f8b0216720b3c82911de095c0b2c0771ade05940b381691e7d05966b7807300ee3bbc0b28f109af306c40b94d7780e601d47e18f3702d63c2a6bac7130cdd35ce311829a9ae3095c1aa85fd0edf1f343b74d6f80e601dc03a8f0d1f8a05ac79c4b6d80f201dc5b64d6d843a0e026b5c51d105535a629688c89acf121c2194d6580e601d40b94d638f8e20326aec6490d11282630f86ee83af28241d389f683ab07540eb86b0893f110c1c483cb093e10126adc447071216e41e54d5980e2111438f4d578d8a1bd26aac0f11aa7062c0654d51831a032a6a7c45f07ad0abe15782871a9b07241364d4b83160acc1bf836c942b03ac50a4d4989ee216a2cfc5810b3d351e67a80cb00ea0d726a2c41b08323bca6a0c6711a7f1c4c3ff4d3b9eaa3d642fc8f4e9a73117c37f4d3781e6039477c4d338a2e0ffa697c3ed07d23eaa67dc5f91e59190e2fc864299eb01dc15c80ca89a7424c2698cdb8c36183a626c1031349307673a85f91cd9306e17186290c7b023c14d425d85460b3431e825c982f16bc31286270139305615181c304f2097a555c0c9016e088c009805c94cf063c07e811c94c312ec520c45d07ad245622b8914946b0d6c42e495f85260be6073809885e30be405a82f09227024c0bb4141870205042be48fd8afe1672475c7ad0f6d105631886f485b3105447582d90a3a23f216cc2d9122623ac27e895e93530ae41ba49178c2e1bba48ac39307a5244625289078d4242c246fc59b119f1ed43e843c583b642421dec3bd002a0f12074c0e901311c260218425071a0efa20ac4150e1121ce2c087b50f470ea42cd472b8daa42c220ac4a70d420b64858891285b3105446782d909ae129c24884e111bd105627482d9882a1fe416c89150e371af436f44158f46241c3e7871b10e61f3c20a86e711d6147c39548c3860a0d72439c7a30dba17b23d1c8730ff2245c46189110f9e1e8c3974911935223ac1da895e8f470b6448a807100de) (ReplayFast.packedGroup 6 0x36ce35e8daf8d862b426d6c6c51b6504660c281188003034c00048e78306239a6aac2b31aa9033e07a80ce8fbf111c3ef47dd809a1f7267bc43b1bc11f4e0ca90e48e5b039c3e94007800e420a16cc06d0dce01c46db90931b6a01bc6d7872d1b5a33dc6df86a50d3a0b62190c6e903220c823b8c6190ee104160c981049b3f13e46cf4df9808a0f026fbc38d09510b662dc85d705b137d616183809be713f48584df18d821b7a34bc1df11f908fe11f86969bdf11840cc86fd0ac525c628f852d0a5625c26f6c1371c8137ae1ae8287213137a62d08de78a7619c2045c0d50882022a6f2c6b113d6378e2c98028951b1af454686f29bc30e1c20c83fe9bbf0d741bb4aad8b8e2ab2082c1051349377607580649bb3186c2ca840b0c19375e02180949bab395c0968f309ba701b407d81810e05373e01f90729b9b03b448042198b7208626e0c0511b820f7c1f18fa89b970f6c76e4d938382364a07cc56f0abd00de01b80f89b931aac2544dc78a0e14146e2c4910951370e73f8e8507b63a026ddc2a51b753706028804f1cd236f61ed8e6e9b770aa4754470f8e1e11c26dcc257209936ce31a85ba9b6318d46ab4dab8d5e369e35184d49b430f7c7d54d9b838a1fc26cac6230ddd364e116863a9b0f006c00686b70d6a0f0a030c0610b6d2ace769841d1c7d28a606080b10d0617d431382f28fdb01b43f6469180360034514468d8d221a342594a2f892222ba487c6bd0de524263148093086d24160f185a091f3188430b840e91a341643ce48cd919a2242451c3431071214624590ba90931acc84547af80aa1ebc420c3e307d23d6a3d7c055009e159672883db1c9d1336028804f1b35044e3d7805500a2044c1dfc3e3026a04b4795411380a601440278d95099a044c27c87af00aa013c1df846908de21042b288a3110217ac2ef862111320f243be8d928acb045c2b2484191c217ac2ef8ab28acb133427c87af018602fc02a8051009e39cc73585650662214437e8e750b7221242f5890e877f0154028804f1122236408b83311cd621141e485e311f5044e3d78051009e006c0068da1145e044c1e183bf1122232c48288f8877f006c00687af145e0f0c1df8051009e11bc46885eb10722104482884691a3014402788d111462424482c3a9063e39a2428c5e30bbe21421dfca2f0d660efc2ef8331119b11bc45143bf8456006c00683c30bde0efc4828331009e11a41d488810ed61cc21dfc8cd1081044e1df87ae8223044c0888702877f0fa41df4a2f8bd2361c5178844877f001c00d800d1b4e0f0c1df8da98bd236326d3c12d00aa01446d2c3e31f490efe00d800d0786360c1df4da18f5e1acc0298051009e1d3c6d083e9025a3e5c6d1cd7d0ddd3686029804f00a2365673181271c9135f600d800d0b4e0f0a106c7db0419133626687af00aa013c6ca8ee107c640f2517c5e510a311bc42844cd8f5e36540288055099a35f41f68a2e9afb22241f08d7c9b0f176c2f28d8708de228c10a890e9b3f1b546cf4905912a08544824d9f80aa014424884d0919b233410a88849b0f224410a88fa9567210c444821511b928be02a8051009e3b8473984af1da11ebe3d7805500a601440278d95099a28bc7708e731d4a3b4418f84af111128be3d790b10f5e36540288055099a030c05886d30da22acc6cf85eb090e361c51788989b3f210c41c8849079235f2559c0c30162014c11b823d203a2acc8044d95818602fc858872b0da215926b5c1311cbd1ebe3d78d951ad5366e6cb8d9b026636760958e409b3701446cb804f1b33397c0938e449b2f04e409a812d1e49365606180bf0ac535ae02787950d6635ac6ca4681818602c43404d9580a2013c6ca4d6b8162030c6b54d959f7604b476e4d878b62030c06080b100aa014c2438667203a40e42dc9042945f014c0288a2e9afb015402980511f660c7c80c4b6d801a00643128629041d1ebe26b8b6d0f5e1acc3728d8d00360034377831d063216a43578087095218a41e047afa172178c2f585e9018602c424380bf00aa01440278d7d03761ebc6c38faf025a3b323d7c19b00a6013c46c88dd11b615b41bf87af049e41640ed88fc9b0f014402783c91132045c6c0ce6f026a3cba6bbc843022e20e25b6cd8716da3602603c1bb1af92db66c680c30162179424385db0dca1acc060801b001a360c1df8c070dde18643318b6d1aed301e029804f180e3a826c1c6251029360637286b31b061c146c04d93902a36366c68327066220da6c6c839067a21926c0c01b001a0f0c603801b001a0f0c0298051009e36026c1c01b001a0f0c06180b100a6014402784871b05361e06180b100a60144027801b001a17ac2f484870786360e6038d819cde3a84761831f110a0ea444a4c0780aa01440968c071f5d35f6028804f1afa39bc0958e849afb04e40968f8a9aef224429288849ad71c142434d6980a635a411e823b1fc135a6029804f1d3208e474446938d961a4c85d4b6d80aa0144027801b001a0c7c7378faf1f7a08dc2dc8b6d0786301e1ef8fa896db176c2f48848945f407418f8fba92030934032463b854a1fc20ecc6ab0d5e076207cc0d5030605a428b8a2f0c7603e247ac1c104330ab410c48f1807e018a477c38d081903e607c8169029d23a60e9822091cf145c0a848df8092061439348d781ca)) (q (ReplayFast.packedGroup 6 0xfe46ab4a0f9972318c5408bad197e283c1d381e31c1b08547f14d578c723d6486f8d5692e30b9c064815b1c2a3c2a49ac52118c5233e58e8b1315f22c547ac83a71e11056e4b882e1126a1884710815b119e31ac310815b119e0b841948e0b973e14745d0415b8c423834705815a9c1b0b943108e0c9c4324d4310897105c22c3c74088cf1c413a061708b0f0c420de403c82e51c0a3e0c710493592e20b841738e81089e24d41948b8b0a422e7a765c48f14e524d65878f73126a434c71049798c461c824bbc9770a3a148c4bc4977993614a44bb4e1398461474612497185c225c47098ed91855384e17089711c263ce2740cca518c314846304e13867625c2635cca50a3a32c24b8c2e116362b9c1708e8091af3d6486f8fde91570c8c5e2447d8a3e33fa170c2e106c611f43748e1505ce18f6310842288fb11f44b882e118d6188431e857b11ae22aa635c51f0a562e3c60f832f18e51f5631188a88ca3187c397447d85c23f2446b8e7319be0e343ea865112fe1884454869b06d6351c23e90c091af188446b8c0892ff14b44bf463d8c4239cc37480791152384c1b5869506d23c0c31e47d58c421f5246bc69511510b861708ecb0c42104c00a8623004e187c107838d11ae31ac0f183a91e8931ae28f852b18d5235e17086230c4214ac46b4f45821a3d1a765c62110e530de1948b8e930b175c2f0822085c33d5429682e1186e25c428f89849c5f36d45794985966a33fc4c290d31c5d383e28e8984986f0b844f6c51f0a4a33924bfc51f0a4a25fa46bc51f14dd0b867aa82e0919f25c48698e0e85c31cbc7e589710a5a0b8446788d692e3113c7e048cf87f225c42bd85771156135c06480b71c0a27b428f8c37152a33c44c388cf036218e417785e119f130de38d87f920b20cec76581b1186d3b2e7078968986f222c61b49ed8a3e341c765898892e3147c29589710af631cc0d88fda9303147c2958c7491af3f2c296887308f215ec28f8981167122ae739807919be079c00a80e51152235c04a869b06ba06a44554981927206c473d8aea90e7147c7ea42e19f9614b41fc8fc31e8a3f9423c857705c218b422d81e70126147c4c085810bf621cc3e842e189ae1c8434482e10a3e3f4438d87f920b20cec61b89ed0b0207842ce4fe585ce113c22d87210a3e14ac7ed8fce9e8b3f0c7e5852d0a3e14ac5988b3912722bf40498479086e15dc1cf84d71e8a21627e1cfcb0a5a3f0c28f852b1a0e262463a84790af63b2e0d88eca9fbf18e436286f29fb70cec60f4fcb9f963f4c28f8fda9fbb0ca45294fdb8a4a3f661948bbe9faf0ca45284fd58a562bf2706c81f04ca38327e9c5250a3e33a27e8cc3f066e286a7e7c52b18e53f2e28f8525165d3f2628f852b0a4a31a27e3c51f0a4a33aa7e2c51f1a0d3f0e28f8b3a9f8311e41734e0f88f2383c2bd837f1c113ede36a86b09c1f337c00a8e0f104602527d9c52d12813e7e2958974960314ac58048cf8b02078c2fd88cf1add3e5e29289528fab1ba43ea4f918d7e2b227c7c5850c7237fa7c1c4790af621ac7c18ae69f130c8c5294f8390463e0a7c3c2eb0d113e0e0d5835f01953dfe23c857a9efb42a41c04f778da21bfa7bacba7064630a27b9c52f15f13dae1948bac9eb7010404e4973804e00544b94f598b0a18e42fd4f558d6622a24b9c39b071a16bc2f3820692df25cc7aa896f0a4e25e27aac5290a5e315a4b9c52b0a4a14b44b940978082025a4bec97d0a5e31827a8cf3918553b7676e8e829e9f1d9c18a4f4d86462f527a4c59b1e8b416c38d4f4388ca15da7a0c333136538162278e049e7f0e4c22b840e937f26fc4e389c11e7718e46ab4f3986462eaa79bc32317913cd64e2832b159d056e37482e505320a6c704891f19be1a6c012835d0322056a31ec1430c7a032a796c6e50db21ac2794c6d30bad3c9636d85d69e471a2417085f09e431adc8454f1f8d6e22a278cc329067e277278ac6df0e361b043618bbc9e270d1c61d4f0f866a2b426fbc0791bee00a2785c0c706e90ede1db84a89e131f443da88589e0709947398c0919be0d5c1b5838d1a8e023c23e84369e0306c40bb4edd86763b661948b769d970cec6204eb586522dea756c327179139ce00d8e729ceb0b7c14f4e0d9cea0b947068e090036337a748ce2716893a163e187e09d072b9c740c32f157d38a67148aec9cf70cbc5614e75812601e422d8cdf00360e34484847d019605540c581729ce7030c66f472f8dd21cba706c09300f20b943908e0908423832736c6d50995395e22d82bb1cad397e36b85d69caf09d40138cde9c5f0cec61d4e2d8c6a2a82715c0f3090d38a61978ac49c4f147459c48c99192337a712c7e30cdd388e36286350de5388628e8b109c3b38746604e1f81ea0bda70ec6351975386e31886391a2932f6318863919793866014830d1c2f12643584e158da23022300c5810c02222a709c0d11811384602283c29c1f11e40f34e0b84ca01e41728e0919be006c1c68e0b1c1b10dc23e8aa89c170b947048079011e2aa2704c4751c0b116c34448ab857222ac67a4e0386462292300c8cf0c0138063178cbe9bff0f242dd4dfd87a2175a6fdc4d721611f363188aa087731f3440786f484070ee410185ae9bc30ca45e64dbf9a3a0ca45e842b7839e0adc13a4db786522e9a6dac32f1595) (ReplayFast.packedGroup 6 0x33f42d087b50ea941862c286cd0c5e417e10a85bca0a72b9c1968abea0970c9c5bd50478f7e1e341fb50438d661ba4820c5eb205922be4578b0ea0731ba4740835d0046009c24d81d4a05b18ac37744cf899e134422e85628eef1c4c3bb50278202047a812cd3f0ce9408e1638670a0430fe41cf842ea03f081484850199622147c597500b99460b2453a50099936010c0ba48af915e308a800c51d0a4a329a4d4c9a906b93fee16486709fdf1eb43f04f598c5e34620e5c1cb1eb231527f5c7e120a21be2345c7e30fc21f3c828868a9f9318c436486f298ab3f2462a4f418b1a274a64dc17102ea039404c4c559936149c28e8c549937315c2908c9a868b0d141978f40868b26c41a28aba9fcb139c5ea4daf8dbe1c6c6d74fd9865227527e1cfc3168a139c58d4fc389de13a45884f4589d22e8279cc5250a3e30d219bc33706460c944fa4f3586760cfc19489ca9acf01cc03c80af017a359a78fc51d1945007e03a801f1d0139b635e86c30d7e2fa270ac2e71bef116422d8f769bcb0cd45614d75866a2b126b2c5850c5e17f26abc6c30d822b0257bcacf065a2bda0e5c8b5039534866908b3b0a6a2cb20e5cf5903963332690c53d0a6e2c7a68bcf3515ed333657e8df698fb31a40c5817095fb149c28e8afc98f702bc05c81bb1ac931e6185802902af055c740430b86160c340144c71864e0cf44e54c6f8d861b045bc4c6d837605ca209c33906820c9c5c341cb8396104c1b18f591c2a0c8c5044c6982e205d407281ba9413149c28e8b8e866f277c19b8b86921f0c9c19c8b7c88273d64193841291831ad450448bf864e22922c3c32717a9072e0e58587117e23041a08c7e918342e42ae48bfa13a31e483445878b0e31a2412c32717e9161e41283b5121e0d0463786510902147429383bb07660ed435a86e918e631c445f88c1217218c42378c650a7a137482190410cc2128c2c386d318da3792637c825076a31bc487482598fa0d0448786511eb231ec6378631199a14f4363882499d335d44074ccd98fe30dc2938c6498fb14744874c7b8a4e31c2617c2c9185d31e635a86e90e0a4272487c90f18d131d630f842298d33d6463a490f921e319e1938bbe921f243c1a083b50dd231fc2d38422921f31a41a086511eb2243c318852118fe30dc63385410d8e123c379880d17220bf43e385850bb631e2487c52118f917fe31887f90fee1f3c82885ff0a16243a634cc6919c931b618686b098d33d6463d4c37892213e42524a8d988e0ca419d8b7c91af117c1e841cb839611640cc856283970c440e548af86462e7a26fc2790ce1072e0e590931f860fe426f8e6d1e3e176c63a851d0a4e31947a28c6c89bf056c7e181cb09be1474683877586522f2a26fc5270a3a1dd426f8c3718fd137e1da8dc50c62137c364832919a614f4412c46f2135137e5e48baf0a7a137c5464775978e0ca468141cb9f86056c84986e907f222bc0e584231cda18941738c75089e116c2ed841305fa1b243ba8ccd18d2338c23590b48eeb14844128c7888272efc2908b908397072c692832917ad072e0ad88af11ae33a42488fc321260fe429081cb05ce104c63f8b91018e009435e82fd0236209426a86db18f1072e24886b50dd20fe431283b50eea0edc2d78d2105fa1b2419488251a2e177436d81cb040d34861a08bd499d33f6467448d79f86056c457863107f23482412c8250b0a235c3e885090f8d348669085dd1aae0ca41928a249aaf2f548238aa09a43355c79c8329179d22be3748ce70a4231f431284231a420ca45e947758d5622ba345c6310bf61a2c37a475585921d543ba828500f605dc0cd837c9fab3f6c7ea4f598d6a3d627edc5250a3a32827eac9ed195937963748029061637927e8c3c91b593f2e23786c50c6a14f484d4d7588de35d27e1cf4d0a3a3f061938bc49f070e342094f7388b61bfa736c4911cd931ee2908c7a915722ac61d4f598c4a22a278fc6251e3d1b8e3718b349eab046c26a4c6f8a4e14746374e0f8a52383a7a6c32717a139b627c8e6c9e8b14f446b4c7f9e8a148428e8c7e9e8b33a42938c728d1f1a3c18a4f399e7214746928d571a2d3ce667c8d571a0d33c6678851d1a1d311e7a68c469e6f3cdc61f4e739ce633a4291898c9ce7147429489869bef2bfc642c521165d056e64284130732005401280271ce637dc0ad4f0b967e2cce28e8b329e072cec28e8b469d030d7415c826e99032cc428e8b3c9277320449d8523165d320628e8529127131d6640851d0a4e31d2710cbcd0a3a2f02640cc810a4233aa70ac51d0a4e307a706c4ef0b3a36de82d86de997f25a428e896a990b056c631c6b7141f18844544a0b864e2e624b9c6db0d6125c619a8aba92672d142948944919f233c4ba85271319233e297852918fd1c86688852719090b861708aff0a5e24ea170c5270a5224ca0adc15b08261c84170861f12e50b8617088cf18ba1c8453d8b1708260e3400a802705ce032465a820f03c625c466185df174e32ec11485eb14160e9c7064971919e0b846db8b168e430b8446782e708b6113c58b86230e423dd2467c8cf02b718847aa815a919f056c17083f905ce104c227845b1c2a009c00a85df0bca25c44bc820f119e0b9c70a82e708b6113c4bc8413071a179406485df004e08a42f58a0f18c6327c2908c5a98c7))) (q (q (ReplayFast.packedGroup 6 0x14c6374863d0a6230ec65083a9152233bc0ed81e321222cd2298c755039614c42a286e90c7a30f41968bc68a8b18c444587b720b241443f186710dea1b1c6178a828a631ba431e84170ad2058c2988c8b1846328c3bd900b0c6219c43f18feb0d1641642a2885907420ffa3aac6e90c7a340454b8ca71882341444587b50eaa078c458c319167521ae2b384730af91c1e0e58593836205c21cdc5810e0d033e0d8909107020d7c12480cf05e6434c05b856682af0e6c0ab82c5858a147c63042c59f9e32920abc36b02ae007c08e836303961b4437484230c560b1428f852118ba29b45c588b918a61b3c33c848f0a66410c4fb811703be12d44688d6e858b1ba4211862b077a126c29583a9183e2e3c6328a6f208627e408b82c50d063e8224dc59318450e6e1cd83630936147c2cbcc2b065a2eaa24dcf3706322ce21cdc1cb02ae007c37486b30da240e424d86b106c60e6c00c800d0036165c459851f116222141918c8110d522ce5a088b287371acc36883690dd20e6c3584b41865a22322c9c32d173d0e6e0aa86b3003e072c374839b0b26165c00983c3168119e633c86fe916f380c45b4c79891a3b2a2c9c1cb02aa0c342c98c790122343c2aa87fd02ed343e37f857b0cba1ff2279c48d091e325a1cdc9eb073613ca640d0910bc6082a5a0c4f31bee337a24dc1550dd21a8424d801b13d60e641b484f3861a10c40b6808d0af61554065430d88f611cc06541cb89e6072c5a0830d1a1e36fc27981cb16820c346878319190136fe1828c819bc22cf25a0cc81060a2d0427981cb19e1320627981cb0a3a2f045a084f303960c641948c8099e30cd41a08ac6984f14946134b4189e60c340e58cf089e70c3427983051bca3ab46df8b409d5b3f7427a8eac9fbb43ec87b8ead1bca3f740f1832917ae43f635e8c7ca1f73ab46f284f3060a35d287bd0f706823ab287bc4f3060a379475683631c513ab61868de509e60c142c38b449bcb3ab41a08de4a1eb078c7a7859ea1d326dc2c68b189bcb13cc1828ead0a3a3792756d0e9061a3ab2874c4f3060a0c347134ead8a3a3ab2279c4f3068243a2279c4f3061a161c8744de38db61ac42c8c5911bc543ce31882c90ea61bca878c6c320ed43a687484f3063235d2877c3af095143a6279830d06322d12872c4910952438602283c1004e082a86fc6c721b3045c85b90d7935e12d2279c51d09e543464d1858d14f9433e19a8a4ca183077c63e4971868e25c2279d0c109e64364860886321b2433c1b190c121ae2a5c5e586c321a1436618c8de52181435e35e8fd721a3078c63e50cfa1820c6475a4af788262bda860c51d061a0c6485acead167142ce19a8bc4a13f1b043618baea13b07ac0fd8028a1330cd45d35095866a2dda842c9c70652278283bc3c518f9416e628832f17dd1f1e17e86c90f8d412e3a986f49f8f147c54a4fc18c623f2486f85fc988f311c5a24eb595d60cec73d4aeb9d6a2baa7dfcf3716713e4e5e38a0f171d3e262ac86fe9eb309e48414f4d9a06283c6394f09949a0ca451b4f03865e30a2710cf092105358e070866d054e16d2673c3351411338628f8bbe98fb1b7c82d8d6e98cf0cbc5cf4a09868e2dda186c1cb14120c345e688b5064e2cf2588c51f19c10c36504830d116a3d345a0430d861a282445a90b916212a165428ce69623319c588851f1c412a1628f8cae94d70cc44f7430d94120c3445a8c670a422bfc1938b90861b29ac1b1858114121ba431e88b51ac6319c1868a8514790c3650488b5061a2ec41938b20861b282453586e90c7a22d41b18d6318ce15740e586c70a8231f40f1830d212a18c457e8f9317a531f65048a6b06c622d46b186e90c7a319c2a0855d158a2d0c63e863103be0c344de81170bc619847df4c6798ce2cba63ecb211686421463e4d6397ae0c9c5a34d319f8e32ca0abc02302ad31f62a09098950b2a1454e8c3114a51d4e2c0880b101e41643a987cf0e26167c14285fb20ee19ca618c6c7091e15046b14a8b9516147c53b4a6b941231f46188a3d1f1229aa618cc31121e34c2618c58116fa30d46188aed091e1b3c383c1e305fa1c1c3db8d6e98fb31f41ac83189c372bb4698c32d1589239628f88e49a4701e46984b118a3e2c4257ece1b1eb2348a504ca0915fa42e42928e21864e382a667c32717512bf650488b5217241a2504c1cb141222d464083271c41282657e851d1f822bf4781851d20961ba4667863d064e2822667c53d0a3a0c9c5288bc703c6423c6674f93822e178c1048f92a0970c9c5d74f0395fa412c28e8327179533a62928cc495fb412c3748f03116a3484674863d15f933a628e8b35166e333c3188ce89e07412c45a8f029ac70bf46b1412380b6411c0914a678f1a1efa464c8c908610c36533811f00460c347404d639ac63f2284cc631212b1bcc847c5191add423685c8c54999f26b466786310df141de03d839f07f241da408c8110f6611bc2b650878a3a149453a50858d8e1b2456043b98772420a638c33918e1420e2c085fc8507078c14190671add41fe0f189050506419e3ab87c0a0970d8c8254f1f8a4a3c7a64ec5251939412e833833920ce14748255067916a419c28e832d158541a62929068993b147464e507d8a3a327a83bc465086141a628e8b0ea0cf1474575481d8da22072677ccef1522) (ReplayFast.packedGroup 6 0x1a2e1d6807b0d1611f623e851f0de60ca459b87cd167511f6784875308fa2afc3838bac88fb1b0c1948b19163a11f46d74753961e329c383c1e321f91a2e1b1859e875b16040e5859f00f61ae43458a0f0ea60d8c383851f152e29bc1d68f488e0f147c0d8858d066a274c3838bca8ea7072c0d8858d0ea6293419989a28ea7072c0d8858d06c60cd45d689cf0e0f1af4860468b8b3e01ec345833506c6147c379cbc70f9a2f2a345d0cf0d160cd45d48363175a1af438d847d8a1e11f463e468ba1e22e7a2ffc52b171d167e2ff859f060a1bcc03d45ff80f6167c1828edc8b3f167c03d85ff0d151be64318b348bff17fc379c51f1d691a567eb8a3a8d1701ec2cf8edd0bff17fc345851f0d7219ac295832f1f251a2e35c8a0f18ce14841968b8a8bff425435c851f141e14ac60f459f8b3e01ec2ff868b0676147c73d468b86763a0a2ffc07b0b3e17fc28f8aea8bff3b64573459f80f61ba435c902d19ce167c28f83470bfd19e684e90908bff310461d87cd1879167e673859f0a3e3c4a2cfc1cb19ce007c2cf851f06d60cbc44690770d761afc84f8bc30aa20da41868d0e8b3f147c8788b7a8a1f18c46a0871a8a1718c4338447d84f217fa067c48f214501ee03d80cf08fa1a6c50782c488fb01ec06783050b3e0d8c284847d03960d8c1e2450999862c6c5d58cc7194a332c2c086c90c62142c28785091061142e31887c70fa220342fd850b1f91167e182853189e63d4428f8f3689e72ce428f8b1a873714ac58b40cf83963614067415780b63a52067c157019e0c140ad839b060a0b221cdc51f11550b2628f8b3482b73dd458b40cf819e055e1ac8706819f033c18282fb0a3e16040ad8a8302ae29420adc15b0752043487a415b8b022c7c561815789161b3c1b8888a819f0c140678a69146e0c8c52641558c5e37fa067c8af20a60ce46108b77091e0e6a03dc0cf00f6126c162407b819e126c14284f300f605540ab851f2169055e0e58ccb194a056c2328479198e18c40ab415b91a6072c00f90d30a9e066416486212152056c344808d150d13ce142807b0d72283c0aa81cb05920f1628f8d071a062f2431883c508ca222c26fd0591c490f1686985331f92202c82c888a859329fc6658ca51756331c31882c908ca055a164c6310b02434c2998fc11f923fac405905909be35ba03dc15509e611f40aa84f303961ba41648621102a056c28f807b187e2a546838b3903c60ea42cf87b70f8241443ab8f3b102e33e42f08a1a859305542798fc702aa13cc1e285310a3e13cc6838b391a06078c1648631075237a21e2cfc70a62147c6838bc9078a340a298c51f187d13ce66584f318550f1636483c489e7330c6528a7f0dd212cc6638621102a0ce458d44b3859218c43458670893736140e541578d1619ba0aac01f03961544402836b0db20da431683631b0a055423e81cb003e15441b586d906d2201431683631b0a05540ab851f1f7d0df645b887a82af072c6c28363100a18b420b86b90a3e3d3461f8a950592379c445415594fe234c6158679061a331c2bd82c9033619c43bb837c819f055c067815505890e6e367839a82ab05540e586e9084618ac0d8868307010a0e0f1908e82ab0554141849b0a3e30841968b9c8937147c24785410a42437c5c54283893614ac5c7832d183d05560aa851f126905564c08ca6819f055c0e580cf02aa06c414184790c4215ec0cc856701921164230845d085e10cc0e584790c421a241758a0f0d2a428404883c30be2009c4c24283850a055425986f309e60a0c2a0851f198e2eac31881170a611bce6818631194a334c24581cb03622f2408b85310a66140c2bc45318d8e435c379415582aa0a1623e8cc282ab072c37485310c4220540ad86e90c42205423c81548507147c64b41558506147c03d8a7f02aa2c6a141c07b152a2ce40aac1e3050605540b6857b0ace118434482c31ade419c142428386ba09441414531896614c428f8c3f152a334c68182c90d8e18c437c8b3903c6412a37cccd30d8e2a5461f83c58c620b2437a83c50ea5150e36386c9177514c664b8a7f1856331c3638ca50a8243cc0ed81e321222c6a259cfc51995056e31084790866056c22c81e6819f072c374863d09661c1c0aa85310a8a033c28f8c93174e1b1c2a0848f21b1033e5e28543019e072a2a2cd010a3e3312298c6e90c7a160429885450a3e1be464a8ba90d8e15042478117096a1e743f782fd019e2c6237cc1b10c621a2c346cdf50ce115160d886e90c7a15143468a9319a22f1c363848b0736033c59b468d8c62222c3db905920a21f8c33784650df214cc8694545991629d46518b9f0d8e15141938b0e8a8b18c41c090910586076c82545318a62147c5408c99175a123c367839b019e2c72298cbcb19aa2a5c65386cf09160e6c45844b38dd218f4298851f0a8a30a46628a7b1982324c2a0848f0966076c0f19091162d12ce64986c714f60b2437b880b101a203c82c879f0e26168425983db0ce9151628f86e90c7a15143468a7d192a15043bd908f03b6078c8488b188ef7325436386f68d1b160428f86310d1619c4337877b18f229cc36385410de6202c40690590fde1e7c42c83db0d191dee3aa82c918411a2e3188feb0a161a2a3aac6310d8e15043798feb1016423c33887cf1eb11516616832d1759)) (q (ReplayFast.packedGroup 6 0x27d42b889f72161286e0ed85a0941f2e9c28f8bc493f306cc4d449f78da22fb44df864f868e2e0a28dc64f0a3527d61a38bec937f06c44d9c9570a462f124d4c36706ca032a4d1c4631e4a15724c2c0c5018e1992074c5e701d110d603980790869038e071809892e306c42c64707951a38a2209caf7082625c22eac5d50d611be60d6838085df1be438340e981d20bbc4c0c20106391fee1dd87fa926b12544d24907832205ca396c18713490cde24b839c85df1cb419b40e98e5a03a417783369157081445542ef8c3e1ad445486ef0d52407c03182ef0e751cfe19a89ca85df0bbc39f490384ae0a0247bc05b07e509863af82610e75234e1d984930951191e323860e91a31b6c70b434d80f20d321b9c5850c7235c2177c37305660bba396c0e90c3e1ad4377872d0d6a187c3778177035a019439d88570e7f1d7c130d0eb04c209ec3a8472d85ca4152387c1c904e51c26198833d159d19f66ea8135024e39c20c7c18f01fa046a328c1911349176680d8ed5046a40ba1a6c38d00510b7633482c10a7d03a6074861f0d6a265c37740e98c3e1ad445480e8826f12342458bae81d3194435a861f01d21bbc37382dd10be1d2c2ec86a7069a0dfc86a873f094e0c4c26b89c7026e27121a6c6510d6a187c37786a50b5e010c41787f50e5a026216ec6b50c3e03a437786a70b5612a20e3c45f09a904de38d87f720a20d041a489be81d3187c09b85d90ca2217c33586b50dde1b9c352874b0b5e010c38485b70e5a01c40e3856903621fd41c080e90132084416e867d00c21e0404f84170ea2362c2b082230fa60aac0d28743069a012438741c790be141c3c88fc306261cfa09bc0410ca2217c30f86b50dde1b9c09b81b10fea0e0410380e9004e071c869908100c104de35a861f0dde217c283873f026e1e42431c86314890e661cc840c917f12a445cc6af06311be62778f448ca319441b746f78dee42dc37c40e988f203a245bd0c90ddd19a6160866882a7054c0b88189020d22ce354881491631e4440a48af9d6e40a41ef902a915720c418c4873871620c2435d0011a610dce05a80b306e5218e571825716b920c6183830900511fee1d987fa89a31af42684825816a02dc334481789d613c465847fb9052424418380288faf0ae413a4775920623dc29a88e28eab024c21947079fca2eaa37cc6c517cd1a5673686de8a6311ac822450b94d62df2284c509065a0d0c4ef4509970e0cc44fa44b3868e2e2224dcc7113620cb44d943c595a20ccc4e343458d6a243219bc345066e345a1a2cf3506890eb635a828486bb0d7c55442858c3a2432141c4eb09c6326200fc07b09ea007a0f3c6312135007e03d84d7003e0eb40f3828309360a12141c1cb00f6135c00f81b10af2079c2a8857d08f20eb445a849b078a14220f3c1cb09ae06c42bc81990afa11cc1b18566835f35bc3db9051082906a6275850a803f01ec26b81cb003e188423c8a0f0afa15dc34d81a9035e26a40b6843303ce101c84041af8396283c34d81a9035e11e431083690aaa348c1ae816d0865056e405905910b1007e00f84f500f5007e45a8af700f6135c00f8dfb0d42129a00fc01f02b622d403d828314f6147c5484283839636142c084eb146e2a0453e8a73149a30c453a415b80f6135c37981cb1b0a007c45a807b09d6056c45784e30965007e45a807b0506135c00f853086bb3a04383835c803f007c2fdc6af094d142e2718c928967308464a84b31931033e067851f09c6325a141c07b09ae41c2067cca509b6334a03dc6e900f61adc45a85fb0dde0a0c067862b06820d8c0e581b10d6e1ba43eb84f71aae3c3c1c0868521a614cc268c6f7101a1fec38d40cf839601ec2fd86b7075a13dc14188b50682283c0e581b11aae0d8c36f87f720a21e6c067838105863c3c28787752179033e6ab8acb0df22d7c0678b26850717ec37481cb00f61adc37784d1050618ac0d88755039606c427e850a8a873ea46d28e688a171634193833d13bd0a0e0e583ad09fa0d8c141832717d90a0e27e88bf09ee1adc507881b03620e0416182b306c20c348698533104a150c37b880f0e260a0c2858ab489a31ba403d86b70bf61bbc45a84d10c561a543ebc1cb03621ba43aac57d0d0a0e0234ac5fb039601ec45a84d109fa1a52268c4d1075b1ba40e586b70dde06c42be8579084e0664252849106c60eb2268c6b7141e072c27b84fd16562d845228b5d16720d8c3aa8b64899713443eb84ca8f8f2e0c08b8c328f6b1af43618bf28ef714845824775966e150459445fb8eea0d042fd4777868225c23bac5fb116a25c23a9cb050a422cd21d6c86b07591c1e00c8cf48bf722d457b807b0bf61bce48384a68d2b2ce42908b0886fb1a8c858401f86d60da40e5801f0d2a129c35090b106f91a5618685770afa15543fe45fb839601ec45a84fd15ed167e1c583d488fb16042fd43ad8956109c2bb407b875a01ec84c851f2165033e2a080ce875b072c2cf807b075a1a6c182847d0d2a283c28f8873065217fa34ac30503620d8c33586f3146e0cfc868447d8b3e0eb4182807b06c611f2345c48d091633421d6c59f00f60eb434587071e12147c34a470786c6072c379851f03621c1c35e90c1066a3d02383c77516751bce0d886f30d7a4304383858d139d1c1e33581b1065243a2379cf6b1639) (ReplayFast.packedGroup 6 0xb4c11885b1079219ac16887a50de2152a3c2c0b707b6373c779403d870a00f477844af86960dda1c2c24d1bb900f6075803d20c601746458ef8807b03ac6e78ef3095e00f477583851dda09140324385845a0e142dc878521c623d2257c4ad095e32fc77244af896212bc77e8dcd08a63bc46588ef8997f03ac0c4811d0022418c02e8ef91916093477844af895a12bc2588efb1dfa15c483d4cb199163772652c3e307b638c44258ef29917322c1f18e3099470e1c24f8ef2994301bc6cd4c97845a08d47758e31192e0b3c77c4c9787c60fc47184a358bf2424c77b41bf854a012c3f887270b6a06fc0e287a904ee3bbc3208a3510ba17dc1ab8e80992704b47724c8b854e19b411580e1048a092c7768eeb0b7223d41ed828b1de61d7442582d306f63ba2640c1950242046c25e80111df60f841f28ef920c638c2612c21d045e3baa1c2c5b9070a112c1e5444988921352604c0cb0a3630242298688983b307476283e3206930761ed83df1db5205e27a881692e725cc6a1812d1b1d25ce09c812b1a79230e4618e87025a3e32461c13d1ad51f761978be08eff04e40968f848c8735147af441d8c863d9c20e8ef88c87107c20c8ef6893f00fc02e43ff8556190a12ec97b021a24fa12dcac514a6078c5e641598d5a181c6ef410382060562099cd970266366212cc49112e505ae070825c829f01d40b5806880e701cc03b8d72823302f405c84fd09f2157a088c0bb017201a41b640fb983a3992041ce970bf23a9a03fc18101f60e2422184b10a2e04643ee849f0efe42ac20888e7029e0ffc12c825b00fe020c088407580ee01d4461447b8c46108a1dac3b51b9211ea4b3cc250a52259a63ccdb710b126264c4852919d531a621b8433073e0fe44154c35997e14a42918c349317383c4c5852319c9319e4cf817698cb10243064c618bae17b262ecd7900d1071e0e386fe86e306c42bc416986e2166a044c1690111314e2ac8c08987b1b3482f4c3191d2175a0e8c2bd218e08840e89090985f077c6b748e9857a23a2616ce9307ca3fda260c0130981038e02380e2947f28fc56e825716a5038e024804d1cd500ee01d80e29847222c2748db68ccb118433246478b1e191a610c6350d8a426a5e2c479085d2eee42e826f116a1dc41074ba7857609d25c3c45107ad2e0e2bb80f30af100060b4800096832d0456381dd14a92d060f081df146519961608664827704ac09c813b1ce12cee01083c0966f075413648ef88b223ba57bc5c904450b3613d82a305992bae2d589be956b075442e4aa986421cda54bc0b3018e121254ac3e31e552a360088a8c95270094008861b0c320f020cbc197024104ce099819b1b2e3672548c06f00da3c3212ec1c304f20972546c02507810c3e0138025061e27aa541cf4f120929fe845856694f718742114a7398d206240b8489f8c32227a537c99f049d28ee3118298857f0afc11349f5832a048219dc9f516ea0cec55e49f5865e0ca457249bf808a083a4bfc6e70c36108a26fc63109be35ba4bbc46b074e14ee337853b0b35255e1d484e911ff36dc2d048fb9c0a192c30648e58f92203a46cd0511b611ef63de880f1b611ef631a857f0f7a1f2446ac7130b3636b41ed866e919736c428c88fc8d1b18c435e8415101e1c4c346426b808a0d32132c26b04ca072a0c3c18702b1228645a885c913f162430748718c92183a2e0c2150b812196436889f10ca21b444f8745066a21ec4388112913f0d041938745114a044c29a888c90ff0c9c19c887e90db21b419388888eeb1dd408948718a6a21c23bac7450eea14f429b88d491230d0419a8864908b14cc268482f91d616fa3a2c74511fe0cd444847458e8a20bc46c8d9f11ca232a417c82f02260154029804f096204b474e482f91220c7c3a2c05500a2013c3a28e6b026a3caa3a2c745108a17ac06180b1090e178c47d85e9003600346e083c90786367c46c48018bde186421147458662224239ec61d0e79191e30b86468bb3024c08745a592fe25da101c629040511fe3048e5688f7189441741118092044210dc5b91ab61d1410d411585c60b5c06540ef937e03bc5e288a1113a15ec2ab85550a42148c5ca8957022a0d9406583f5811a05da08ac11501de26fc2be84fd141d03be1fa86d101de29d41fdc6d10b4903be1fd8b8307ea1b440778b9508e611e4450889d061a155c51d86fe87f703bc5ca847b08e6228444e89a887eb03bc5ca847b08e6228444e89a9022b27d45c140ef81de35241fd40ef81de19ec23f40ef88fe18b45f58bb707ea105c2328485100202d405980cd01ea03bc5f686630242045427e83fb8a562e9a08acbeb0c5a20045f684e30b62105c44f8bc505ce17242ed85e317b6276c1d3805b215a176475c8ea307ee04541fd8d930f1241642d048018cde34fc360880088ff29bc5398bed08fe0fd4450889d1352193a53ac56f216129be5378a739eee15bc8384a6f97d611945f68805176e1b0427286df0ffe1c4c33a82c3137e0e043274a6d83ea42421fac4650aaa115440286ff1eee229c5db86bb17da2f8c27183c90dbe1ffc3fb878b0f360fd45e2848f025a12da535c9570a5a2e9a51bc309063127de0798718937f27dc51b818b0dfe0b044df836d17060ce445a8aca9477198c2f1834313b528de450889d0aaa28dc4fc8b82946f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb402580fd1dce01b407f800b01ee036c77a80ab09860ddc77e834b0306249447340ab814a3bfc223801d002e0c5c03180cb019a00b477680fd1dce002c07b80d70acd029618b80fd020203fc6b08d5f015604a405281590d61029605580630286199c3358d5f1ac20c5c07e80ff020204a40528ef70152007400b80cb019a3b9c00580f706ee0dd41a5837921523bc4169875b2156239c77e84c702c1050e6af8d61062e03f407f81010252029477b80ab0b9e036c77a40a58c0a182405286b0825302ac031810101fe00946b08d5f0cd2173c77a80db19be3bda06dc01d002e0c5c03180cb019a00b477680fd1dce002c07b844301ae320477e40d9994a34da06bc04b00da060c11890db06ee0d2c47340ab8152007400b831700c6032c066802d1dda012c07e8ee700da040407f800b01ee00940118d611abe1bc437d86fd0d623bf40c187851dee11146ac851704621ca43ac90db0f4a1c04473854d069612b405582751dde32842d8866306da19ac1bc90a905a63bc2055c5f70b1e101412283891de902a6031810101fe00946b08d5f01521fa477a40a9803a0c5c031802d1dda325c77881cf0155029637d8dde80c700b477680a900c6029477a4063815208ac0168eed01ae018c7778439016e012c07e8ee700da002c22e845708be3bf477b8eff0306145c39487010fbe328c055c2371c6102a60168eed01ae018c7778439009603f4773806d0016036477a845d08ae117c77e8ef71dfe060c28b85f90e4e1ca405590e30e02285c3c380a9113617a459a832919fd036606c8ef9002204a206cc0d700c63bbc21c80b7005a3bb407e8ee700160074228873308a63bd477f8efd0b72060c65040d7862e036c77c81431c62036406b8ef11dd20dfc28a85391df5050e06d8ef900423ba406e87191de1029664b8ef1046e3094718406381fa3b9c052818302f63bf4774845d08a6018c77a40a58022029422b844f1dea3be4094c0b70251029607e8ee700da002c21c802d1dda012c11890db0e521c0405280b701ee00440118ef7015609d41a588e71dfa11742298ef51df204a61f1854a81573bdc77f843900da002c02587290e021c9c3d485f70ee202a428b8efd08ba114c77a8ef90b720e24320846b080102a621c8025002210142018387082e0f0477940a5887203dc011845f08c2116c77a8efd1dee145c47383890149029e07f80fd004a1134220844b1dfa3be477a84c310a900b608080ff004600b411440a5880a00fe1a5837a805b357c6b0831702421b6c2e286b08017008c6b08d5f0542002c01f8eff0452029477280ff020200b2052c05f070900fe1538ef100160a840118243044100b62e885d480170a840128011002e007401183171dda0ab415282a91dfe3bc4777817f1df2002c6aa81cf1dd238c4016830b007e09bc0a18663014a040409440a59ac2357c2e783e31de900fe77682a91dde00b41ad8025003a005c008830b00160ab477f80231ac2357c303803f1dfa058424c8e19098e041a01fceed05523bbc1568eff0c123bdc2fb802d06b63b9c1a582a51de2007400580171aaa3ba40bf8ef9015602a407b80250ad6145c47387390e021eac2028547071212b446b8ef4805b3bb41528ef1062e0074150800b002e032c1548eef00462174171836c80173bb41508317050e0ddc1568eff08b63bdc22f8ef50712118477e801702fe3be41548eef054a3bc405580a7014a03dc0128011003a0d2c185835b1dce145c47387350e721c0420285f71bd63bac0e0800b005a00fc7184287855a3bfc22d8ef708be3bd41c484611dfa005c0bf8ef905523bbc1528ef1015602a405380a5054203dc01186f10cb209bc13a828706960d6c7758ee70382145c47387350e72002c3d5802d0a9238c42b5874c82ff0ab477f831708aa05fa3c2c60519bd1c6607a8900856b0ad438c4539804204f471840df895a048206dc0db01be14e23a6c0211dd11d1e0958ee483ab075413a4317862e3ba40108189192638c218bc12b062d18ee06380b3090d18ce06e80d90a733ba40108e30870b04b47184317832a3b9202ec05d1c61091622f8178844703c4319405f804204ac774402180be008477a405f81d6017c7768245062e005402e403d802a41ca010c03d1dfe088c776802108aa1e1477c422381d6088c122805c8447091400982bd044617342e48ef5007a3bfa02fc385004303ac027818b00423bd401e8eff0582017a010c04f01d620d4777906b1dd637741268ef1055207041158213031618ec10b8741132a30542fb8021146a3bfa1c2c3851dda09142e68aaa870b115c228845d0872013c075818b00423bfc29c83851de114e615680eb20d63bac0e0821300963bdc0388efd1df208cc070866d10963bcc6a2863b042e1d043a3828b08221e5c8738cf70a7241e2010c2c1155a117c01080ca8c7703ac776831f0e9a3b922b3c5671df9152e8398e30825304a47724161833205821bdc5f704e90c5e2e68aab07a5073e02780ed019505fe15282a91de20c5c7774063994a3be201fc07107b63bcc0338ef100c6329477480df087a01340bf871f007e02dc6e7406385420a8c15282a71dde3bb477f81cf048a2bda01fcca51dd215ac0bf807107b63bcc0338ef1007e037c21e804d0eb2018c1f8822b048a322c7758eed1dfe07041bd82a50c76) (ReplayFast.packedGroup 6 0x18941cd453b85922cd4372853a859315dc5a9853916ba1b4c0c68a750a8e15f429c82c916b915de5af85470a722d740c68533028e2d6c711880d0f3e15dc232857d09ae13f427d8b1710a22c9a2bbc14716b606342998c2116bd15ae31a909a8acf14e45ae818d0a66051c5ad86d10da62d7c5a983c90a2a17a45a545478362151a2a6c4fd094d14ee290851f160a2c5c274c62921890e6e00f8b4a831b13a40a38b5b031a2d7c29d84d70a9a2d7438d87ff0e2619d4161856715e61f641cd45678a9a36d45ae454d8a760b2627e82c9162d122637a84890ce514ee29d8af306e20e6a274c46505922c5c2bb857b09fa2d74274839a8a9718a4454439b9282148c59a418d831a21d443b853916ba13f41fd8b17073614ac582830d06ce151e565832d15e50e6e0c6853916ba13ec5938f770c5a13f458b854b0a8e0e6a2a5c18d0a722d7427e8b1707f621d443b87791f65151e35986e508022d4c36583c90e4a2d2c2bf83a90a9223ac2cd418d90ea21dc5c185790aee2b2c0c68f77066a2d720c6c4550155051e3a981470a722d720a3c18d08f2188429d8af321a6051c211453b865a2b2a29cc335159513a60d88e2e89c31b4c85844598a5a2c5a0aec6b70e61051e4a086e902ba2b7c0a38b34873714ac582418d831a11e4582839b03321adc29d8d49031a11dc53f418d831a151c5ae84e109d22c9c6a48b16831b14ec2a38b5d0a721fe482c854b0bce17845a58b530afe214c582859b073e0ea45e28b1708b206322a5c9c10a8e0d245ae418d9a92063426b853b0a8e2d742998f2109a22d7a0c6c57d0a76063435b8a7e8a8f36142ef8b270a8e13f458b848b09ae14cc5a990bb0f3a41642f28b4b0afe1e8a2a4c57f0b75151e2a385e51695151e2ef8b53164e0f245208547160a11e42be85eb1382138c02d8ddd1d9d151e2ef8b53079215fc1d388530f7e1e342f589c109c623da29dc6210ea514e638d8b5f0aa237c4593415182a240da28bc46f208912be2ce8767095d14562bf8e2311ca36b2264c6350275131e27884eb09c63232262c06f0c6d130e07881ba895f0bfc18a446d807e093a22fc5a70bdd0df61be909088af06e40994445873e30da212c61b115100b630c802c880b078c82c87650d1e1672201c3a9074e317a15fc5c9057d100636b855507b3197437f43d180aa21ca1e5cec308363b021bdc1451f4d075e1bd81d713f90e1615e8ab083af0e940eb437b8752075a12ec25d0216042458a409b81ca026a1adc63121050d4e2228d32862f01040ba430b84ae359215ac5fd0ede0d3a153c353040204a2143c39707a909163838c468487078c4654235804e09b413982bb1bb108c60118011041508a6236866e84331b9c48b41bf8c9a29c20cbc1bf032e201484f41cf8f1a0fca0cbc197037f1b0c35e8bca832f065c0df86c3177d0706314829e837f197432f86c3068e427c2a88d49111e22345cf8b7b06ce0d8c45685fe832f1afc3618bc282ff01e422c8d5082f33604093812d1ca905860c989a482b31ad43ed4151983a0fa476741438b1e16242f6413d80d60a8c13d85b4827715fc29d412f8276230a094c6270b5d04061cf8a1a81fb141425340f985be0e0207bc61d04d2184a06fc1ff2121036e30d8629039503667e98c6a81af18a43aa40cd8cfa04c409e8dec81570b046a940a9884a3e0a053c517025d02962588f6e80c7415c242405f86fe133200bc4230be9001600b8e31000a0c5c08d8c9280bb03b40324017802e017c772403f857a08a2016c5890b5d0086079867b08aa0f6200bc005062e046a005c0f50569002622980f8800b002471880211dd200143a3400999260016002800905823bfa004c00500120acc7784009800a002415e8eec8013001405a8011001208ac11a805c801318cc00b8efd089a00b402580fd1dce01b400590e71c0e1c9c8718317007e3bd42dc82190012037c1e5403f800a032408080ff004a35846af87e8802f009400b844108963be406b8ef4802f012c319802d000a03f4773806d020203fc00580250e4e438c06482b91dde071410c80171de900b600280c901fa3b9c08080ff004a060c0bd8efd1dd2008471880171dea0f9477d801d897a065a00bcd611abe13142e18178800b03f4773802500c6001477a801703061c5c77e4017803a005c18b8063019600fc7748d37014a3bfc1118ef10cda110405480cd005a3bb407e8ee700da02ac0df403f814a3bfc053803e81af131442a40ab800a3bd4031802514c500fe07e8ee702f6018c0028ef5004a298c0168eed0016007400b831700c6032c06680051dea00fc77b80a9020203fc0128d611abe32847778cdf0c161ac426485cb02f1001601f8ef7014a3bfc054801d002e0c5c03180cb019a00b4776804b01fa3b9c036800b01ee00942dc844b01b23ba40bd82310e4e320400287f121b61ea477e8cdf001217dc1e586450a821bc42578150807f029477f80a9003a005c18b8063019603340168eed009603f4773806d001603dc011844701561bc406b8ef50b720364774817b04621c9c6408ca121b61ea477e8eef11ce00fc32240d780c600941e880ab0de2029477f8447003a005c18b8063019603340168eed009603f4773806d01fe002c25684c31dfa060c28b82310f4a1532055c0a51dfe111c00e8017062e018c06580cd005a)) (q (ReplayFast.packedGroup 6 0x341b389a9022a1be2058c14902961c0a031c00d13520ba432240558b1e194c30a40538ca6229a028c72d02ed013e1d784a4803707245dd4019879638e2006c019063a003434086e100a5003602990b1099a0034027805309fa1acc06090c9003606c42ba8819040e0f0c2d386ee809f013c00c831c809f013c02980c30162006c0068d8d0bd6121c4328d9f07860152027cda900a500660ed80530032013c6c288890e320cc447088430bc617a446e88db1196238c368907109fa1a443ba404f817e00640278053022614cc03187670631013e3a2805300a2013c6cf820d11120cc442185eb11c21b8e2378178817f006443680531b0a367c34880c301621d9424380548033014402780cd0dc622d400c805309fa1b8c86480bf01621ca445f8319102a279c62681748e5302fc05881b709991b8e00c80530e661bca00cc019095a018e02984ff20e21b8a00cc05300321d543a940198e52014c34887750d66432406180b1001a00643bd820b00c601523bdc053219216a4211477580a603048588249070215d402ac207024e0152394c7290e8f1a8c18c4729895a014402788650e52206426680cd00a61acc86485751b46081a394c05301824324006842303621f640bb8b6d12bd1c9e1ef900e8dc71dd402941558b0a055202fc95f02ed014e029805f0181014e02980c10d021b8c3ec820d0a0d1b8e02986810dc602fc0588575036d1b8e1c080c08d03014402780cc841b432434090c4836b186c40a4053836a0304106872700a61f6439440539a921e1444884f52192014c02788151136093c0ed86e280ab0154028804f1b82150c3a38fae8dc70cd4371889511fe31f41d3889d0c362202393c20d036a014c02787270ef612443bf8787049e432400d800d003212a457585ab09d20f023c3c341106d1dfe3bf8785866a20e23bfc8bf063a006c00681fd07824324028804f02f20cd43b788cc8ef7083428288650bf717ec18c4727841a1d148648051009e05e4237846912320574463420d841a0144027850701990836028804f019a03043ec820d1032081c6c38d7d116d0836060805500a20c641c086af0d461124281420780aa013c3d78f631ebe0f7c72a41b5845643240068019041a1c9c0da86ef0b52081c2fa420d845643241068a2910290836106887b064a2292383c70721211dc62fd9090840f43240068019040e1c04105476780aa01446d5420d86661d9a103c00d00320834103476f8c422052106d0c9001a00640da820c8ecf0d2445247278e4e08dc6b447658bd6363238cd0c90d6636142f587310e321d568648c748e330cc442184e3107e35dc028801b001a0f0442383a71f560cc46bb87188ea743242f5800d003211ec105474d84ae38823a3c3e91cd51c6602a8051009e1c642ba85428e7318bc7fd47078d5e12a20e0c0930381030638380c1068e0cb445247299066148c479437589161b2c2bf83a902d1030606080bf0e520dd239ac57f0792166c4758dac8e5341c439485eb0bd2178c39a88990e8e361427e888907921ce23a3c0c3017e02c424388cd180d1ce644a805500a2013c00d800d078622141d48ebf025a3e9239ac32d0e0d1cce27e8d9f10c91ca6383832d11451c1e383887f10d11c9e0278d69045e1c961198e8a8e330144027877f1cd21c5e0958e7e8e0f030405f88b506d91c0631188148df718bc33746f78afe166a371c6c10d86222234dc24118c117fe15c85fe8d27032440946699a4219a4597468f81d60e02226c75712051106220844d088e40fa33ec67d0a4a41f233ecce30a3e32aa2e8c21d142a0e02037c6c10ba101ae037806b00e23c721bdd04f0951041e3558106828b05141bd8f07083e3ed233dce1f0192193207bc0f708b61cf212fc1c50552097a33cc1f5063919d657e8d1a86b301b44f1410383220d64081467398b60ea4641427b9fda3c5c13d8ff08cd32d1c2a08b208ba742fc2e98d648ccf25f42968f9e8ccb29741938a448c9b03d4243464593f20e02320c6af0926125433c44338866375c21746378afe214a29ac4dd091e14d4349400f801e2cea319c18b0249182e4b68523187d18262918948829b195c0a641f783d207dc0144107820e1642303c9670a5a14944b54605951a12a22ffc6a30d361aa435781d489df13bc56245fd8ab234e22eac0ff023d174636186bd177914e6212853887ff111c1ff42598d6e0962166c0d30599173e30b88fa803f166400f407b8b3201ea143c699050d065e2b4819684c3415413045cb8dfa19922e4c6e714f517161728a3a8b87185c43845c18db2314a2dac06b1521162685e86f68afb11046b145798da637f22bbc0491ba5086e156821a87cf00443f940cf89ea033a1f2c6211c110e561c58395095105460a88c1d07ca0f841ee8ec282a305442bb83eb07ce3b322bbd03107da3afa0a8c15120650a1e34f86ad0d4a0a1a15ec2bd044d159e23286748a8f299c824453b8c46431229cc54b0395116617486f8873707245d342c990a60e9c823418d8c6a201a0a3c78b0f6104163718147020a250429c8b5d216213f422c41478a722d740c68533028e2d6c35d86d10daa1b4c5658b5f164e2d4c7118635101a1eec2b383c90b822702082c1050a8e05c2082c2c9031a2cd429c8b5d020a147c2a68b1685930b2459a853916ba1acc845853b0ef6) (ReplayFast.packedGroup 6 0x30ca17ac2f506ab053c3f842f580de1f7482d8c7d03b61dc20c9c193009e352445a84f506d20bd438d88190ff241643e7833514d6248c43d83711add0bd617a8bad0a3e2f2a17ac6c30dbe1fe482c876d0f9e181c2a2888b18062a04181825705ea0d542888ca68c0f32e428f8cf286d30dac38d87f920b20da4440864f111628221b4c36b0e361fe421383690cbd12ce1978bfa884f1c6c3fb90510d7a0cbc411436b8fba12cc36186df0ff20da41978c5086d31db482c888b1199064e36d86dd0326141c1b4814f11b90da61b481cb03261b7440b88da86d316940c9c8b509221b6c1b48d7f117e238c18c90ef079e40240c7819309a90da602784f513161f344c4851d0a46263a027c369029e018c30386e50dba141419a88150c56257c18c8641009e0eda1b4c42712da10041b4807506d6032c35c908b0c560cd4304871907e925b60e5896c92d71abc87783b692cf35fc34dc8e3075e22fa213c607084e0cd45078877068e31bc6118b768cbf0cbc4b5851f1851109e303869b0d720cd43048d7f0c8217ec84584a90c5610b421381770ae2197a304c3470c122dea48cc42d02ed1a6e36e84f50a0a1a6c46d48fb974614945e648db92be21cc36186df0ff241643b688fb1faa222c6dc89668d3725b46bf87f08c0f181c0a7836300c60f643d782e9070206b42d286070dae053c36e849106321ab418488c9079e246434d831c91931d1418e46078dae1b944be860711b62614200830506d601d436b83690aa21b9435c908b0c560c342bd827d1191261618286b914b207ec0e648db83961692303c97d0dca1ae430385511012236c21586ee8c0f1b5c36e85070c0e31ec46ec8e3004a0f3c46e497d89221ae44be8d7f0952238c37283af205925f66a4896c876f0edc3b2496d868e30d2466c32f119925ae1968c3a92cf0cbc5fb492b90e624ac4f68257106d24ae495825712c72ff428e8bfe92bf382c2928ce092833274654492b9fb632b2493ccc50a5a2672492c6311ff5248e526852d124521c6199887092330d9c2e58f54918f231c18c48ab960614ac58a48719e322b323bcccc114fa36e460047078e0e12a410288aa8cbf1004453865f0ef10be6438828f851e0be224ac11f092a129a48bc959133224ac6dc896289db13942768c9492070ca4077490188a6115440948ff924e2012423c2fd16dd171631188470b891d4e2c28d708b8317041bd80b3035a1d4a47dc32f184e310a47bc6c31f211b0635f86c091eb040c18c48f3866a0d1c473cb770a562dd2471c31d03f62252470c1950332135246ec4970995231e35783090995223e4638529111d236e1a38335110b25242968b768c0f181c1978885174214a44a648d7866a0d1c4a448cd94d22fdc6dc8c28918f252c29389529187230c5c5852f1299230e296852b1295133618184cc8d831b043618bb4916f211c14c461f8d6a187c84580e8915b039414d48ab83e61a02452c335068e2e12451c335113b0d04566473f868e1cfa44cc52f0a462e3a448c335112122563b2831891230d044d8488f8a5e2e42446c529179922264c28376910b14b47cb47dd8fba312a43bc877174522061a38b7e90ff32dc2928d0c90f72e8c296895490ef147c5e048758a4e2b92439d087151500d644f80350cb21032438c04102ed21b62a8857a90d31ad4312908a90cb0b7c3ec4855818a02cc17948538e0615ea423c0970535009e01380150415210e0088098907f124426a483988ee032a41bc51f0a4a301241ac3fd0b1920ce28181409063149c2928c589047312420a8c4a85df3f0c19482ee90331af40a087d909ae0b0c36f856789a21ffc29987130ace434a3fec4970f0d1fee0d982e907011fce3748814845318c411447f18c82129a3f4c18b219606da3efc4f71831195e12b83b886e3143c13c835a828306c440d814106e106d637381b484ff1b9c13f46558caa195c06547db85da42ba3d8c6e50a7514363db87c3210512d6247850d0969124e2548707092a124c0ff81ef005115662bd8a97024906260c48120883315640654019828a04b400c8ab30832107c71e47af82221dfa3d5c5590efd0f6636c855907b10146028817480c71004031478b84ae18bc6b28e851ff50fee3688f7707f61e2c09247a989fa41c20c9c19318991e960ca84d48f3b1e7426a85048f470114043479d831e29ca226c84b18cd10ae05c80c5018e06440c5844d0ef210ac0b9478b818e198a1bdc5c10efd0036006837a820f00340834641801a19020fbc00d03ed19160068644828300340a042a7801a0a9a0bfc00d02fd1de600687788b2300342c84787801a378a0dfc00d037d1d86006876084d70034135400b801a002a055c00d01551e160068c088eff00344d4477b801a27e23bac00d13ed146e006851a869b00341a64767801a22aa1aec00d06b91d9600688308eab00343fd430d801a0c323a9c00d1ef91d16006909c8e67003441a472d801a33d2394c00d1a8d09f6006827c8e3300343fe4703801a2a1a37cc00d21511a46006905c819700340654029801a00a2340c00d209d170e2a58425003d169e35c8218899b095c15a444d801a031c54b8778879718a4845420d801a208c86984731351081e310908a83931ab4183885d0b85052e3728700822b1b943b741138dca030e3599056818335bc22687c0817f))) (q (q (ReplayFast.packedGroup 6 0xdf4203857507022336124831c918f3aac76485f91d8121de09684110a851c5e38b854288230fa41ef8fae880f10441be83790cf222d43fd85e904561ae418c831d0d520c2425a814f049207ec125870f0e8a0e0404a81ab0ae2061c37785b50c56105c218884d080e348c150889902f2001416680d50eb61c3421e8715005e3942208c37d063a09241c0857506fa0de445285e90786009418e8249070215c425a83bd0cf222d41c6815f046a0e0c3fd8095082e373c2f1859f04560222166c2cd0009022644c800502f20354166875b08221c540178e53087621da017c127005e022472e48779ca639646998e42859b21dc0938e65059a399a452c0450639226609a812d152a05e243bce4b059a3932002ce33024e00121bec4ff06fa41c443b48878d52108a440c2610ddd10f61ed843d0a86237c7634877916a092442cc7e90701215676f8ed30bf23aba419c7810ed60f6c3be4829a0d60c72327c631100d0ebe1d7864e89e313c42718cd690471e9c18e48198c4a431240bc0c9016e422444347f7847e0c723f7c6ad06311f765208d4f1eed1a4e31786928fb711ac16444cd8b0a18bc26647d58d8e3e3a244c46b09111f1e3268e2b07011ed60228a1c8a7f032429f4693879228aa2e5c5cb1861121e65d8cb511963312010d06f090e008434941698752122c0b447af933614b4661479da11238aa3cdc991133a232c4c9477987022154553433b8676307c29189648ee3251c2968b1c8ecf41643e78859204211f23aacbad0a5a257239cc9530a462efa38ccabf0a562af2383c0a106311b6e36e861e8d37161431c8c3c867714bc2908968848b1b74122852706751a564a08c9d16210eee42f8067053d07962c0816881bf079410080df13e2234c1dd87648c9f0edc18c407b89ea01ea304c1cb17fd17f64b58318868f143c2a8406f80de0c7203dc347066a01ec1a489ca8997141c265450f917e35fc1d9850e8aa30c74276c7a3117d01ee19a807b0c9d03be2ee81f90c4e0a6203dc3350c120cd40778777009e1a6c6a487390ece01ec0fe85510d2a1ffc3fb871320a228246a486db032e147c5e387071ff5065e526851f14a101ee19a87390ece03bc3bb869b1a92013c504851f00f6065c36f407b80f617f43fc87ff0fee41643e7871320a213b46b781db0aa21d5438c87cd14be0c2c5f445fd94922e145c085fd16cd01ee6a4807a8ecf19e43bb475597ca3cec5f946db9a921b6c5bb4739866a03bc3bb869b0e723524504852b0a3e2e3c08a836e8e7303bc3bb869b0e72352419a85e700f51ce635c87d502960dba34dc3350d360d1c5be852516ed1a6e19a8777009e0a9c226839f0d3619e439c90bf068e2e0239cc7f90ffe4164389885909da2dfa34dc3350eee013c39c81cb01de216c6bf84910dba0c74471869b063207ec012839519361a8c0b0879c8e7311341cf82a70f6222047368c788e33291c4928b7280f701ec43b4707978e18bc5e146c3a14a3cb22a8c6d90aa223fc06386c28db7147c61c8f3b18811b0e0e681248cbf11bc37d45fd84ae174a20cc55b083103be07783350c9d03be1a380ee89db2f7452a873917b103be63780ef0dbe1fe482c8c6f0eee013c19a8b7716f22e0424585850fde0bec84881db03fa23f45bf44b39132252c2908950889b17f425440ef8eee0cd409484ed0d821b7c3ff87c90ff2416435b86dd0bfa0a9c25484a7073e167c282844d096603bc42c8bb30cbe0f243be815d172614845e040ef8ffe1f243fc9059176e2f6c1e480ef0c6e1df43988b9489672f6442c8be2854f07f4259429985320a7c4018a6e82a7047c09080ff02a504a646b8335068e148c5bd40df90520a9c09486ad01bd197e5ee8bd917b605545d940ef97c62fac0778bb70afe3f445f743b78d5e0eda303c6210fb517fe1b187ae896712cc6bf87068bfb35fc32045838db217f21abc3570bfd091e375829f048e0a7209ece5f134501fe069813c80e301c403f454580ea0d72288d0eb15690a9e0f282a682ab1b2c0aa450f8ece0c721d0c3a10b06166a276c04f0eed12d651b811e896735fc3aa41938db61ab40c98764809f19e4027442781660db21adc80903162a5c43642f58cba1dfa027c5dd0bc2013a080c3a9171501be08088be809f01bc36e804f0f6a0bd41ad84ed0dbe1fe43b688a5116a0da4292852d065e20cc48b435b85ea01bc02787b50dba1b6c1ad814f116a109c27a86df0ff21db41b4852d122e1f644718aa7079e125c2a987a4884f053c1b5c6db11c60f3c28388c686d31de45d442f586b6053c3208319063a1aa4184881505ea1d121adc06f11490cbe54e8d1b17a636e460642f5a1de18aa07ec8b901f9064e1e785d680df064c02782f5116a1b7427a832f0a060d6c03788190f9a0cd4535406f89ea1f3432784f50f9a01bc2138f0312ae076c18e435b80de13d41b58141124e0cd45d68c2317c10cbe27a835b065e20643e6833513650cbe3e6864f00de12cc36f87f70f361fe43b6832f0f7230cc3e384b518750d6e03784f5066a2fbc5f08c79073e22fa17ac04f0dba064c27a850500de1b7c3fc87cf20b20bd41b48335135623ec287835b111631f413c8a4c86d301bc36f87f920b20da41b8888b066a2eb21b8cce91a3d0da665c85251a210bd617a835500de1b7c3fb90510f9a193c1978c45135a) (ReplayFast.packedGroup 6 0x62c4589089036e09f4079829b0d122184412400d805e006c0ff8079112a0e340f781ff00f20032017c01b005e188c4cb90c4805f080400d8679005e0a0c10d402f8cf2080410d80cf044222cc3148481003619e437581ff04022a340f7800f0d02431c1e0838b07060e040c5811d0fde0a5414685b106f21ae428286d30b9623d40bc83bf000a01c46dd80a7005e11a42358a22814f08cc0568eb31d76399c0538e7880e33a9474b8e631cee3a7c0388e9c8443033c100801b0cf20e040c58221050e24442fa428780360a0e27e85f4844306dc0578492843713842fa41a989ea13c2098c8b90949033e1728291040219e42fa82d703de0884030842281373a941f4901280370c7446d801a810f0d7442e861501560e0200dc09b0d72086418e809b010e07f40fd81eb03ea006c1de83c3071a186c6ec85950c260aec10d401b8136021c06781fb03ea006c09881a902a1006e42683d71a9e0a1c064801b0c2906a604d86e70d72140c37081a90ba20f54182839683531ae41be85030702021c0fa81fb1102026c27f81b5013a07ac3708571031600fc0a787fb03fa12d4115837901c608c414182a105720b0438388770b6a23740d4854b01a60b340bc87590e1a10fc1ac88df087a3dea141c2830c0622d440942838196118c32c88b506ed04c604381fd019e17b4043840f01360df41c081b50ff6121422784550aea15cc0678b8708ca12d485890710d7604c414184e309d632540c68c90819f033c18e414d8c3a39d2067c087013617740fd81eb03ea033c2c783bd07860e3430d8773029a086e45a826c819f033c04381f503d6178c281809b02a221342c785c711421852067c0870136053c2ee85e3019e140c25a840f036a1fec1de8485152e1954229844f08a204c611582410722101c7678e711daa3b8c77081310962086a207c37d0f3a0e021bec31d0492021a16ec5e308d90b461de834d0ee5021e411809b0d72086418e88b5010d075e30c881483533b1c6e58ed0820304045c9408791fe255c04d86b90316021c85890710d3e1b4c29f837720da0b4415c85a90c1d021e4ab837f0d72021c10082050b522202043c09b0bde13fc0d985c9010d026e04d831c82973a547fe83e31ff1026e0d4809b106a1e9a050c1b30a35026e474837d12ae06a428184ff0bd6177c2f286e1035615c42ba84b50fce052c84b85d50632188433b8305060e028404d83bd0dfe1744105853f002a103c00c83bd0462075c2a58855046627fa0a5c6b90c46052c45482dd12f10df60d486830baa1d1c1be45d58a06221c18c40a78836029a2e8c7dd0a7e0f5a2dcc3650f09152e7588eb71d663af471b841f0b7219ca243c233046e231a0b3c083047a059a1c8c9271d450d5e3418814835306a446b831d0ba206a60d4831c84631c9c41041a9835208c40ed81fd122e0d5c3d781a9046241c42f18391090e14b43cd43919982147c67e4357835209240fe81f5122e22d41ab81fb0ff6025447a8381035607ac13984b506f208ac35c85030ae215d444085e30c56053c20b831906121d941c183910fba19146fb808887230de429f837707ae0a840bc802f8b6a226400282cd01aa1d6c38680890e2a09ac017843d1ca10d5e11884ff06ae266c2948d1c86af41c442c41a9863a0d5c11881a90f221ae4492906c86af0c741c88357040a16a445a85030d722124440838086af140c1c886e1063217bc182830700d2082c00a83050d5a1aa43578503096a13fc35c83570baa19743bd8132872307fc28189810d721b842f790c7117a0ef41e187b50c52422c2a583910baa175a45ec8b50a0608c44c086e10bde12d427f86b912ae06cc2ba83190d5e1aa435688bd017a247c173894a92af12d4099494b928e0cc400c89fe928f00645ca4941886e0b9a118c23111ae208c1184927a0220f7c80b423184620c72458c0b5124d08c611889170b521b744584927818a06da492c5a91029245e36e85ed009e17d246dc3fd1ad908c618e88db0462092c47fc50311d312d406648db863a174446d82310bea42443548d830ccd236e11885f50b5222c6281837d819e22c2118c37d104608c418e48bb847a08ec11b8fe091133a3c74983db1d19208646d8ea083af23ec0eb89248bab0b04444435791d215e4200853e84630df435c88ff0da6176c85884ff04620e040d981ab0aea021c1ab82c1116a0c6435485d506ee22f448f891705ea385400c88bb0a5a2082043c6b906321abc35486ad060a021a1abc37d11fe1b4c11890c7216213fc1c085711eee15d42ed86b9116a0c6447a853f0d5217541ab88bd123e245c1738855026a04b47998cfb1e4d2496096854292470a4440a423186fa23fc2ed837f124608c408f813292470a44459c8b30631209e4138d6e91b73a6c1ed8e9c918f02b475e85f91d512156463808310aa075c46d8233015a34ec73c80371d75245e45e83bc817b02f448b4087a18e1b4c0438069002a245c0558578922f14fc17a88a708ba30c247fc37d0bde08042d48205116a23fc424c37f10921de247fc6b907022204858869d0845220627f81b3012a220247dc2370e4f1c9c1f483e320191c9e393901491bb38e471f83db1c75059e7ff81672009236e71a82331c6d020e0418e9e91af092c18e437d86fa1d1e3a390b0880f04b46d08fb0826304c418f8ea286fb)) (q (ReplayFast.packedGroup 6 0x47603882e5001a086c176837b06320c140b38aa680e300bc0068d85063a01c418e802f001a361410d811d070206cc0d5817d116a0c6435786a3061211240c290c7030e02ac0988205029d061e2c1853e830b00346c281fd0e8a06061e785ec826336142fa411d843604c445a811c829f064c2f94131801a00bc3fd82db06fe22d40a78131061a059e0ca8132829f21b42bd8553154d04c654b848508aa2014553411d805e0034159837f05e61de407a886c805f265c017407183ea01c2017c02f001a037e85c85a480eb0cc45b5407380ea01cc034407f890e059a017c02f0b49013e098864c805f00bc006876f009e037c03f85f3079e047203fc07500fe01a208ec7ef076e096206fc02f029e1fc41d78dc6809f013c017876f001a28bc2fa407f8c52359a027c02f0ede013c0f783b50bd9013e017814f075e0034248807f0fde0e74205804f1ce500be017800d217225ba02fc05f047608dc7f340a7883e040203fc7ef04b20c24464402f805e233403f402f805e25ba02fce93045e3a82017c02f0be601fc3fb802f06320c7400685f501be0814053805e80ff25bc017800d00fe226c2f6831d03f6053c120831900bf1d94184867f00bd03ee1ef8ff680ff00bc18e807106320c2418e821b00fe17c4469869080ff0c64184831d001a17d41028691218e017c38e838080e308042fa402f80fe003436a85e50bd6177c01782e505da0c6410d86af060a0dec29f8071004e0c72038c6f907a62382017c00d00fe42e436a85e5077a1ae438285eb0bbe1cac1c090891162062c13e822702fa0c7445a831906ee1abc183807107a612ec01386ff0c9200ba038c4d5046202b437e831f00e21a244bc811d004e23e204dc3990726026c3c18510815f22941e8409b9e7e191c48a407f86ae06042838381031606dc0579089090622c413e866b001a0de435c817d00fe229446087010432205418e88b506320b9c8728d4d11ea0ddc1e8822b0de219dc44c8001059a049c3ac8e5b1c96394c3c783fe8003390473380fb1c6639740008e6480ff00340c08dc50a0d011e023809b02f20fa421d8f9b1e0a3de47d08fad030601fa04dcfb507d23e9a01bc09b1d42392473b8e9f1c6a00dc74d41818702062c066817d946e046a0b9c6e721261a74353856f21da13540c7817282bf05ec0be873712161d0a071c68501c6434a0a1c5a7039504c606480b705e5038e2a9854f0df1035646887fd005102764208f5f07be3d8a04ac5651ca9020e20e86431eb901e603c846908de280203cca2308d627ea02fc6a303260f3c6f7883e802f0ff418e400d802e0034474805f010613fc0d888b5063201e40b84089833210aa041cd7f0bf9017e006805f0fb206c418e82f91e0101e60c88c4c80bf003447484ff117e0c7428788b506322a34354881500be06b44f3805080bf0c643548815117e229402f8380808b3ee46978e70805735fc1d7401b82ba0f02006c00d002f20a441182e90d1d003635c800d0432006c0068017026200ac022835480d70cd4259404582861b9c28281b5102a1fec18e8679116a226c0078a9303d6092413585ed00c614fc043402b863a04c445280170bd2006c006897f07820e0c546800f0c8213041a685e30b3e08ac37385f706f207d41208249013a0e0425a874703162a3435c84fd0dc212044589089116a2cdc0af855f005622640bc80050836022200bc31d001a1ae410c800d0dce005c0eb85f4802f005c00d800d0dce2004863858f09c2176c45a84fd004e205c2bc86530fd21de200bc00d0dce18741008016801b0c7400d800d0436011432084a70442011417581fb001a01e43fd809504c2006c35c821b01761c148628677096a07ac44a813107160e3439880250b1a06ac0f9822b0cd615a41bc8571116a118c0c380cb054212cc041802b00d6110c21d8441207501ae06a831f113201ac73740d581c601ac0c0408381060c7c44c80fa81072264041406b81c601ac1df82cd000a1d643b180d50f2e1c7c238818508363b5a05dc1eb0bc200fa022c00d0436006c098804501761e8a137c31f015b150c20880ac83033e647e69003200e3c6c0c0807e830b060c0c28e5c8137026c80e4221801a006c09880450632086c3548765075e20541d9862a843701d403441f384de09cc05a80c90a8906a61988946826322fc00d407980f20c7208ec0191399033e6e18717025602b66de8e6a80f3033c03c858d015a14140fd818b036e02bc44a8025023a0332067c0ad0a0a06a43c88079118201e400d80ad0a0a06a43c8815d001a009c6fc80ad0036141409840ad80f217ac03c800d00361794276407980f202b406781ef83fa17b2067c0ad00f217ca056c74700f202b41248505070222c48448663019e41ec7bb40cf916a1fa2056c01b001a1ae40568205019e16b41d988a900d22252067c0ad00f2006c0068505102e0f5c3e3820503e6205c37085a90b4622d40678381031622c483d8d88819f067405388950d0225041ce40ad8bde01e6056801b00f20d52056c079015a16ac10d40bb87662252056c01b00f204c2053c0af01760bca03cc00d003614142f185db09d901c6118823311f63acc45783db1d61003618e801b0cf20804006807100f2188c862869d1be617c203cc00d040219e42f74071801a07bc10086790bde00be17286230fea) (ReplayFast.packedGroup 6 0x4fe05a8426801b00340a3881d027d051e18c800d0612047c3518001063a04fc838824b006b03b4099400d8002003483884fd037200b618c8309023e0c741258132801b005c18c83070d461abc000867903922174016831d03f617ec63f885d028e12a447783c107460032016c02d0069051e07685588287005c015852f0a42261a09fc017058904c6248860482531264361411d803a0492081c32d14b903b62b8863281cf0cb44ad40e3989e0cb45f3402d876600b2066c60f0c22165420640178002005c13f807a817b06fc30740bb88ca1d9a00bc8b5008e000403d86b900aa213c84588f3089a35fc18c8a93002d02ce2998f4280ab000409440538dae194c2c788a700a620142ab85d706da213415c805480a70e1402940af9e3e2a12027c61b009d029e0d1819f1319026e0b586708087063c0b84017802e010c0284099865a2e6204bc09700a1005e1848051002e326c04bc09901662692043c4971f6d01e62bf85bb11d61672017c0790a4a19d457e802f06e101e603c8cbd1c3901fe4d28c6c805b07f4016407999923804662407584de08c2039c3e7023501c6373872280df42e446740058d7220a44cf80ed016a001200bc3050eca08d400b404f8dce4312023c001008322d41b740378db219647c440178d5a005c3b2402f8c6a344a015c9750a4631ca013c6a30d5e2382010c6c50319005e2058772801b165430a4005852e0a7c30e81d480030c74000821d002e0e02000c001001a00140d881410fb2008435482252122154c11f90d302e60182010c001001a00143ec8d8510361ae437780e30112008401381590be9008600080050fb20acc006881b11c61fec0108025092e032c53c811b0a9e0f346d340278d72206c3ec80e305660bcc0738f008043000400287d9056600346a4881b11c61fec01284970196046c2a783cd21a6135418687610d3e0ef419b4005932e00143808981000235fc000800d004242e400286b920ae0ef436a80270cf2009400a84970bde1e1c2c883cf060a30c419b845b017e00ac0d680aa80571b541c090dd05c61c0c3d24027863a07fc44a4021800a19e42fa401988de2e5a002c0050002360c2878c54800b00140008143003218f4846800c8033000400c80050702069c0be800d0436170418c86af0d46008428384ce80430c6435182fb0d5e0c740ed81a702fa066c10d85c1117e154442d815d0b4e02bc80485e109ae135409f853300421c842688d2d154a34a41b98c12804301bc3db87bf20a21ecc013856d08d216240108c890b0239b470640278b12349419a8bd68043162464340058632009c18286ad0d460bec35780190436000400686b9000a17d42f7872b0702135c0d381ad02fa074401080bd0bfe02ac0c98c31114a0f1c18e81db008200ac01780730dc600dc2d087b70b66040a01bc3a9141a0cc45d4402f805e21fc50f8a991a16344402d82c70c623af2017c075005e10c41fc8037008e0ea42d080bb0f6e1efc3e1878d07de0fcc336847d0239011e6568131196500de6578d1b153a095c300402b83b625fc18b813f014e00dc4188097005500de0178a1f15320b1c686402f808e00ae2d08a6700f100160138307060a0c2435686a305f61abc00c821b0002003435c88e3002a00ac0ed80050e56178c1c084d70336069c0d6817d0a22008401b839f077a02bc168842309aa10b429987ab02ea04fc01780710b4221fc237856d028e013a038c3050f6e1efc2d9878d009e11bc066402f805e01c46848a991a16302c317875280e316843db90510f8601c454f8d1f181e0c2c68c4071919642dc5e7404f91320fda01bc0370d5a1abc3bf8df70b060e7201bc6ad0a7e013c1c9808700e200da039c6e310fd01c63718f1e806f1a5401b807107522e846568cab19661b340d7404f8d461abc2b184d480570b7412784cb0b9a17b2013c30506121a8c10d8001001a22fc01580af2012063c0b0883e80330d5c18c831d004e01cc124804f0f460c1c1058041086208fc356807f078e076c161800d0bea1cac26b84bf013601e43c4878d20b21fac2d08019218621fa013c31d047e1ab41828249060e082c020807f004e0abc55684d2826318c441340bb8b421edc3df85b30f1a0fbc1f9810308de02ec08e8601105601d412b8a9e80eb01d44f2411d80b62882081c32f019b14941b440bb8c1229dc0608cac814f026c03c87890f1a41643b687eb0b42029c8618bdd0f723042053c351181501e61f783f300b601e204dc097106232a41d28c76812f100c371804680ff00042fa85ef1e522adc0d6817680e7000445f88b5063222940158309051e014201bc037005d01c668683a9195d0066218801918ed011e1d383a918ad00de34a892b10d63f543188e20805f343433a8c0d153a1d3468d40058302132a000c9970d7201c44608d95005e04741c081b30d7201c4398831d012e06ac00281d102fa01cc006837b0cd60de487087df06321abc35186ad060a0c1c08184490a220ddc29f809b0582021c38280cd000201fc0d4400586320034017811d063a07ec0fa81fd070206cc35c80710e62025c11581ab02fa01cc1bd866b06f21abc351830502061d9405d84490a220ddc29f8d490716026c1608705019a000618d8179008e000401b8005063e049c0538e4e808f04b4023411d86fe0472067c877019d)))) (q (q (q (ReplayFast.packedGroup 6 0x38b4102858f0131021e02a812f1afe005c01cc1a7035a00a430d90a1015500a630d90a1010e1dfa00bc8a303a206fc00b87cd0169005e02a812f037e07446bf81ad0efe005c1cf8c7902da0f640f5401780aa04bc0d68d7f06fe1dfc1b281cb026206fc2c081d1034e166400b80390db210641ec81070b0624040bf82190c5a0cdc21780910dda080426a8499005205b436f8c7d02a21fe43ff81db06261f3c090416d868223da0a8c5810dbe31f43fc87ff03b61f3c0cb81218f92076484182130b7a28fa01cc12f00aa069c0d681cb026235fc1b2877f0dba140401c86d705ea229c480821908ba267c0a840398dba14040df81d10d8231f410d8055039624ac7a94017887206fc02a81cb03a2166434f890102fe0864048816d038e048401c80170d8231e20e3c69f0d321aac20c8201038d00e60df81d10dba048428080170d8231f401c821b862641a46ba403980723db47ab8f531ed23cc479e80e10546070c1c38576843324040bf8430841b41a480c408d86c601a4046420586823c2a046c61b21420232097c0550dba010c2838177133e04ba0cbc329080a065a0b8c20502e1082e36c84190b06080441f417f82fe3dca102c9350951080608d80ff07b204a2046c36702ee023404385fe81af06b40d3862901260b7c73a881f04ce032c20485d901ae1dd46ec8e1083ff188485041fd8d3a034204cc6550c36336c3068265013107ee02a81f5822215542ff808d1e0107ce0d88f7f08f2188440d8f8707ea1c0a035c06b0b2507be1b383650efe1e1434f85ce8143028407e40878c36021c63241eb8682355a050c62108f202847c341d58a5a2afa02ac055066a07520ebc341158507561a080e683a31b7417741c98c3616341b0835f154218b43038f8708ea1d8439986108103020430d86e705be1bbc3fd83810d3202ae29f80ab0e66336a0dfc341020906ee551825e836f11e479140e781ce24b207bc6e70c5235ec377869904d203dc60d835c836b1ce4294851d12a106a66bc89790fea068e32581b30155067e19a8abc83270bfc4234191898226fa0c6c46509bd061e4dc8a390d2e2c920c2d085067e0f1205ec617018a0ae405e4181868235d20bec57f1fa105ce5808b1282d70cd41a084e5158102861b18c5d0142163201fc57f007d050e002882281630014863406d80da02c208cc2e50b89044640d820c820f1b647c440df86062b5206ac6b7050902e6095874880d719444218f0080a7014c3bb80d500a6044408c816b0222046402986dd00d602e430f80ef01be1ad4313908b01aa041c19f8166820f041c082411981aa1b7403580b90c3e189c02986b521161f640d882df0286037a088c3ad017103be16f80ee81ab035419483330172189c02981190bba091416f829881ab0ca419980b90c4e01ac02986b50222422c053807b020a1f640a082df09ae037c3e689c68173014c06a80b90682051a05cc0d500a602e20b5c34109dd059e4ea81658a4e27320b0cac50a4a2afa06ac06b00a60444053807b103606c40a084d7066a22740a180d506c60d045198ab904ae0d242e989b100c62b220a1c3410285053e583852b1631051e55e85271589041e55e81071589050e082868d15a104c61b28270823326d429389bc80070b7c00141118db601aa083cdb315a21b7c69f822881bf21c406f410386923f644de40fd86922242073c5231585037e4ee8329138502860d580a081ab240c08240b98652333205ac3411e1d029e30c834481170ab404540538002014a04cc4090195025e2868d6e810f196c32c80ca810b0004038407f800a0d1a03cc0050f620d1a038c0050a12014e1a480050e7d011e30b8d5c807f1b3410a882f0d2d009e50285251425005e3568106801b14744e94005916a00142f18017001a0014029802702ca0daa013c679008e1b940068005000220144048111032a064401f85c7004d00fe00286b9212207ac0fd803e80a7226c33c800d002e35247398967089a04c44528078807f041c06a400d800a178c00b800d01b203f4006c00d007e259c00b800100a630fc28f8c2a80a7003401f89670002005c0428596807f000400b860b065a00b64ad80158a462f22006c6790002001402385e1002e1ae40298143211618ac15382c4800b000435c803f005a361404c8c7b11c600143748305010e29b40064005807e02640008005005a361463d88e3002a00942f586b9008e1b94838881500e20fec2ad84bd14c20db405a81bb20de41cc04b807e813300fc0168d8501bd00b645a802c812f10b4067402d807e011c838809709fe011c000802d007d025e01f804720e2000404b86d10172046409240978bfa0012042c51f065a2f22037c48b06061a4a01fc047007e0454002403f8bda21a4002400d8b2a072a002c8b5008e003400086e500de07d453686af0d460c1c002803f049e205414982d506da352c4834079812e4022037c00d063a07ec18c8c9b06121942006c8b5001900ae1e48078801b011c01580170bd6199c006802b002e17ac6a488ce805700ac4b7802b001a005c037402b801a00041ad400d8cf200ac00686e50d7202142f49040810b19e400081b9002e0cec08180e7014e0264042831d1eb61c3c788832d17da095c5b8402b800200ac016d0710da203b4016402b802e0b1400080170f520cec015852f01cd) (ReplayFast.packedGroup 6 0x12a017c2ff03c635bc12b87b70b660d3a013c06104ee169462a8001041a00bc30d86210c4a036c0268fd5125602bc34a802703c6023c06c85e3012e19f2017c001041a00bc04780d8805f022c0138001041a31542d2806104ee25fc21185e31faa072c49586e50bd617a401781770d29023e194895e81170004106808b067e0362045c06104ee08ac0458c550b4a25fc21181cb03e624ac3d3875081170004106806103ba31542d28277011603644bf8423039624ac1088dd081170004050404d98aa01842d2861b0c42189406d8fd5015e1a540268077858e077c06040618096169462a887301d2018406c80170d29018643985a518aa012c4bf80c301d2044c34a8003004e01842ef80af00020632030cc55009616944bf80c30226024c82a82e5005e20b2001c5e30bd61984001404b8132012c191895e80b307041cd881e809b20dc4b1404b841a0014013832b12bd0126364865680671364428403182b2001e37386e5000e17742f386610dca1ba4001836e800f1b9c3748033000e07c43eb40078dd21b9c01982b702ea0c8416c86a90d4a1a7435384170c4e09dc10383b107762aa43a5874f0096012414f873b00c200c4210847f000e1e046c581830115012637486e7056e1d3c0258077082e09dc054808f08520a242db87810ebe10ec070822d054a01246c58aad0e061df43ca838906a6060c4b040498c5a19b42be8689143205244f440338d4a080c37286e70dd205d4313827700660a7460b870b015210a4033885700c21d442db874b013e057c3e982b10386158405187430bf20aac02484c48067189c2d584350066013414d810f086e113c07a82b3019501362d586e502ea105c13b819d009a016487682cf20ca1dac55487510b6e1e543888ddb070e0d4c051874f0f2617e40dd40598dce16ac3138058809b05d43138277009a03720afc15f0e91037637385ab00b310bc849885f106501360ce90ed059e2aa43a8875f0e9216dc388817b01ba362c6ed85f9088e07143a7403382ea00cc0ce90f88067031c06285ab02ea105c313829b021e10dc343805907f229941678d8b0e7606f43b58aa90ea20134225803305561fb43a481ab0c9905d648980930c4e1ad451686ee81d31ad41e581750b561764484844f122606c471585e501d105d604986270d6a1bbc12381a502e9038e10c80e2813710544078713077206bc04d864e843308641938be6843300045ab420b938e0c9c4f042078d6a16bc37586b0840b0c9c5d54201875211ac26441ff8d9a1b145fa411f835623b2022c4e3217500f619883271371009601e859f07aa2e1c012811f008907f625183c283f71bd45b241a983521fec41c400b801611842bd41f58c520a620a5c14b185a0fb41f08e8e82af138c0ab40eb81d6127a0a2c9df064e2712078c2bf01e1020e041812702890476368811c80f7005c03d41f383961c3a0f5c1eb175504860908e2283d7147c5e441d983c6077c567800513bd04760ca811c817302e43a140f1870a3dda05bc4c3018a02da004c63b0012049205bc0f105ed00f61eb83d5016e00f20ebc39507a907465208d4f0dfd071602581c5055213120e4c37f0391065e0818196839322b445b41c78a7a06b20dfc9af1c45065e0cb8a24835b1b1c7ef88e51f1d069e2ae8f70833f227c0824197867a2d120c6cc55041a21ac7ea8629012607840c68c68830b14744dd418183020d0c19e8aec830326f419c89ee825704ac73e812d1f0105fe0bf8180825704ac09c8e60830322ec3928e8882ff08e4117823b1d31025e3178096813b0e9c2644095813a02520bbc1e3012d05c60f1827a82db186c05b840908e610ca015c1e3005505ae44588eb02a904be09786f682bb1b2c44588eb1f1d056e09886f682a318c40ad86f4827b0e9c2a38636826323643db412f825e1efa083c1070cbd04be3cc84a08243146437b41079fde055206bcff31fea0f8c44440bd87ca10ca05dc0f5019611dc17940a1867e0832013c0270a3a147c50340999e72384a046c65519b5021e294893e80ab149458c40178002005a01cc09301ae05da014c08d06c600e200bc055002e00a43ec82df01f900a60c0851d0131005e02a801701fa02843ec814112e21fec16184d711460d040cf808709ee01ac23583630051021e00b8341010d02ae01b877e8143060400b83410a4e067a043c3350e31005e02a80170142021c0a0804f09ae228c0df87cd03ea02d2050c6b718c6057410380fd0b1a069c494837681330cd40eb4087802e013c04380b5114606fc27a87cc812318c420a864f0176202a043c055010e069c00b86b70b8603f422c8069009e16641b2877f013205ac04840998d6e082a048c055002e1adc2e180fd08b201a43bf8365010e069c02781bf01320bd4048839f03d631e2048c8a708ba1b5c480817f043212a404886ab0d02087c09e4099837e1b0463c839f0dba1414255408780aa005c35b85c31e420d9c0bb842d02e1005e02a80170362050426b808703e63dfc05088450309021e02a80170282135c3ec82c303f6228c05a85670e3500a68128f14802f015409781a7035a03f46bf81d1002e18840ff82eb03fa16e405a8aa109a214cc01481c90c5a02f44094029816a1af407e81bf184618e42f083351749005e02a812f1afe228c00b81d1034e06b401480b5010e)) (q (ReplayFast.packedGroup 6 0x2cf43138c8515fe001c8624091958a19ac70d8581002e2d1435980e516421b3c0488aff13ea11ac24084e30592015c0bc4091809218a41e58091168d039670d8017019a2d12065c57f0c6a202c406880f20b21eec46a40318062012606589bd1aea2d142f48049019b42e401340499aea2d1459e80e90dc2135c0668b3f0afe2b1459083c9022e03940e889f500920e7c2cd8f2b0f7e04d40e740499aea2d140248fa5074e25fc57f40e5819a2cfc59083c9167a03945a18b470cd21452074c0cd167e2b140728b431aea2d14838872b168e2c8439a83c9004e138c08b839f004a06347d840cd9aea2d142f180cc809303cc0e586e901d228f40728b43009226f416381050ce21f8c82c8c2f004e2cf440c82e081e703cc6ba8b45147a03945a18049137a041405380770bb62cf2079c0e5168601244de8b3f01d2041451e8ac520c21eec3f2902281d301244de80e5168604146ba8b45147a18c43178b47167e176c59e8077014e0d8c0c040499aea2d142f18ac501d22cf40728b43147a041459f862f01e62d1c02480f681e7039459f8b43020a28f40798aed0f1603de05381cb127503ce6ba8b4501ca2d0c0828a3d06c6029c18587d10f76009c0aa90b9164103a66ba85e9168903966ba8b4501bb17ac06640d18d2e23ac34d40cd937a032e1988ac4817b161c00540a7817a029c56c40bd800a279400080bc818b129401340bd97f20cac5b540a7864e2daa052cf63014a3cba01ccc71093600e41988aba8047004401185a9041d007e00f8a5c813f117469c4097873e1cd2046c63502fa3fbc3374081828a1b74038406d92fe0412031c5c90209011e5a089b11342078c4eb40398686126a00fc1d917bd002e038800b003d00a6038801f80020372005c00500162d3c00f86250e5e00140058b4f0bce00145718005008e2d84567800b169e007c31286b50cca177407184cd121a041200fc00501c2002c5a7802916ca179c2ee8b6101c611ac010400b8016007c002817a803f001400580e100e214bc06d81b10fb2164c126818f0265002e0028e9100e200e4002804700522d9443e8acf0ff6018c5b0806d03621f6404b801f06c20d7437686990812002c306406d80e21fec364800504560d2c1bc835d013605b408240638ff60bac310897108f202f41ae403980721b9c002804715c619940148b65159e43340318b610102038c2c7806d0c5a023406281950316029c30d8cdb04da004c839809e814f02340cc80050052018c866853f00e20384242852f01b6434c748408d800a2b3c0148b65008e1994571806316c202040718039219a163c29f887d00e22a9c396808d01c2149c2978b450fb2036a036c00515c6011c332802916ca2b3c3648b610dea202c3b6904d04a609543dc880f0e26416443c88070ce20b2c13c85a108ce0e841d5806d1671020631a88cb1b62236440587e10eda19c413c904c80c700a429f90cd0072001443e80710c2e018c74884791f0e068c4294063807217840718617000a2b3c0148b6515c61b2407086370f6e41442d9904d04a207ec31680cc80730014567802916ca2b8c1818047020a218c2c080390569011e0028acf00522d94364822b00e20b7c0778b4f008e219407c80db00c6029c5b080cb010204140d7852f03b61c2c070408181f22194040861d0391032e1bc834b0136041430e80d501ee072204dc6310135029e014804700c601c443280f90ff6001407786230bc204640db811f18c613ca031c07101f2062c00280ef169e2d9412882b906ee09a40828005159e1b241dc80398c6218e45b085e101c500a6002887d00e21b94014803900c6060c5a2403980e200a41b28363000a029c372887d0196187406880e500724314070852b01d10396002893281a3032c053807100520d9407c818b000a21f40d485ec81970014053802910fa01c41b280f903160b7c1b186e50bda188c14c81e904ea0a6c07280d10b7100a60388363000a011c014887d159e01c443180f30362036c29680e91a922cac0c481170196038c0eb83c904223e72065c1b303560d9420080ca81e7001402380a700e221f42c680630bd9011e0028b45000a389a014c00500e221f402380e300c62d1429480db0a4e00a2023c0a700e216c4023838100e20bac2f64047800a01c443e81a516c20bac023861701e607ba0d2c5b1014e19ac2f6417b82f62d12053c07101de177407180050bce2d84567836315c6029c08288630606161431782b4833b0c2c742865e831b409c2544153a04e054a01cc2df09d2070440f803903d209d20c1c527004e13a40704029805203820bdc52701c105de6d888e502a9057e4ee8005159905265bb8343139d051600b8cf0825302d45fa411395a20cf4105401988d20062087cb7506720d0c55e8005139903fe237856a81fb14745e440f588de079a074c205163503865058b0881bb03f438480fd0289036e06d8327066a0cc44a280051241036e4ad8341069224b4002891c81b314b45ce40c193420cf451940af8216042455f40a98a5a24fa051c327065a24c42968ae681432b0456885411585027e4b986ee8133049c72840978dd2162c212801f19e22f7c1938b4e80e301c42094093823603fc094408f970a18d45c0408b8a5a273a00dc01b1c2101864dc81df1471013635f81fe80971acc29c4027804e) (ReplayFast.packedGroup 6 0x78c12782df14bd02163fd814120e21cac270859f000a2f842bf8311003a42c434f86a3095e052c5b982490e7a0e040c8816d03160d7c3944063a1621a848388327010a018c5eb8141094a1d52042c005064e42c40428fcb01620394858869d0d42031425281410b16230a072c6a1179a0504252887a816f14b45d140b18f7a0012042c327000a1cac04287bd176502a61218a4e810b0c9c39585e900eb0cf44e840638ad20312002d0b10d4201d4062800509c2018c05485eb016202a42f285eb073e001400e84e1010a0cf400240b194ae0c944d3408593b2021451340a989c202a422f807521621a7486280268153018c1cf8075000a007427090710e5617a405480b10a3a33b2058c0b1120a147454740b18f6e414405881e3151226b455740b18f821da43db9051062a0bf45da89ad17d102a65e78d091536021617e81e31505018e1cf807521621aec27090710e5602142f585e901f2066c05480631a3234540a885c91a25018e858869d00ea02142f580b70e5641c4270801d0d4202c42378f6d09ba139c03140b199ba02c469a40b781861202058c53d09ba069a054cd0919b2349c69589ad0a7a13744084085a1621a740ac84e10bde42c434e847a80eb42c4350854d00e901962f5805d00ca06cc1c040758282138404284e1028201d2042c52d0a3e260a03ac97b0a46327a002c001000a01d42708b1521621a842a6400589c2000401880050a4e2c0a03cc527006100160008031000a41c42708b590a7a42c435d869d12fe18f408280f516a90016270872b176a2c940028331142101d600084e1015205042928030803b1bcc00e90b10d460c64270807904b9018e2538c90803b007485886a306321cac0318075010a17ac3798a03064a2c32042c72b00ea018c00e90b10d460c643509071094e0212033c06701d60e02042cb0d193202142f483251405021664a87bd191d01d603180750bd617a404290b10d460c6435084e120e21cac1e480b10a9a1294018855d0cd2167c26e903c81630f2458e8b1916263f2c28a808d01660122042c327003901d6031801d21621a8c18c86a1094e0c9c19889b680c7043424e802700c642c4351831920e212740a0877080c70074031810d00ea0cc40a090b10d460c64296891a80eb043403a8063028242c435183190bd617a40858943127a01fe1d4873480eb0434031814121621a8c18c872b021624da00ec075021a01fc379801c80ff1bcc03cc141004d01d685886a1094e42c43518319157e14b403a401d803a253203ad0b10d460c64496814102c100d62f2863d158e04f455e401da1621a8c18c80ae80130c740428009000241c436888b501da36144fa83f10265006e5f283c9177100260a18001003a01d400d8005016211bc0048027006a20f42fe848102f100d6002832d1076149c2fe810e801301d4002801b000202c4237807902861b94004867b05e2248c02f40098036000400e814300f201d400280b108de02dc45a805b024e009c00482331c910026042803509f201d423780010286007400d86d1001201fa05bc0b7014d01e603c8084816f00146e6867b016e39bc09c8f8a8163037419883431709029e0538233046e399a053ce63047a3e5203fceb7025a3e8a03cc00501e202c40e6407580ea0014000850a80eb0d0c002832d13a900d683880848037050c00d401d810a41c445a811c8037006c03c80270036045404285e500f20ef400e84650bbe41c435c86e51b0a1f74853815302323dda00dc0850bca41c436880010dca01d400d80a7006a1b9404286d10bca01d400d9071000201fa053c6e5010a1b442f28075003641c400084fb014d01d645a801d08ca021483886d1000201d404285df20e21b4400081d1097e13ec22b403593ea00d2053c08520e201fe08e845680eb047406780ed0371007600e86b90dca1c1200ec0850bca177c8388001000a029c0818a61057a007403f84f9028601d407281491d860e9408a810080ff050c0429071014e177c0818a61003a0004372807f023315c4067407f89fe01fc0dc80ce820702147bb86770fe6001404285df014e1b44000813f024a062c0ca81192172040a08cc0850da200042ef80a7027e04940c58195004e02140028d85020701943ee80ce814f02142f286d100021b94081801b024a0654053401b8d720c140e688a513d6006a081c08520e20014478801d02f1029e00288f102f100de2f48102802f005c5ea85e302322f3c5e9857f11fa1edc2d9803714a60b7c4658bd720e20d8c26b80a7095e28c4084825112a6207c5c881350fb500de00b8bd50bc62f3c08c8bd311fa1efc3c687b70f8615fc44988cb17ae41c41b184d7014e0c2c2578bd10212254c22c897f0efe2e4401b83a70a622ec208cc0170bd62f5203dc37900f62f545e881e113aa178c2f58bcf17a61b1404d4103867a275207fc327003103de27c802681e71b1407f4045891e15040df804480071b9c00140c9871e07f2063c0c7019103a64518b6081cb015c43b40c98192240206ec0dd13e60cb44ee40dd93ba0c9c00089c280ff14ec03f409183f205d40294063893a009a024c031032e00c45a28e1b000e2d0c2f38017167900c600380dd1685001e70d8049000e2d1400b8b3d0062014c0fc81028063001c70d8b45002e00c459e40078092018c01380490122))) (q (q (ReplayFast.packedGroup 6 0x740118050803b093c23680130192074a008c0150da201a422c877f018e027c6fb83670bd617a42d88031003a0dfc00881910982212c2364011807a092c83a803b0026004442e871d01062e4c5258b9101fe05c201ec0950626049c01e80730159007622c8381003a0934099401580620d040388029008e03bc026801501b621a422c80e106c601ac29380bc802b00c41a08014809b00c41a0802d00620d0401480470bce2fc40948635009a16c401f882d00e21f642c582c309120382023c02900e216c401883410bda010c4b8802c808700c41a0803f81fa02f2018c0e7006a26c402980710bd6178c2f4815f15922b1c01f9071008600c427e80468087014c0388035136217ac0af85e3159217a4563803f0a4a010c55f4053806a26c402985eb0bc617a40af8ac9158e01743de8ad080bb116435986e500ba415c432814680bb219c1b18ab90efe28cc02e8abd0a4e01ac018405d92fe04140ce803100b715540884053806a26c400580810122179c2ee80e9159213d485f87ff0e2638b405a8869157a014c2358d9103da1bec316836310ba067a023cabf0a3e2b0a021c7a900921474561403f8afe2b4409880cb1c46166c1cf83a9157e30dc0504035845600e401a8ddd00ba0e0201ac33d045600e401a803f03620124014800709ae0cc402d804700c6010c2118061157a017c56382c9074e160409181050b92030202fc22b0bb617942d482bd0902017a030c22b007200d401f81b100521acc198833d0a722ae42c58061158d018e372855d01421e52030c33d045600a44bf81050d660cc431e9057159a01dc0604047845600e401a803f036200a407b8006807f00fc01a404388de11a4566863d157900fe0218132806b0cc419e80290072001c496803f0266016c4fa84f909f600d402481a11c8900fe198833d005200e4003805b00c64224024803f09f200d40238e2b159a11bc72a4047866200a401c8007067a016c0319089007e13e401a88b10bbe089c0308e4905ca08cc726403f80b60cc419e8029007206245608047007e177c17282bd15920f5c05383c90131018e031892c80c30cc419e892d005200e4003806100c713f40ea406180b60cf41988867005200e400388b12112011c27c80351c9208bc1198e471c9a082411185e5007d011e02d8331067a00a40c48ac1007e177c2f28ac9008e08241e483d71d1d00fe19e8049066238ac3718acc807b035c44483e901f500d6057894d021a24b2019d0b915f100760c7811b108605ba003c005000e000400d85e50e560074591857f0bd626e4560821520e22cb4858869f0d3a138423d8209147201840c380d1007e1edc3e081050f5a1d5c30b8c3d0c5a183c128880305023fa416183dd02fe019c7f1401d800e00042f5801b000a0074270872b0066018c4d84033800e00042f285eb003642c434e8033009211ec032820906622d040ab4033800e000400d800521621a741988034800f000401b801b000a41c4395803d15822b4431a8007158e17a44d880751c4606b4406880f020a1e7c389803320462afc06a8a3280eb006c39590710141001e01b801b20e200f456880050e562b0403a800707920234059851480eb006c8388ad1000a1cac7e58ac0807b006c002801d09c241c4395803d00c62cb201ec0370162006c002801d09c21cac01e85e900c62c8a01ec063007900de00080370036001400e84e10e562b34031c1170792138c0128f6480af00045b1403780361cac0008b288037006c85886a1094a00dc02b872b00c60c9c03a4063806e015c03185e900360074069832717b9034e7b083a9199d018e02b803700c501d65dc84db1751015e00d90b10d421cac0698057094a131a02bc0d300ae01d40f085e50bd6006c188801d21621a7423d806504123d1c1f58e4681a7015c03a81e10bca17ac188801d21621a7423d82091e9501d62f5872b003a006c85886a100ea0c9c2f283110d3a11ec10480471e9501d627584e3094a280a02bc5e50bd60cf419389d6808b2ecc5f08bcd038e2f6a00dc0450bca006c39584e10b3e17ac00290b10d3a11ec1888057007a2eca02bc31107920c9c104804709c63fe2022c327003600dc5ee85e900c5006e1cf8037000a007485886bb09c241c439583790afe0c9c02b8bf3008a296c20281e3120a12bc3e287c10ed20c541808063120a1f043ab81e3177215fc115801b00561f542df863f042e1d0414589950eba098c83f828101a60b4a022c5990089018e19e80dc80af42c434e847b0e5613842cf85eb00ce0c9c2cc831121621a743598209008e1c140a54045a1621a7406190b10d42129c1de4037864e015c031839f000a00dc022812101661322022c72b00ae001403a8bb3008a2f0203ac72b003a001403184e10b3e17a403a83c909c63d9201bc0ed0b32015c002803701d503b602b8063073e001439580c4806f3f2c01b8bcc81d71cac0028bb101e614dc5d740e5929e3f2c4a940c582b602165d98fcb1799015e193805720e217a4188811280af1cac8388bbd00c60e7c0028be10afe166c3df878d00ae2f5c26e851680af00148388be10afe018c1cf859b0f6e1eb485886bb0e562ef41e485bf04261524316815517de19ac359906d0f7e1e3402b808508ca138c8224057800a1cac8388bbd0792015c27183f2810b41c45f0808503b6) (ReplayFast.packedGroup 6 0x2c7200cc0170d921ef407a853d1649005e5ac8107165900560018327066a002c4bf80130bc600142b4846f0902149400a80170a4e00ca00bcb25165a027457d401580060c9c19a800b12fe004c2f180050ad212b408b8153002a3ebc1e48079160500565208d211f75004e0018327006a0614002400f800a000c1938335001615a4066400d84ae3e72003c529000b000c1938005006a0cd400580490072001c27e89b70a3e26ea002c003064e0cd400580491b0a1acc19685e90bc600140068aef15d2138c1e48117001e2b9c051852b06ea2b9418185c315a5003e27e8495004a3ec2006c00d001e00460018327066a25fc005400f80060c9c19a800b0092001c27e80050bd617a46c28173029e003c1b18011161a2bec1008b2c8023004457c8023163900461d4852b0e6a2c2a007c003064e0cd4005804909fa135c00285eb1b0a053c0078b0d0a562bea007c00f00262be2007c3750a56037a006c003064e0cd40058049000e13f426b80050d9a17ac2f48d85020a00341b1800f002e00445708b190d160c0c00a401795ae2c7c5868303091a00561d481e4802318bc00186cd064e0f2408b81550f8a1f2c82c87cf0f42222c23e84b70972144c587400f8b0a1b3456d8b4d164601bc589400d820a00345a88b4d02ee2c8a006c00d00ae2c640ae8b28801b1ef4596816b163900160018327066a002c2f585e30bd201246c2832d006a2bc45928b5516921b3c007834b06c62d64002809b0209001600284fd0019003e0018327066a002c2f18add065a2bc400280491b0a2c9436785e9169213f458a83a909160c0c0f28105001b25fc4554003806a000c006800f002227542f18bce80230034001851d002a147401a89d2801f000c00680310672004401a800509fa003c28f89d3000a13f4007851f002b178c5e1401198e2178c5c0400f939e178c5d2400d80620d04038800d00860504016400d80620d0401f803100520d0400180e30bba003427b802d00e221943ec81b102a6007c1268249025500361a081ea800700c419c8015001a00740018019002a00c40068339003a000c0b1888f001e00442cc803106720054006801d0b62006c00b81db04b60b7c0fa401b8a52000a008c03106720054006801d0006003c2f4888c801f00c419c8015001a00740018035002100360068003002a00c401a802701160ce42f585e9001e17a405b833902c600bc00d8d85021216c42bf852d173a2da425781db03c6293416f80f913ea174414c85750ae20294314846b171500360188339002a003400e86e90006058c01a802f06c6022c19c801d1b0a17ac2f480b7118a03640b186cb0eaa14b446180c30c6a00ac526402f910a00766c284fd0f52001c8588b8918e22de435085eb0bd212945c2809716fd00360188003001a0066294890e801b00c40018015006a009c00680118a522752006d0b906c60d2c2f585e90032013c022800d0a5201ec00b400d97e62ef45eb810717dd000e01880150006003400880350d66247429c816680231acc2f5801106c6006429c895312b2257407285252172253200cc5eb0bd2009c85c801917ba02145f04019803a00645eb8b911762008e1d387348033007400c8023173602345c64023874e04f40628bbc803b2f4c5dc813d172d00462f48339121e25245bf801116f2012c85c88e6802304f4025810e801b000c00a86b300620ce46c2800d0bd617a40088949170a2dfc5bc85c309c62dd4009c3a70c6e299c2984011802a00342f585e91b0a000c018801b09fa0d8c008895512b225744a7807f1299004600a8d850fb206c412689f50265003600a8d8500061ba435985b1006a00e448e89d106c61bbc3ec820b0d0603742f781770c32276a001c0150d6616c40188035000636140068039107624743ec81b102a60acc6e680b90ba21bbc34185ef08be02240ac80bb019d003619c85e9001a004444b8b7f12aa2f84432845900d6016c3bf4011867236140088b6717122de417f87a906ea2dda008cd850036135c27e89f5002204341d48137025d00464a688650fb206c4526824d0492078c095400f9b0a2e1401b8bdd03262ee427e857f0d96003a006c5eb0bd2361435983390de21b14006857f0f7a2e1401b8193177213f4007c169175100365bf89550fb206c40a9824d21ba02e404486ee80070054007800d0bd617a40018bd717a61ef45e64003802a00342f585e9001e16c4018833900062e145bf8b89011e11bc7e5813b16f2111401340038bd617a40018011004e147485c8bc71f9602a4042401197e62dcc52f819d17de149c4bf8b9a800717ac359800320ae00442938b9a802300642938021172d003601a800d13a9003e00a86b3006a1b9400789c913aa004482b8164802300c400a8035018205944bf886913b600bc4eb400f836a00c419c800f121e14745bd400f802a17ac37286b300220b7c07c905706ca120400e800f049641d44cf82970026053413a401d9126149c441400f8b62005435986e50da241c42f49057001e0d9c07c8459017e027c04a8127015a06240558092801f03e416f8a8d10960c3c00e800f03ed004600a84590bd241c436886e50d6616c401880690efe0d9c6fb809f018e004437780230702093448c803c804701a422c877f018e027c1b380230862267c01e402386fe1b94377884b085a)) (q (ReplayFast.packedGroup 4 0x41c0278104801b00140018327065a21d4003c01300060c9c19a800b0bd2000c19383350016004c2f18005000e2d345aa800d160e04f42958b2921722c62006c01300060c9c19a800b001e001c1b18ae10dca178c5aa80050022041400a8b290fba27d408b83c90186290c108800c802b42e402a400f800a000c19383350016004c2f1800716aa015c0078b29169a04f40e3806d160d001e0018327066a002c00985e3000a001c5a4801516a203cc29b8b30802b000c19383350016004c2f180071692001400787dd13ea2c8c08b8016800f00140018327066a002c2b480cd000a004c0018327066a002c00a86d108de0d8c2f185690fba27d40038459003221bc592877f0d9a15fc063801d020a006c32f862f00f900764bf8ccc803715fc56b81050c5e13344bb8fbd14722bec16f80588033000c19383350016001408b80170026000c19383350016178c5998004802f11bc2b483c9020e3ebc082897f0901001e0018327066a002c00a80130bc600141b18017000e24fc497857f060614d449c4017800a000c1938529126d005600a800500060c9c19a800b0026178c2378525003242e400d8b59165a005c09e810512fe2c2a00dc5e30042021a00ccb1500422c7200ac003064e0cd400580130bc6001400a81050a4a006485c8b150f7a) (ReplayFast.packedGroup 1 0x6000400480408007000c1938335001600142f58012800b00340028003064e0cb40038af500260cd4005852515ce42e42f18ae915e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29697 : (runProg 6 (evenMask 217) (s29697,get4 s29697 0) p29697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h74 h76 h91 h94 h95 h100 h109 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s29697 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z7572,(R u1 Z6 1)⟩,⟨Z908,Z5145,Z908,Z908⟩,⟨Z1894,Z5548,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6508,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z264,(R Z4326 u91 91),Z264,Z264⟩,⟨(R (R Z1098 u30 30) u54 54),Z5276,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z5737,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u116 Z2916 116),Z6786,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5367,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2291 u76 76),(R Z5834 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R Z5030 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5438 u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6124 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7188,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,Z7661,(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z5174,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1951,Z5608,Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z6656,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4356 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5298,Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z5764 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4919,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u28 Z1351 28),Z5383,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5850,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z771 12),(R Z5058 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u36 Z1715 36),(R Z5466 u91 91),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6212,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3722,Z7240,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4150,Z7843,(R u65 Z67 65)⟩,⟨(R u116 Z1000 116),Z5204,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u7 Z1987 7),(R Z5631 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,(R Z6731 u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),(R Z4524 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5318 u91 91),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2225,Z5783,Z2225,Z2225⟩,⟨(R u57 Z3021 57),Z6857,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,Z4948,Z602,Z602⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5399,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2413,Z5968,Z2413,Z2413⟩,⟨Z3500,(R Z7074 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),Z5084,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R (R Z5482 u91 91) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2638 u52 52),Z6300,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3783,Z7293,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4249,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1047,(R Z5227 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z5715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2873,Z6750,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z344 7),Z4610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,Z5337,Z1221,Z1221⟩,⟨(R u36 Z2250 36),(R Z5817 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u116 Z3105 116),Z6878,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z651 u109 109),Z4975,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u95 Z1582 95),Z5415,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2450 u109 109),(R Z6032 u74 74),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3550,(R Z7148 u74 74),Z3550,Z3550⟩⟩,⟨⟨Z879,(R Z5101 u91 91),Z879,Z879⟩,⟨(R u36 Z1823 36),(R Z5498 u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u116 Z2699 116),Z6420,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3826,Z7490,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z7585,(R u1 Z17 1)⟩,⟨Z912,Z5151,Z912,Z912⟩,⟨Z1900,(R Z5562 u109 109),Z1900,Z1900⟩,⟨Z2761,Z6524,Z2761,Z2761⟩⟩,⟨⟨Z269,(R Z4334 u91 91),Z269,Z269⟩,⟨Z1105,Z5280,Z1105,Z1105⟩,⟨(R Z2082 u100 100),Z5752,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2928 u128 128),Z6793,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z4682,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2296 46),Z5838,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3322,Z6912,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R Z5035 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5442 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6160 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3653,Z7196,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u109 109),Z7707,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z5184,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1963,Z5613,Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z6680,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4368 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5303,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5768,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z2960 121),Z6818,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4932,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1398 28),Z5387,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5855,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3390,(R Z7045 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z788,Z5069,Z788,Z788⟩,⟨(R u36 Z1726 36),(R Z5470 u91 91),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2599 116),Z6236,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3754,Z7267,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4170,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5209 u91 91),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u7 Z1995 7),Z5639,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,(R Z6735 u74 74),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z332 71),(R Z4560 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R Z5322 u91 91),Z1197,Z1197⟩,⟨Z2235,Z5787,Z2235,Z2235⟩,⟨(R u57 Z3031 57),Z6862,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z615,(R Z4953 u91 91),Z615,Z615⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5403,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2425,Z5980,Z2425,Z2425⟩,⟨Z3517,(R Z7089 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),(R Z5088 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1773 36),(R (R Z5486 u91 91) u109 109),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 Z2646 116),Z6332,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3789,Z7314,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4262,Z194,Z194⟩,⟨Z1058,Z5237,Z1058,Z1058⟩,⟨(R u36 Z2041 36),(R Z5725 u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2877,Z6756,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z364 71),(R Z4628 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1225,Z5343,Z1225,Z1225⟩,⟨(R u36 Z2256 36),(R Z5821 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6886 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z657,(R Z4983 u109 109),Z657,Z657⟩,⟨(R u95 Z1594 95),(R Z5421 u91 91),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2454,Z6048,Z2454,Z2454⟩,⟨Z3570,(R Z7159 u74 74),Z3570,Z3570⟩⟩,⟨⟨Z891,Z5112,Z891,Z891⟩,⟨(R u36 Z1831 36),(R Z5502 u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2707 116),Z6436,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7608,(R u65 Z21 65)⟩,⟨Z916,Z5160,Z916,Z916⟩,⟨(R Z1921 u109 109),Z5574,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2769,Z6612,Z2769,Z2769⟩⟩,⟨⟨Z291,(R Z4342 u91 91),Z291,Z291⟩,⟨Z1115,(R Z5288 u109 109),Z1115,Z1115⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z6800,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4699,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨(R u46 Z2304 46),Z5842,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3331,Z6934,Z3331,Z3331⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5043,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1695 65),(R Z5457 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6176,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7209,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,Z7798,(R u1 Z41 1)⟩,⟨Z973,Z5191,Z973,Z973⟩,⟨(R Z1972 u110 110),Z5618,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2827,(R Z6713 u74 74),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4430,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5307,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨(R u121 Z2964 121),Z6831,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4939,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5391 u109 109),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u46 Z2370 46),Z5863,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3441,(R Z7049 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z800,(R Z5073 u91 91),Z800,Z800⟩,⟨Z1744,(R Z5474 u91 91),Z1744,Z1744⟩,⟨Z2613,Z6252,Z2613,Z2613⟩,⟨Z3761,Z7274,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5214 u91 91) u109 109),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5649,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,(R Z6741 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z336 7),Z4578,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R Z5326 u91 91),Z1205,Z1205⟩,⟨Z2239,(R Z5793 u109 109),Z2239,Z2239⟩,⟨(R u121 Z3045 121),Z6866,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z625,(R (R Z4958 u91 91) u109 109),Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5407,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2433,Z6004,Z2433,Z2433⟩,⟨Z3524,(R Z7112 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z5093 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u100 100),(R Z5490 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,Z6356,Z2652,Z2652⟩,⟨Z3805,Z7337,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4282 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5264,Z1073,Z1073⟩,⟨Z2054,(R Z5729 u109 109),Z2054,Z2054⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6760,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4640 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1230,Z5347,Z1230,Z1230⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z5826 u109 109),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3211,(R Z6890 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5004 u109 109),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u95 (R Z1602 u91 91) 95),(R Z5429 u91 91),(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨Z2487,Z6076,Z2487,Z2487⟩,⟨Z3596,(R Z7167 u74 74),Z3596,Z3596⟩⟩,⟨⟨Z897,Z5123,Z897,Z897⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5506 u91 91),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6464,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨Z3837,Z7517,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,Z7615,(R u65 Z26 65)⟩,⟨Z940,(R Z5169 u109 109),Z940,Z940⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u126 Z2803 126),Z6636,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z296,(R Z4350 u91 91),Z296,Z296⟩,⟨(R Z1124 u94 94),Z5292,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z5760,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),Z6807,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,Z4722,Z519,Z519⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),Z5379,(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2313,Z5846,Z2313,Z2313⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5051,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1703 65),(R Z5462 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3713,Z7222,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u91 91),Z7824,(R u1 Z45 1)⟩,⟨(R u28 Z981 28),Z5199,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,(R Z5627 u109 109),Z1977,Z1977⟩,⟨Z2836,Z6723,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),Z4514,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5313 u91 91),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2214,Z5778,Z2214,Z2214⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6835,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4944 u109 109),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5395 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2405,Z5956,Z2405,Z2405⟩,⟨Z3449,(R Z7056 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R Z807 u76 76),Z5079,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1757,(R Z5478 u91 91),Z1757,Z1757⟩,⟨Z2632,Z6276,Z2632,Z2632⟩,⟨Z3776,Z7283,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4224 u109 109),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1038,(R Z5218 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z5711,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R Z6745 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z340 7),Z4594,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5333,Z1212,Z1212⟩,⟨(R u36 Z2244 36),Z5802,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3056 121),Z6873,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z646,(R Z4963 u91 91),Z646,Z646⟩,⟨(R u95 Z1485 95),Z5411,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2444,Z6016,Z2444,Z2444⟩,⟨Z3545,(R Z7127 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z859,(R Z5097 u91 91),Z859,Z859⟩,⟨Z1817,(R Z5494 u91 91),Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z6392,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3821,Z7405,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4305,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨Z2070,Z5733,Z2070,Z2070⟩,⟨Z2907,Z6768,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z392 1),Z4650,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1234,Z5363,Z1234,Z1234⟩,⟨Z2271,(R Z5830 u109 109),Z2271,Z2271⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6896 u74 74),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z705,Z5014,Z705,Z705⟩,⟨Z1606,(R Z5434 u91 91),Z1606,Z1606⟩,⟨(R (R Z2503 u110 110) u128 128),Z6100,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3619,Z7180,Z3619,Z3619⟩⟩,⟨⟨Z903,(R Z5140 u109 109),Z903,Z903⟩,⟨Z1871,Z5514,Z1871,Z1871⟩,⟨Z2735,Z6480,Z2735,Z2735⟩,⟨Z3859,Z7548,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,Z7573,(R u1 Z10 1)⟩,⟨Z909,Z5148,Z909,Z909⟩,⟨Z1895,Z5550,Z1895,Z1895⟩,⟨Z2748,Z6512,Z2748,Z2748⟩⟩,⟨⟨Z265,(R Z4328 u91 91),Z265,Z265⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5277 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z5738,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u116 Z2917 116),Z6787,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4670,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5368,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5835 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3319,Z6902,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z5031 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5439 u91 91),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R Z6128 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z7190,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,Z7673,(R u65 Z31 65)⟩,⟨Z966,Z5175,Z966,Z966⟩,⟨Z1954,(R Z5609 u109 109),Z1954,Z1954⟩,⟨(R u126 Z2813 126),Z6660,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4358 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5299,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z5765 u109 109),Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z6814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4922 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1395 28),Z5384,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5851,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3385,(R Z7037 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z777 12),Z5063,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1720,(R Z5467 u91 91),Z1720,Z1720⟩,⟨(R u116 Z2590 116),Z6216,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3738,Z7243,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4154,Z7847,(R u65 Z68 65)⟩,⟨(R u116 Z1003 116),Z5205,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2849,(R Z6732 u74 74),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z329 71),Z4535,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5319 u91 91) u109 109),Z1182,Z1182⟩,⟨Z2226,Z5784,Z2226,Z2226⟩,⟨(R u57 Z3022 57),Z6858,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z603,Z4949,Z603,Z603⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5400,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2417,Z5970,Z2417,Z2417⟩,⟨Z3501,(R Z7076 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z5085,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R (R Z5483 u91 91) u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2642 116),Z6304,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,Z7294,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4252,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,Z5229,Z1049,Z1049⟩,⟨Z2024,Z5716,Z2024,Z2024⟩,⟨Z2874,Z6751,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),Z4618,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5338,Z1222,Z1222⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z5818 u109 109),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6880,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z652,Z4976,Z652,Z652⟩,⟨(R u95 Z1583 95),Z5416,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2451 u109 109),Z6036,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3551,(R Z7153 u74 74),Z3551,Z3551⟩⟩,⟨⟨Z882,(R Z5107 u109 109),Z882,Z882⟩,⟨(R u36 Z1825 36),(R Z5499 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2701 116),Z6424,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3827,Z7493,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7587,(R u1 Z18 1)⟩,⟨Z913,Z5153,Z913,Z913⟩,⟨Z1903,Z5566,Z1903,Z1903⟩,⟨Z2764,Z6532,Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z4336 u91 91),Z270,Z270⟩,⟨Z1108,(R Z5285 u109 109),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5753 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4693,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),Z5372,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2297 46),Z5839,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3324,Z6919,Z3324,Z3324⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5038,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1689 65),(R Z5454 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6168 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z7197,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,Z7713,(R u1 Z36 1)⟩,⟨Z970,Z5187,Z970,Z970⟩,⟨Z1966,Z5615,Z1966,Z1966⟩,⟨Z2821,Z6688,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5304,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5769,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4934,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1399 28),Z5388,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5856,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3415,(R Z7046 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z794,Z5070,Z794,Z794⟩,⟨(R u36 Z1728 36),(R Z5471 u91 91),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u116 Z2602 116),Z6240,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3756,Z7268,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4171,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1012 116),(R Z5211 u91 91),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u7 Z1996 7),Z5642,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,(R Z6736 u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z333 71),Z4562,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,(R Z5323 u91 91),Z1198,Z1198⟩,⟨Z2236,Z5788,Z2236,Z2236⟩,⟨(R u57 Z3032 57),Z6863,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z618,(R Z4955 u91 91),Z618,Z618⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨Z2426,Z5984,Z2426,Z2426⟩,⟨Z3519,(R Z7091 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R Z5089 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5487 u91 91) u109 109),Z1791,Z1791⟩,⟨(R u116 Z2647 116),Z6340,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3791,Z7326,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4274,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z5240,Z1064,Z1064⟩,⟨(R u36 Z2042 36),(R Z5726 u109 109),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,Z6757,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R Z4631 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1226,(R Z5344 u109 109),Z1226,Z1226⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z5822 u109 109),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R u126 Z3197 126),(R Z6887 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R u95 Z1595 95),(R Z5424 u91 91),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2463,Z6052,Z2463,Z2463⟩,⟨Z3589,(R Z7160 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z892,Z5114,Z892,Z892⟩,⟨(R u36 Z1833 36),(R Z5503 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2710 116),Z6440,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3831,Z7506,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3942 u109 109),Z7609,(R u65 Z22 65)⟩,⟨Z917,(R Z5165 u109 109),Z917,Z917⟩,⟨(R Z1922 u109 109),Z5575,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2770,Z6620,Z2770,Z2770⟩⟩,⟨⟨Z293,(R Z4344 u91 91),Z293,Z293⟩,⟨Z1118,(R Z5289 u109 109),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6801,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z499 12),Z4703,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u28 Z1302 28),Z5376,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2306,Z5843,Z2306,Z2306⟩,⟨Z3335,Z6940,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z5047,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5458 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,Z7212,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,Z7799,(R u1 Z42 1)⟩,⟨(R u28 Z975 28),(R Z5193 u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1974 u110 110),Z5621,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2828,Z6714,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),(R Z4438 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5309,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2210,Z5773,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6832,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4941,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1403 28),(R Z5392 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨Z3443,(R Z7052 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z804,Z5075,Z804,Z804⟩,⟨Z1746,(R Z5475 u91 91),Z1746,Z1746⟩,⟨Z2625,Z6264,Z2625,Z2625⟩,⟨Z3762,Z7275,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z5215 u91 91),Z1025,Z1025⟩,⟨(R u71 Z2012 71),Z5708,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,(R Z6742 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,Z5327,Z1207,Z1207⟩,⟨Z2240,(R Z5794 u109 109),Z2240,Z2240⟩,⟨(R u121 Z3046 121),Z6869,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,(R Z4959 u91 91),Z626,Z626⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5408,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2434,Z6006,Z2434,Z2434⟩,⟨Z3528,(R Z7114 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5094 u91 91) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R Z5491 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6360,Z2656,Z2656⟩,⟨Z3806,Z7347,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4295,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,Z5268,Z1074,Z1074⟩,⟨Z2058,(R Z5730 u109 109),Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),Z6761,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4642 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1231,Z5348,Z1231,Z1231⟩,⟨(R u12 Z2261 12),(R Z5827 u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6893 u74 74),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5005,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 Z1603 95),(R Z5430 u91 91),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2489,Z6080,Z2489,Z2489⟩,⟨Z3613,Z7173,Z3613,Z3613⟩⟩,⟨⟨Z899,Z5124,Z899,Z899⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5507 u91 91),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6468,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3840,Z7539,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,Z7619,(R u65 Z27 65)⟩,⟨Z942,(R Z5170 u109 109),Z942,Z942⟩,⟨Z1928,Z5583,Z1928,Z1928⟩,⟨(R u126 Z2806 126),Z6640,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z297,(R Z4351 u91 91),Z297,Z297⟩,⟨(R Z1126 u94 94),Z5293,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u109 109),(R Z5761 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2953 121),Z6810,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4905,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5380,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2321 u61 61),Z5847,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3375,Z6966,Z3375,Z3375⟩⟩,⟨⟨Z758,Z5052,Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5463 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6204,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z7230,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u91 91),Z7826,(R u65 Z62 65)⟩,⟨(R u28 Z984 28),(R Z5200 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z5628 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,Z6724,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),Z4516,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5314 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z5779,Z2220,Z2220⟩,⟨Z3018,Z6836,Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4945,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1407 28),(R Z5396 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2406,(R Z5960 u74 74),Z2406,Z2406⟩,⟨Z3472,(R Z7062 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R Z809 u76 76),(R Z5080 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,(R Z5479 u91 91),Z1758,Z1758⟩,⟨(R Z2634 u52 52),Z6280,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,Z7284,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4235,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1041,(R Z5219 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,(R Z6747 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z341 7),Z4598,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1213,Z5334,Z1213,Z1213⟩,⟨(R u12 Z2246 12),Z5807,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3058 121),Z6874,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4964 u91 91),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u95 Z1487 95),Z5412,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2446,Z6020,Z2446,Z2446⟩,⟨Z3546,(R Z7145 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z864,(R Z5098 u91 91),Z864,Z864⟩,⟨(R u36 Z1819 36),(R Z5495 u91 91),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2694 116),Z6400,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,Z7417,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,Z4306,Z247,Z247⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨Z2071,Z5734,Z2071,Z2071⟩,⟨(R u116 Z2910 116),Z6773,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5364,Z1235,Z1235⟩,⟨Z2274,(R Z5831 u109 109),Z2274,Z2274⟩,⟨(R u95 Z3255 95),(R Z6897 u74 74),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u7 Z707 7),Z5016,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1623 28),(R (R Z5435 u91 91) u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6104 u74 74),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩,⟨⟨Z904,Z5141,Z904,Z904⟩,⟨Z1873,Z5517,Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),Z6484,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3860,Z7552,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z7582,(R u1 Z13 1)⟩,⟨Z910,(R Z5149 u109 109),Z910,Z910⟩,⟨Z1897,(R Z5559 u109 109),Z1897,Z1897⟩,⟨Z2757,Z6516,Z2757,Z2757⟩⟩,⟨⟨Z267,(R Z4330 u91 91),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z5278,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z5742,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2920,Z6788,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z431 65),Z4674,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5369,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5836 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3320,Z6909,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5440 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6146 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,Z7674,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),Z5176,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6664,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4362 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),(R Z5766 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2958 121),Z6815,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4928,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1396 28),Z5385,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5852,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3386,(R Z7038 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z782,Z5067,Z782,Z782⟩,⟨(R u36 Z1723 36),(R Z5468 u91 91),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2596,Z6224,Z2596,Z2596⟩,⟨Z3742,Z7265,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4162,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1006 116),Z5206,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1992 7),Z5634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,(R Z6733 u74 74),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5320 u91 91),Z1193,Z1193⟩,⟨Z2233,Z5785,Z2233,Z2233⟩,⟨(R u57 Z3029 57),Z6859,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z605,Z4950,Z605,Z605⟩,⟨(R u28 Z1412 28),Z5401,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2418,Z5972,Z2418,Z2418⟩,⟨Z3505,(R Z7077 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),Z5086,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R (R Z5484 u91 91) u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2643 116),Z6308,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3786,Z7295,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4254 u91 91),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1051,Z5230,Z1051,Z1051⟩,⟨Z2030,(R Z5717 u109 109),Z2030,Z2030⟩,⟨Z2875,Z6752,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z362 71),(R Z4622 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,Z5341,Z1223,Z1223⟩,⟨(R u12 Z2252 12),(R Z5819 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6884 u74 74),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z653,Z4980,Z653,Z653⟩,⟨(R u95 Z1588 95),Z5417,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2452,Z6040,Z2452,Z2452⟩,⟨Z3564,(R Z7154 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z885,Z5108,Z885,Z885⟩,⟨(R u36 Z1827 36),(R Z5500 u91 91),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 Z2703 116),Z6428,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3828,Z7495,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7605,(R u65 Z19 65)⟩,⟨Z914,Z5154,Z914,Z914⟩,⟨(R Z1919 u109 109),Z5569,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2766,Z6604,Z2766,Z2766⟩⟩,⟨⟨Z288,(R (R Z4338 u91 91) u109 109),Z288,Z288⟩,⟨Z1109,(R Z5286 u109 109),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z5754,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z6798,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4695,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2299 46),Z5840,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z5455 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z7198,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,Z7718,(R u1 Z38 1)⟩,⟨Z971,Z5188,Z971,Z971⟩,⟨Z1969,Z5616,Z1969,Z1969⟩,⟨Z2825,Z6692,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4396,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6823,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4937 u91 91),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5389,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5858,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3425,(R Z7047 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z798,Z5071,Z798,Z798⟩,⟨Z1729,(R Z5472 u91 91),Z1729,Z1729⟩,⟨Z2605,Z6244,Z2605,Z2605⟩,⟨Z3757,Z7269,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4174,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1015 116),(R Z5212 u91 91),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1997 7),Z5643,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,(R Z6737 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z334,Z4570,Z334,Z334⟩,⟨Z1203,(R Z5324 u91 91),Z1203,Z1203⟩,⟨Z2237,(R Z5789 u109 109),Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z6864,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R Z4956 u91 91),Z620,Z620⟩,⟨Z1464,Z5405,Z1464,Z1464⟩,⟨Z2427,Z5988,Z2427,Z2427⟩,⟨Z3521,(R Z7101 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R Z5091 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,(R Z5488 u91 91),Z1802,Z1802⟩,⟨(R u116 Z2649 116),Z6348,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,Z7327,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4278,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5258,Z1070,Z1070⟩,⟨Z2044,(R Z5727 u109 109),Z2044,Z2044⟩,⟨Z2888,Z6758,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),(R Z4633 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5345,Z1228,Z1228⟩,⟨(R u12 Z2258 12),(R Z5823 u109 109),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3204 126),(R Z6888 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z680,Z4989,Z680,Z680⟩,⟨(R u95 (R Z1600 u91 91) 95),(R Z5426 u91 91),(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨(R Z2479 u64 64),Z6056,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3591,(R Z7163 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z894,(R Z5119 u109 109),Z894,Z894⟩,⟨(R u36 Z1836 36),(R Z5504 u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6448,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3833,Z7507,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,Z7613,(R u65 Z23 65)⟩,⟨Z926,(R Z5167 u109 109),Z926,Z926⟩,⟨(R Z1923 u109 109),Z5577,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2771,Z6628,Z2771,Z2771⟩⟩,⟨⟨Z294,(R Z4346 u91 91),Z294,Z294⟩,⟨Z1121,(R Z5290 u109 109),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),Z6802,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4707,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5377,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2308,Z5844,Z2308,Z2308⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5048,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1700 65),(R Z5460 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6184,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7216,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z7808,(R u1 Z43 1)⟩,⟨Z976,Z5194,Z976,Z976⟩,⟨(R Z1975 u110 110),(R Z5625 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2830,Z6718,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),Z4451,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5310,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6833,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4942,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5393 u109 109),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2402,Z5867,Z2402,Z2402⟩,⟨Z3445,(R Z7054 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R Z805 u76 76),Z5077,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1755,(R Z5476 u91 91),Z1755,Z1755⟩,⟨Z2626,Z6268,Z2626,Z2626⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4221 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R Z5216 u91 91),Z1028,Z1028⟩,⟨(R u71 Z2013 71),(R Z5709 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,(R Z6743 u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4590 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1209,Z5329,Z1209,Z1209⟩,⟨Z2241,(R Z5795 u109 109),Z2241,Z2241⟩,⟨(R u121 Z3047 121),Z6870,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z628,(R Z4960 u91 91),Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5409,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2435,Z6008,Z2435,Z2435⟩,⟨Z3530,(R Z7122 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R Z5095 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u100 100),(R Z5492 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,Z6376,Z2657,Z2657⟩,⟨Z3809,Z7380,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4298,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z5269 u109 109),Z1075,Z1075⟩,⟨Z2059,(R Z5731 u109 109),Z2059,Z2059⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6763,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4644 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1232,Z5349,Z1232,Z1232⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z5828 u109 109),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6894 u74 74),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5010,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u95 (R Z1604 u91 91) 95),(R Z5432 u91 91),(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨Z2498,Z6084,Z2498,Z2498⟩,⟨Z3616,Z7174,Z3616,Z3616⟩⟩,⟨⟨Z901,Z5125,Z901,Z901⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5508 u91 91),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6472,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨Z3854,Z7541,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4064 u91 91),Z7624,(R u65 Z28 65)⟩,⟨Z943,(R Z5171 u109 109),Z943,Z943⟩,⟨Z1931,Z5585,Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z6644,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R Z4354 u91 91),Z298,Z298⟩,⟨(R Z1127 u94 94),Z5295,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z5762 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z6811,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4906 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),Z5381,(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5848,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨Z762,Z5053,Z762,Z762⟩,⟨Z1706,(R Z5464 u91 91),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6208,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z7231,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,Z7827,(R u65 Z64 65)⟩,⟨(R u28 Z987 28),Z5201,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),(R Z5629 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z6725,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z326 71),Z4520,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5316 u91 91),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2222,Z5780,Z2222,Z2222⟩,⟨(R u57 Z3019 57),Z6838,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4946,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5397,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨Z3491,(R Z7064 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R Z810 u76 76),Z5081,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1759 u100 100),(R Z5480 u91 91),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u52 52),Z6284,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,Z7286,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4236,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1044,(R Z5220 u91 91),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z5713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,Z6748,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,Z5335,Z1217,Z1217⟩,⟨(R u36 Z2247 36),Z5808,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨(R Z649 u109 109),(R Z4965 u91 91),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1498 u94 94),Z5413,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2448 u109 109),Z6028,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3547,(R Z7146 u74 74),Z3547,Z3547⟩⟩,⟨⟨Z875,(R Z5099 u91 91),Z875,Z875⟩,⟨(R u36 Z1820 36),(R Z5496 u91 91),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2696 116),Z6404,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3824,Z7428,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z261,Z4308,Z261,Z261⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z2072,Z5735,Z2072,Z2072⟩,⟨(R u116 Z2911 116),Z6779,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4655,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5365 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,(R Z5832 u109 109),Z2280,Z2280⟩,⟨(R u95 Z3257 95),(R Z6898 u74 74),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5436 u91 91),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6108 u74 74),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3642,Z7183,Z3642,Z3642⟩⟩,⟨⟨Z905,Z5142,Z905,Z905⟩,⟨Z1879,(R Z5543 u109 109),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6492,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,Z7557,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7583,(R u1 Z15 1)⟩,⟨Z911,Z5150,Z911,Z911⟩,⟨Z1898,(R Z5561 u109 109),Z1898,Z1898⟩,⟨Z2758,Z6520,Z2758,Z2758⟩⟩,⟨⟨Z268,(R Z4332 u91 91),Z268,Z268⟩,⟨Z1103,Z5279,Z1103,Z1103⟩,⟨(R Z2081 u100 100),Z5749,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2923 116),Z6789,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4675,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1270 121),Z5370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5837 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R Z5034 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5441 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6148 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7195,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4088,Z7706,(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z5178,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1962,Z5611,Z1962,Z1962⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4364 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5302,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z5767 u109 109),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4929 u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5386,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5854,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3388,(R Z7041 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z787,Z5068,Z787,Z787⟩,⟨(R u36 Z1724 36),(R Z5469 u91 91),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2598 116),Z6232,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3752,Z7266,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4166,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,(R Z5208 u91 91),Z1008,Z1008⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z6734 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z331 71),Z4546,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5321 u91 91),Z1195,Z1195⟩,⟨Z2234,Z5786,Z2234,Z2234⟩,⟨(R u57 Z3030 57),Z6860,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,Z4951,Z609,Z609⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5402,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2423,Z5976,Z2423,Z2423⟩,⟨Z3506,(R Z7087 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),Z5087,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5485 u91 91) u109 109),Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6328,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3787,Z7301,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4256 u91 91),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1053,Z5234,Z1053,Z1053⟩,⟨(R u36 Z2036 36),Z5718,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2876,Z6753,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),(R Z4624 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5342,Z1224,Z1224⟩,⟨(R u36 Z2253 36),(R Z5820 u109 109),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6885 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z654,Z4981,Z654,Z654⟩,⟨(R u95 Z1589 95),(R Z5418 u91 91),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2453 u109 109),Z6044,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3568,(R Z7158 u74 74),Z3568,Z3568⟩⟩,⟨⟨Z888,Z5110,Z888,Z888⟩,⟨(R u36 Z1829 36),(R Z5501 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 Z2705 116),Z6432,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3829,Z7496,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7607,(R u65 Z20 65)⟩,⟨Z915,Z5156,Z915,Z915⟩,⟨Z1920,Z5571,Z1920,Z1920⟩,⟨Z2767,Z6608,Z2767,Z2767⟩⟩,⟨⟨Z289,(R (R Z4340 u91 91) u109 109),Z289,Z289⟩,⟨Z1114,(R Z5287 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6799,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z465,Z4698,Z465,Z465⟩,⟨(R Z1282 u91 91),(R Z5374 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2300 46),Z5841,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z5041,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R Z5456 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6174,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7199,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,Z7719,(R u1 Z40 1)⟩,⟨(R u28 Z972 28),Z5189,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1971 u110 110),(R Z5617 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2826,Z6708,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4403,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5306,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5771,Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z6824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4938,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 Z1401 28),(R Z5390 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5859,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3427,(R Z7048 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z799,Z5072,Z799,Z799⟩,⟨Z1743,(R (R Z5473 u91 91) u109 109),Z1743,Z1743⟩,⟨Z2611,Z6248,Z2611,Z2611⟩,⟨Z3759,Z7273,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4176,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5213 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2007 71),Z5645,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,(R Z6740 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z335 7),Z4571,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1204,(R Z5325 u91 91),Z1204,Z1204⟩,⟨Z2238,(R Z5792 u109 109),Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z6865,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,(R Z4957 u91 91),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5406,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2432,Z6000,Z2432,Z2432⟩,⟨Z3522,(R Z7107 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R Z5092 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5489 u91 91),Z1805,Z1805⟩,⟨Z2651,Z6352,Z2651,Z2651⟩,⟨Z3803,Z7329,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4280,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5260 u109 109),Z1072,Z1072⟩,⟨(R u36 Z2047 36),(R Z5728 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6759,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4636 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1229,Z5346,Z1229,Z1229⟩,⟨(R u36 Z2259 36),(R Z5824 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6889 u74 74),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5002,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u95 (R Z1601 u91 91) 95),(R Z5428 u91 91),(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨Z2485,Z6060,Z2485,Z2485⟩,⟨Z3594,(R Z7164 u74 74),Z3594,Z3594⟩⟩,⟨⟨Z895,Z5120,Z895,Z895⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5505 u91 91),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6452,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3835,Z7516,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,Z7614,(R u65 Z25 65)⟩,⟨Z938,(R Z5168 u109 109),Z938,Z938⟩,⟨Z1924,Z5578,Z1924,Z1924⟩,⟨(R u126 Z2800 126),Z6632,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z295,(R Z4348 u91 91),Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z5291 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z5759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2950 121),Z6806,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4709,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5378,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3372,Z6954,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z5050,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5461 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6188,Z2556,Z2556⟩,⟨Z3696,Z7219,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,Z7823,(R u1 Z44 1)⟩,⟨(R u28 Z978 28),Z5198,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1976 u110 110),(R Z5626 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2833,Z6720,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5311,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z5776,Z2213,Z2213⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6834,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4943,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1405 28),(R Z5394 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2404,Z5870,Z2404,Z2404⟩,⟨Z3446,(R Z7055 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R Z806 u76 76),Z5078,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R Z5477 u91 91),Z1756,Z1756⟩,⟨Z2631,Z6272,Z2631,Z2631⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4222 u109 109),Z141,Z141⟩,⟨Z1032,(R Z5217 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z5710,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,(R Z6744 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),(R Z4592 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5331,Z1210,Z1210⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨(R u121 Z3055 121),Z6871,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z631,(R Z4962 u91 91),Z631,Z631⟩,⟨(R u95 Z1484 95),Z5410,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2437,Z6012,Z2437,Z2437⟩,⟨Z3534,(R Z7124 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z5096 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u100 100),(R Z5493 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2665,Z6380,Z2665,Z2665⟩,⟨Z3818,Z7392,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨Z2064,Z5732,Z2064,Z2064⟩,⟨(R u116 Z2905 116),Z6766,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z387,(R Z4646 u109 109),Z387,Z387⟩,⟨Z1233,Z5350,Z1233,Z1233⟩,⟨Z2269,(R Z5829 u109 109),Z2269,Z2269⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6895 u74 74),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5013 u109 109),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z5433 u91 91),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6092,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3617,Z7176,Z3617,Z3617⟩⟩,⟨⟨Z902,Z5138,Z902,Z902⟩,⟨(R (R u36 Z1844 36) u52 52),Z5511,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2719,Z6476,Z2719,Z2719⟩,⟨Z3858,Z7547,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,Z7637,(R u65 Z29 65)⟩,⟨Z947,Z5172,Z947,Z947⟩,⟨Z1937,(R Z5600 u109 109),Z1937,Z1937⟩,⟨(R u126 Z2809 126),Z6652,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4355 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),Z5297,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2137 46),(R Z5763 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4913 u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u28 Z1349 28),(R Z5382 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5849,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z770 12),Z5057,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1712,(R (R Z5465 u91 91) u109 109),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6210,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3719,Z7232,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,Z7834,(R u65 Z65 65)⟩,⟨Z997,Z5203,Z997,Z997⟩,⟨(R u7 Z1986 7),(R Z5630 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2843,Z6726,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z327 71),(R Z4522 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5317 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2224,Z5782,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z6856,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R u28 Z1409 28),Z5398,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2411,Z5964,Z2411,Z2411⟩,⟨Z3498,(R Z7070 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z811,Z5083,Z811,Z811⟩,⟨(R Z1760 u100 100),(R (R Z5481 u91 91) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u52 52),Z6292,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,Z7291,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4240,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R Z5221 u91 91),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,Z6749,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z343 7),Z4603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1219,Z5336,Z1219,Z1219⟩,⟨Z2248,Z5811,Z2248,Z2248⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6877,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4971 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u95 Z1581 95),Z5414,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2449 u109 109),(R Z6030 u74 74),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3548,(R Z7147 u74 74),Z3548,Z3548⟩⟩,⟨⟨Z877,(R Z5100 u91 91),Z877,Z877⟩,⟨(R u36 Z1822 36),(R Z5497 u91 91),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 Z2697 116),Z6408,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3825,Z7438,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z262,(R Z4318 u91 91),Z262,Z262⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨Z2076,Z5736,Z2076,Z2076⟩,⟨Z2914,Z6785,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5833 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3258 u128 128),(R Z6900 u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5029 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),(R Z5437 u91 91),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2509 57),(R Z6112 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7185,Z3644,Z3644⟩⟩,⟨⟨Z907,Z5144,Z907,Z907⟩,⟨Z1893,Z5544,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6504,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3862,Z7567,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29697 ok29697)
