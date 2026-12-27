import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 954855485617012776) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200121538) (lf 1026937269984690260) (lf 126458200121538) (lf 126458200121538)) (node (lf 107598678076773038304280612) (lf 7453340383171314171946) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260748) (lf 7453151213295266594824) (lf 114362968260748) (lf 114362968260748)) (node (lf 15638233256) (lf 8781695128555888640080) (lf 15638233256) (lf 15638233256))) (node (node (lf 14362787986) (lf 102261024309272) (lf 14362787986) (lf 14362787986)) (node (lf 12550856883) (lf 981883682867068980) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 8191020978444014092300) (lf 119311307530389) (lf 119311307530389)) (lf 7986798647)) (node (node (lf 1826975) (lf 6862999529118679597084) (lf 1826975) (lf 1826975)) (node (lf 34638576148511) (lf 954875276826345544) (lf 34638576148511) (lf 34638576148511)) (node (lf 122060489244874) (lf 7453367395972985421850) (lf 122060489244874) (lf 122060489244874)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 14362083414) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616103) (lf 8560181059691454447664) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288604689) (lf 85766739034136) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470564) (lf 1053936877919010860) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966989007) (lf 7305658325498614562824) (lf 14966989007) (lf 14966989007)) (lf 1071985919098699946)) (node (node (lf 32437673615379) (lf 112158239719448) (lf 32437673615379) (lf 32437673615379)) (node (lf 99517749035156) (lf 100062001168438) (lf 99517749035156) (lf 99517749035156)) (node (lf 14967054551) (lf 7453340366678639755276) (lf 14967054551) (lf 14967054551)) (lf 210014640521278)) (node (node (lf 2885984291) (lf 7822338307344378200092) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 125351037239368) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7453367399271520305184) (lf 53332690034775) (lf 53332690034775)) (lf 3309873))) (node (node (node (lf 11275468937) (lf 3162479) (lf 11275468937) (lf 11275468937)) (node (lf 97318121808009) (lf 7822230229749414133804) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288199) (lf 7674737351848366751806) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5570256915) (lf 92367030124568) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 8560145008904202862600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 131407344877742)) (node (node (lf 981886983818403986) (lf 1053962166686400536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120623129) (lf 8412679167994082541622) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348809) (lf 7969714097152671875092) (lf 53332287348809) (lf 53332287348809)) (lf 3326217)) (node (node (lf 88253503491431971867082756) (lf 981870488727535644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412128323) (lf 8634031101774372962380) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 7453277329477995986980) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309887))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 837764095133827116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1053967665184194660) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8560226106682844512324) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 963869282075574296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 112162266251316) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 8191327221019652587528) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 87971467526284) (lf 7527028272577902870556) (lf 87971467526284) (lf 87971467526284)) (node (lf 11584834534455803985946) (lf 7896125300132025040954) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564376788) (lf 7674755343157132083220) (lf 14564376788) (lf 14564376788)) (lf 3195163)) (node (node (lf 1026919682631049378) (lf 6862999535715749363752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 8634112166567665778764) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 7674728331454972461094) (lf 7181459491) (lf 7181459491)) (lf 3375437)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 1035927981531660455) (lf 1026913080728682536) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964805) (lf 8634103163766457532500) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425541) (lf 8560181056392919564330) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433759) (lf 92363808899083) (lf 1433759) (lf 1433759)) (node (lf 33538124898317) (lf 963864884700430380) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465227) (lf 7453178234893030866952) (lf 5436465227) (lf 5436465227)) (lf 61030076604459)) (node (node (lf 2214797333) (lf 116553870278680) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 8634103146174271488052) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 7453178237092054122508) (lf 118761551708308) (lf 118761551708308)) (lf 16577650871)) (node (node (lf 53328528777241) (lf 810733701276532764) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325111) (lf 112158239719496) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 8191264180520473935898) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 119858042454056) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 1026938370838528086) (lf 48933703852041) (lf 48933703852041)) (node (lf 56631493189671) (lf 8560199074089963962416) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715085) (lf 1026906483658555416) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8560036922513145774088) (lf 16040714443) (lf 16040714443)) (lf 7315693645)) (node (node (lf 85232590957989897477251082) (lf 1035944469373550616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 7674755338759085572108) (lf 122609976631495) (lf 122609976631495)) (lf 3195139)) (node (node (lf 11208532131) (lf 8633995046589074866204) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 1035953265466703944) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690001951) (lf 7969903254934091546656) (lf 53332690001951) (lf 53332690001951)) (lf 3424565))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 8633886968994110799916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410282221763) (lf 128657491050586) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 8191264200311683235902) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 94562832187416) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 7822257255745224917044) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 8560172030501967134728) (lf 114912791199888) (lf 114912791199888)) (lf 1076488969238724782)) (node (node (lf 18143888236557) (lf 126450683084824) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120508441) (lf 119858981978166) (lf 8120508441) (lf 8120508441)) (node (lf 48934106505241) (lf 7969741118750436147220) (lf 48934106505241) (lf 48934106505241)) (lf 3293453)) (node (node (lf 99517145063587) (lf 125354795368476) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 981896875395989580) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 7453376408669798318116) (lf 53332287299617) (lf 53332287299617)) (lf 3227973))) (node (node (node (lf 112161729937549) (lf 3219847) (lf 112161729937549) (lf 112161729937549)) (node (lf 129204227498147) (lf 1026915279751938092) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132458688581) (lf 15704457322) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500754985) (lf 7969930297422576746566) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 1053941275965161496) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 8412670159695316156468) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569923) (lf 5682263784414951669772) (lf 14698569923) (lf 14698569923)) (lf 958565)) (node (node (lf 6375612447) (lf 8412471988117571960860) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 116560715481146) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 7969930269934786052116) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 88859811084653856798556166) (lf 810740298346299432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151012419) (lf 1053954471044661324) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789603) (lf 8560181054193896308774) (lf 15369789603) (lf 15369789603)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 7822338313941447966760) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 1035944470581657684) (lf 57729796874311) (lf 57729796874311)) (node (lf 127558718603460) (lf 8560199070791429079082) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1187857) (lf 837768490630152203) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 981879283209945132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 7305631303900850290696) (lf 5302214727) (lf 5302214727)) (lf 131407411962059)) (node (node (lf 2214797321) (lf 125351037042712) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 1035926878395613236) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 7453223273088327909388) (lf 1761367) (lf 1761367)) (lf 13872496543863466164312)) (node (node (lf 10625756950164884652048) (lf 7527091322972686172188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819292319) (lf 116556286296136) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 8560262112390119358490) (lf 6241869853) (lf 6241869853)) (lf 3244331))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 125355600674856) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 1053959968602800214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798886) (lf 8191327243009885143088) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456905) (lf 810740295393411096) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 128654404042796) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 8560054936911655288840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449960551)) (node (node (lf 102814874558611) (lf 981902372551442456) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 918834387595395126) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038151) (lf 7969930265536739541004) (lf 14967038151) (lf 14967038151)) (lf 3318163)) (node (node (lf 11476983971) (lf 954848889352650780) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 15435874376) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 8560226086891635212320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277113))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 1044931881915941000) (lf 7822239236948668891180) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206509461699) (lf 125352379449440) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407143297191) (lf 8560226103384309628990) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 94564442800152) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 954862082686779444) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (lf 811091)) (node (node (lf 88521223397525) (lf 1053967664244621336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8634103147273783115830) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 7969786154746709934100) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 125906229436579) (lf 10469965852) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 981896877006602316) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738332016672) (lf 7453250308979743342630) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260743))) (node (node (node (lf 253969) (lf 3441021) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 7822338316140471222316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 100344827939109294114947140) (lf 909831586185822270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 8781623065464292442182) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116560313360530) (lf 918834384642424856) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466419) (lf 963869282746941492) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 6272559594774731063308) (lf 46734814781461) (lf 46734814781461)) (lf 991351)) (node (node (lf 10805829787) (lf 6641602571436743295004) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 981886979791339578) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765570287955625001034) (lf 8781623037976501747732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244321)) (node (node (lf 96218610196643) (lf 7822239234749645635624) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768226848774) (lf 8412679184486756958292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 8560199068592405823526) (lf 15772442819) (lf 15772442819)) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 112161460944936) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 8412697199984778100822) (lf 57729259986953) (lf 57729259986953)) (node (lf 127558718357668) (lf 8781695107665167712298) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 5435957261) (lf 8053850123) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (lf 130857656139978)) (node (node (lf 10330573015638421438472) (lf 954875276826345496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 93091568025196665124454420) (lf 8633913996089433210934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 7969759128750899150860) (lf 119311441748167) (lf 119311441748167)) (lf 1711431637323710524)) (node (node (lf 10805813393) (lf 837755300651417628) (lf 10805813393) (lf 10805813393)) (node (lf 1564833) (lf 117655797940296) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 7453232291282698944544) (lf 6241820749) (lf 6241820749)) (lf 3522861))) (node (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 6715425585324827770924) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979639883) (lf 14630518874) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608643239) (lf 7305793463174249873470) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027202705) (lf 963862685005709336) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 819754093060210740) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 7231979435594699227144) (lf 53331750412361) (lf 53331750412361)) (lf 13503516619794991923246)) (node (node (lf 120409073868947) (lf 117655797940248) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421721) (lf 8634031089679745056822) (lf 3691421721) (lf 3691421721)) (node (lf 1777753) (lf 8781695091172493295628) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 15235113123) (lf 963856090218020892) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 983112) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 7453232293481722200100) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162431))) (node (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 8633895976193365557292) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576194228418) (lf 128650914381920) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8781695141208057757862) (lf 7969885260326791331908) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 29139004497941) (lf 94566053412888) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 7822338320538517733428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 8560199052099731406856) (lf 6107586627) (lf 6107586627)) (lf 2023651)) (node (node (lf 720662262378037388) (lf 15704342552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 1053942376416755766) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 7453367392674450538516) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 125906229502117) (lf 774711501327269928) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358017388738) (lf 13690994764) (lf 125358017388738) (lf 125358017388738)) (node (lf 7181475939) (lf 8560081975002093977638) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 385031) (lf 3359103) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 918828890037256236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713566560397) (lf 7453115184498247565320) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638249700) (lf 8560226109981379395658) (lf 15638249700) (lf 15638249700))) (node (node (lf 14429905043) (lf 1053942375476805656) (lf 14429905043) (lf 14429905043)) (node (lf 12282405043) (lf 981883681256456244) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 7305577262904345001996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974951)) (node (node (lf 1302683) (lf 774704904257503260) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 125356808634426) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 7453232287984164061210) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 127005338443943) (lf 8412553059507934543912) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044291) (lf 8486484175180238897236) (lf 127008023044291) (lf 127008023044291)) (node (lf 55531981545509) (lf 8560262118987189125158) (lf 55531981545509) (lf 55531981545509)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 819750800968704162) (lf 963862685005971496) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 126458200178887) (lf 1053958868151566420) (lf 126458200178887) (lf 126458200178887)) (node (lf 107598678058756990325784612) (lf 7453367404769078444074) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1302673) (lf 6442647559) (lf 1302673) (lf 1302673)) (node (lf 59926672416811) (lf 116559775957036) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713499443340) (lf 7969660047360073564168) (lf 112713499443340) (lf 112713499443340)) (node (lf 1925227) (lf 8560289168072744091736) (lf 1925227) (lf 1925227))) (node (node (lf 14362787998) (lf 12482723864) (lf 14362787998) (lf 14362787998)) (node (lf 12282388643) (lf 12080382004) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 8559955859918876213260) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 14966841503) (lf 7527082315773431414812) (lf 14966841503) (lf 14966841503)) (node (lf 4228341815) (lf 112156629106760) (lf 4228341815) (lf 4228341815)) (node (lf 122060489244826) (lf 7453376403172240179226) (lf 122060489244826) (lf 122060489244826)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 963862685677174824) (lf 3288670245) (lf 3288670245)) (node (lf 48933166948361) (lf 117655798022230) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427989127239) (lf 7674755358550294872112) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5436088337) (lf 954848888546885656) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470540) (lf 11543511084) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040730831) (lf 7453232278088559411208) (lf 16040730831) (lf 16040730831)) (lf 7315742821)) (node (node (lf 50031738740763) (lf 981901273039798296) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148048020) (lf 1053942375476953142) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415303) (lf 7453367388276404027404) (lf 135804250415303) (lf 135804250415303)) (lf 210014103650366)) (node (node (lf 2886000675) (lf 8043699236229295472668) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 128649974775880) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 7453376406470775062560) (lf 53332690034767) (lf 53332690034767)) (lf 3326257))) (node (node (node (lf 1179785) (lf 3244399) (lf 1179785) (lf 1179785)) (node (lf 128104984289445) (lf 8043591158634331406380) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455107) (lf 8634112174264247173210) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805324288167) (lf 8560181067388035842110) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1220755) (lf 810742494416699416) (lf 1220755) (lf 1220755)) (node (lf 12819243183) (lf 819754096281436212) (lf 12819243183) (lf 12819243183)) (node (lf 14027440332) (lf 7305793433487435923464) (lf 14027440332) (lf 14027440332)) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 14630469656) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3557105689) (lf 963870383869182006) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769431) (lf 7969732111551181389844) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 1026906483659112476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 7969786163542802956324) (lf 53332690018385) (lf 53332690018385)) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 102266124582956) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921925) (lf 15301804132) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 8560262135479863541828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980732527781374738436) (lf 981883680853491736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 918833288083767348) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 8560262102494514708488) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 1302559) (lf 7822176177757792567324) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8043699252721969889338) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564376788) (lf 7969903248337021779988) (lf 14564376788) (lf 14564376788)) (lf 3244315)) (node (node (lf 1026919682631073957) (lf 810740296735686696) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56629748359235) (lf 126457528238156) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 8560172046994641551398) (lf 15504023779) (lf 15504023779)) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 1035927981531652258) (lf 1053934678895558696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 125358553464916) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425509) (lf 7674755355251759988778) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (node (lf 59926403964941) (lf 8412679162496524402732) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465223) (lf 7674539163777948139528) (lf 5436465223) (lf 5436465223)) (lf 13355938164705535475786)) (node (node (lf 1677893641) (lf 117653516124184) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 972894631594852500) (lf 7969687071156861091852) (lf 972894631594852500) (lf 972894631594852500)) (lf 135805122822326)) (node (node (lf 53328528744465) (lf 8412526031313100505116) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819325103) (lf 116554675683400) (lf 12819325103) (lf 12819325103)) (node (lf 6510321755) (lf 8560199061995336056858) (lf 6510321755) (lf 6510321755)) (lf 3326247))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 1053934678895755304) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 8634112172065223917654) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 8781560002974881234992) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 10469212184) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1026915281094344748) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8781397851398063046664) (lf 14966972615) (lf 14966972615)) (lf 7315693613)) (node (node (lf 85232590957989897410068490) (lf 1053958868151468056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292339) (lf 918834385984782390) (lf 12819292339) (lf 12819292339)) (node (lf 14967038163) (lf 7969903243938975268876) (lf 14967038163) (lf 14967038163)) (lf 3227907)) (node (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 15301640264) (lf 13356277955) (lf 13356277955)) (node (lf 6510338127) (lf 8191264183819008819232) (lf 6510338127) (lf 6510338127)) (lf 3473717))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 1044931881915957412) (lf 98967589650476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129206375243971) (lf 1053962167626055770) (lf 129206375243971) (lf 129206375243971)) (node (lf 127008828350631) (lf 8560199081786545356862) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269907) (lf 918828887084204056) (lf 1269907) (lf 1269907)) (node (lf 16040452267) (lf 8043618184630142189620) (lf 16040452267) (lf 16040452267)) (node (lf 14027440272) (lf 7453376393276635529224) (lf 14027440272) (lf 14027440272)) (lf 974947)) (node (node (lf 15944730714125) (lf 128649974775832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405152774043533336) (lf 981884782378696758) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 66526426882073) (lf 7453250299084138692628) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 125905424130211) (lf 1026906485001322524) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042021381) (lf 8486484170782192386124) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600517712) (lf 7969930278730879074340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162439))) (node (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167038635) (lf 1053936877918814252) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 909801899371872264) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 8560226107782356140102) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136348821) (lf 12080021528) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 116560312827956) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 5903624713299868942348) (lf 14698569875) (lf 14698569875)) (lf 958549)) (node (node (lf 4228112411) (lf 8633832917002489233436) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454618) (lf 954865383637680186) (lf 104466155454618) (lf 104466155454618)) (node (lf 51133398212635) (lf 8560226080294565445652) (lf 51133398212635) (lf 51133398212635)) (lf 3391773)) (node (node (lf 88859811120682653817520134) (lf 98967321215016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 13691191372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 7674755353052736733222) (lf 15772475619) (lf 15772475619)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 918826689403387944) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 128657088397396) (lf 44535120453641) (lf 44535120453641)) (node (lf 127558718603428) (lf 8781559999676346351658) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1140957193) (lf 6443040779) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238057828838834188) (lf 8412697176895033917484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989323) (lf 7453205256490795139080) (lf 6375989323) (lf 6375989323)) (lf 131407411962027)) (node (node (lf 48930482233353) (lf 128649974579224) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074901) (lf 128654940913716) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470535) (lf 7969732107153134878732) (lf 52232641470535) (lf 52232641470535)) (lf 893021)) (node (node (lf 10625756950164884619280) (lf 819740900531290140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 860289795624386718) (lf 981902372551442504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 8560289133987883630618) (lf 6510321749) (lf 6510321749)) (lf 3260715))) (node (node (node (lf 22541666230281) (lf 3228009) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766601) (lf 126455112319016) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 14362280022) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 8560262124484747264048) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940553) (lf 819747494782369816) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1053936878858616876) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7453277314084833198088) (lf 1712209) (lf 1712209)) (lf 7449960527)) (node (node (lf 120407060603027) (lf 117654187327512) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454263) (lf 8043735279319965663286) (lf 16577454263) (lf 16577454263)) (node (lf 16577716439) (lf 8560226075896518934540) (lf 16577716439) (lf 16577716439)) (lf 3350935)) (node (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 126451891093576) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 8191327234213792120864) (lf 122610245099727) (lf 122610245099727)) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 15435874400) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805189808295) (lf 8191327250706466537534) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 1026915279751708696) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 98962489540660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 7674755336560062316552) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 88521223397517) (lf 15301640216) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638710399003) (lf 125356540198966) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 8781442893991406600212) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 99517413531813) (lf 6641602578033813061672) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182403) (lf 1026932871938179148) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944727638820388896) (lf 8560054953404329705510) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293511))) (node (node (node (lf 385041) (lf 3473789) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 8043699245025388494892) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 100344827939107644646129676) (lf 5460866824533992112136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282128667113555558440) (lf 8560289158177139441734) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 954862087519248530) (lf 954863182198259736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 8412679166894570913844) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 1319071) (lf 6862963500321660567580) (lf 1319071) (lf 1319071)) (node (lf 4094124085) (lf 981886981401952314) (lf 4094124085) (lf 4094124085)) (node (lf 12765570287955625000986) (lf 7453205266386399789082) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277089)) (node (node (lf 100616656707747) (lf 8633895973994342301736) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 117661971955796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 8781559997477323096102) (lf 15772442787) (lf 15772442787)) (lf 3375445)))) (node (node (node (node (lf 13020446866) (lf 3440993) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128487) (lf 8043735271623384268840) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852101) (lf 119861129461846) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7453340386469849055280) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 15435874315) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 981879284820557868) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 6272640657369000624136) (lf 7449862223) (lf 7449862223)) (lf 130857656139946)) (node (node (lf 1269787) (lf 981896874993221656) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 918834384642572342) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384979) (lf 7453277316283856453644) (lf 14564384979) (lf 14564384979)) (lf 7449862207)) (node (node (lf 88521290514576) (lf 85768350007324) (lf 88521290514576) (lf 88521290514576)) (node (lf 1450145) (lf 119853210615880) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 7453250305681208459296) (lf 6241820701) (lf 6241820701)) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 6862999537914772619308) (lf 97318121824393) (lf 97318121824393)) (node (lf 99739700883462732043010058) (lf 119854821277786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 7453367415764194721854) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7674638256168252833928) (lf 981877083783626776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 7305766411889671651336) (lf 53331750395977) (lf 53331750395977)) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 119853210615832) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120623157) (lf 116560447045686) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 7453178241490100633620) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 8338730055520019054755) (lf 981870487116922908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 8043735291414593568844) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982622) (lf 7969741127546529169444) (lf 122610177982622) (lf 122610177982622)) (lf 3211583))) (node (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 100067101294636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398221003) (lf 983136) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076843046387410583718) (lf 8560181070686570725444) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190542357) (lf 837768490630152216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 8043699249423435006004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 8781559980984648679432) (lf 14430150867) (lf 14430150867)) (lf 2023635)) (node (node (lf 87971467575444) (lf 128650914381848) (lf 87971467575444) (lf 87971467575444)) (node (lf 32439015923739) (lf 12214796342) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287234073) (lf 7453376399873705295892) (lf 53332287234073) (lf 53332287234073)) (lf 3227925)) (node (node (lf 810742502202319010) (lf 8633850937998068514856) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125358554259650) (lf 112158239883340) (lf 125358554259650) (lf 125358554259650)) (node (lf 7181492323) (lf 7453340380972290916390) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8559919828922833928200) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542568) (lf 8191327260602071187536) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14429905055) (lf 12214255640) (lf 14429905055) (lf 14429905055)) (node (lf 12550840499) (lf 8412697181293080428596) (lf 12550840499) (lf 12550840499)) (node (lf 102762974708232082422267924) (lf 7453151215494289850380) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 974935)) (node (node (lf 12819095707) (lf 8412490002516081475612) (lf 12819095707) (lf 12819095707)) (node (lf 4094074909) (lf 126456320278586) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 7453250302382673575962) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 127005875314855) (lf 8633913988392851816488) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 8634058127770183745620) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 8781695105466144456742) (lf 57731139018789) (lf 57731139018789)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 1035923583082487970) (lf 981877083783888936) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1035945575865442498) (lf 14227865684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 107598678076771388835266596) (lf 8560172049193664806954) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433745) (lf 6442647563) (lf 1433745) (lf 1433745)) (node (lf 33538124898341) (lf 954857687056285740) (lf 33538124898341) (lf 33538124898341)) (node (lf 114362968211596) (lf 8781316786604770230280) (lf 114362968211596) (lf 114362968211596)) (node (lf 59930564976683) (lf 8781695132953935151192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117659959279762) (lf 102262634922008) (lf 117659959279762) (lf 117659959279762)) (node (lf 12282388627) (lf 98964100350004) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8781316788803793485836) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975)) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 1053954470104891464) (lf 4228341791) (lf 4228341791)) (node (lf 122060489179290) (lf 7674755346455666966554) (lf 122060489179290) (lf 122060489179290)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 963862687287787560) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 8634103164865969160278) (lf 57729259970569) (lf 57729259970569)) (node (lf 65427989127207) (lf 7969903263730184568880) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5436219409) (lf 981870486713761816) (lf 5436219409) (lf 5436219409)) (node (lf 95119165653132) (lf 94566053838892) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 7674593206973476683784) (lf 13893198023) (lf 13893198023)) (lf 7315742797)) (node (node (lf 85231410240267290920763402) (lf 116554675683352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 12214403126) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 7453376395475658784780) (lf 14564384967) (lf 14564384967)) (lf 3162371)) (node (node (lf 3422871587) (lf 918820092333621276) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 786504) (lf 5033746499) (lf 5033746499)) (node (lf 6510338139) (lf 8560181050895361425440) (lf 6510338139) (lf 6510338139)) (lf 3375413))) (node (node (node (lf 11275468937) (lf 3285391) (lf 11275468937) (lf 11275468937)) (node (lf 128104447385737) (lf 810742497369554988) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 126458467762266) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608413863) (lf 7674755366246876266558) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 819749693805658136) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 837768491569725492) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199888) (lf 7674728314962298044424) (lf 114912791199888) (lf 114912791199888)) (lf 131407344681134)) (node (node (lf 1286173) (lf 119854821228568) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 981884780768084022) (lf 8120606761) (lf 8120606761)) (node (lf 53332287348761) (lf 8781388850795878055956) (lf 53332287348761) (lf 53332287348761)) (lf 3195149)) (node (node (lf 88255274414891845003001860) (lf 10469769244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 954875279242330188) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 7453340379872779288612) (lf 53332690018337) (lf 53332690018337)) (lf 3547567))) (node (node (node (lf 94568470151309) (lf 3506553) (lf 94568470151309) (lf 94568470151309)) (node (lf 129204361732267) (lf 954857684640268332) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162635) (lf 128658296356966) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731273498697) (lf 8781695121958818873412) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 98962489376792) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702697) (lf 8043735278220454035508) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 8560289124092278980616) (lf 14430134467) (lf 14430134467)) (lf 135255098540210)) (node (node (lf 2214846491) (lf 8043537106642709839900) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 918836585008037946) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777878) (lf 8191264177221939052564) (lf 1777878) (lf 1777878)) (lf 3277083)) (node (node (lf 1368103) (lf 7822230227550390878248) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1035940072535146572) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 7453376409769309945894) (lf 15772459235) (lf 15772459235)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 11274879016) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1026937271326900308) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 7969903260431649685546) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 11274616843) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8559982879317617229832) (lf 6376005711) (lf 6376005711)) (lf 13355938164705535475754)) (node (node (lf 48929945329673) (lf 119852807815192) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074931) (lf 1026919679140855860) (lf 4094074931) (lf 4094074931)) (node (lf 117112082825364) (lf 7453205258689818394636) (lf 117112082825364) (lf 117112082825364)) (lf 8121147497)) (node (node (lf 10625473221738958618640) (lf 98966515908636) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819325087) (lf 1026937269984591944) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 8781559990880253329434) (lf 6241869909) (lf 6241869909)) (lf 3162411))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 11275075624) (lf 3288670217) (lf 3288670217)) (node (lf 57730333745161) (lf 126458199326806) (lf 57730333745161) (lf 57730333745161)) (node (lf 65427854647335) (lf 7969930285327948841008) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940557) (lf 85769960259608) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7453250292487068925960) (lf 16040714439) (lf 16040714439)) (lf 7315497005)) (node (node (lf 102815008792731) (lf 14227767320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388647) (lf 8633995060882726027318) (lf 12282388647) (lf 12282388647)) (node (lf 14430134471) (lf 8191264172823892541452) (lf 14430134471) (lf 14430134471)) (lf 3252619)) (node (node (lf 12013838499) (lf 918820093944234012) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 125352379449416) (lf 13624713411) (lf 13624713411)) (node (lf 6510338079) (lf 8560199065293870940192) (lf 6510338079) (lf 6510338079)) (lf 3522869))) (node (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 1044928033423917192) (lf 6863008545114027376684) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129207314784459) (lf 14630715482) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941383) (lf 8781560010671462629438) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1466515) (lf 954857684640038936) (lf 1466515) (lf 1466515)) (node (lf 12819226791) (lf 837768493180338228) (lf 12819226791) (lf 12819226791)) (node (lf 14027423888) (lf 7674737322161552801800) (lf 14027423888) (lf 14027423888)) (lf 974931)) (node (node (lf 18143888187405) (lf 786456) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058061565992) (lf 12214599734) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332287332425) (lf 7969759133148945661972) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 99517413499043) (lf 128653330300956) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 8634058123372137234508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 8191327236412815376420) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 112161730035853) (lf 112161730035853)) (node (lf 102816082649251) (lf 11543314476) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162629) (lf 666609718516678668) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738601) (lf 8191327255104513048646) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 98966516703378) (lf 98964099989528) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879653521) (lf 954862085102796852) (lf 11879653521) (lf 11879653521)) (node (lf 8043744303020015894674) (lf 6051198665889813790732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958517)) (node (node (lf 6375596059) (lf 92369446043676) (lf 6375596059) (lf 6375596059)) (node (lf 104466155389082) (lf 963872581281824826) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 8191327227616722354196) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 88859811120685952419553286) (lf 810740299956912168) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 8043744303011894837332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 7969903258232626429990) (lf 15504007363) (lf 15504007363)) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 8412634124301227360296) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 1053958869091172436) (lf 57730333745223) (lf 57730333745223)) (node (lf 1044961022799544484) (lf 8560226092389193351210) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731789) (lf 13690830855) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307602444) (lf 8486484153190006341676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731147) (lf 7674566185375712411656) (lf 7449731147) (lf 7449731147)) (lf 131407411765419)) (node (node (lf 5972959257) (lf 589848) (lf 5972959257) (lf 5972959257)) (node (lf 3557072917) (lf 1053941276905127988) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 7453232280287582666764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 892989)) (node (node (lf 10625756950164750401552) (lf 100066027552796) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819243169) (lf 117654187327560) (lf 12819243169) (lf 12819243169)) (node (lf 6510321741) (lf 8781695098869074690074) (lf 6510321741) (lf 6510321741)) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 1035947767908532314) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 8560289146082511536176) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879587985) (lf 92363808899096) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 11543707692) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 7969786148149640167432) (lf 44535523156041) (lf 44535523156041)) (lf 7449960495)) (node (node (lf 120409073885339) (lf 1035945568885194776) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577388711) (lf 954863183003811894) (lf 16577388711) (lf 16577388711)) (node (lf 16577650887) (lf 8191327223218675843084) (lf 16577650887) (lf 16577650887)) (lf 3514795)) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 15704342600) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 8560262115688654241824) (lf 122610245099679) (lf 122610245099679)) (lf 3391803))) (node (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 819749696624312364) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 126451891093600) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266394310) (lf 8560262132181328658494) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 1053936877918584856) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 12080185396) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 7969903241739952013320) (lf 5704933443) (lf 5704933443)) (lf 679987)) (node (node (lf 86322065875085) (lf 125352379449368) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 126456051843126) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972287513) (lf 7453340371076686266388) (lf 48933972287513) (lf 48933972287513)) (lf 3326223)) (node (node (lf 125905692598437) (lf 6862963506918730334248) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 1035940071327137868) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7453277330577507614758) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 918828888426643500) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939109294114897932) (lf 5682227753418909384712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757367775272) (lf 8781695123058330501190) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 116560313417877) (lf 100062001020952) (lf 116560313417877) (lf 116560313417877)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 7010429357724455305228) (lf 51132995510293) (lf 51132995510293)) (lf 8121147479)) (node (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 4094124077) (lf 12483035194) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 7969714100451206758426) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293473)) (node (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 963886876543598676) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 8560226090190170095654) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 954855486422417448) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 981902374564741206) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273482311) (lf 7453367408067613327408) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 3288473609) (lf 774704900767711256) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1026915279752134700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 6494001586253917896712) (lf 14027448523) (lf 14027448523)) (lf 130857655943338)) (node (node (lf 32437673631771) (lf 112156629106712) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148162724) (lf 954863182198407222) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 7674638245168773726220) (lf 122610110881991) (lf 122610110881991)) (lf 210014640652382)) (node (node (lf 1335331) (lf 10469572636) (lf 1335331) (lf 1335331)) (node (lf 12752126112) (lf 14630469704) (lf 12752126112) (lf 12752126112)) (node (lf 6241755165) (lf 7453277327278972731424) (lf 6241755165) (lf 6241755165)) (lf 3211569))) (node (node (node (lf 79791760605869319544422404) (lf 3441003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 810742495758942252) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 8486529214475047567450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777095) (lf 7674728344649111994430) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 92365419511832) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 819754094670823476) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 7453340364479616499720) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 1026940568519524376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691323417) (lf 954863184614424630) (lf 3691323417) (lf 3691323417)) (node (lf 48934106603593) (lf 7969687075554907602964) (lf 48934106603593) (lf 48934106603593)) (lf 3260681)) (node (node (lf 1351717) (lf 8486484144393913319452) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 954875277631717452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610177917086) (lf 7453250307880231714852) (lf 122610177917086) (lf 122610177917086)) (lf 3244351))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 819749698234925100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995074) (lf 126459138850916) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076870068535266164902) (lf 8560199085085080240196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 98960878764056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842846736) (lf 918833286473154612) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698586323) (lf 7969930263337716285448) (lf 14698586323) (lf 14698586323)) (lf 2023603)) (node (node (lf 87971467575436) (lf 983064) (lf 87971467575436) (lf 87971467575436)) (node (lf 11584834534455804051498) (lf 12482838586) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769369) (lf 7969885233938512265236) (lf 66526963769369) (lf 66526963769369)) (lf 3490073)) (node (node (lf 1026915284316102818) (lf 94569274638376) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026937276964839618) (lf 125358016593996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913024067) (lf 7305793449980110340134) (lf 6913024067) (lf 6913024067)) (lf 3244363))) (node (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 954857685445673004) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260804) (lf 5682263782215928414216) (lf 114362968260804) (lf 114362968260804)) (node (lf 128108541542568) (lf 8560262142076933308496) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12215107730) (lf 100063611633688) (lf 12215107730) (lf 12215107730)) (node (lf 12148170915) (lf 8634058110177997701172) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 7674512144379207122956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 974903)) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 4094009373) (lf 1053944575440011322) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7453277323980437848090) (lf 122610245001371) (lf 122610245001371)) (lf 3260709)) (node (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (node (lf 117661570228418) (lf 119860995244116) (lf 117661570228418) (lf 117661570228418)) (node (lf 59930162274341) (lf 7453277332776530870314) (lf 59930162274341) (lf 59930162274341)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 1035927981128999074) (lf 92365419773992) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120453701) (lf 116556286394452) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 7453376411968333201450) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1695889) (lf 128649974185991) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8043744281021662281772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 5903651732698609958920) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 8781695136252470034526) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 18143619751945) (lf 112155286896664) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 8486529193584326639668) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 6272586616372495335436) (lf 118761551708356) (lf 118761551708356)) (lf 16577781943)) (node (node (lf 18143888220177) (lf 8043591149838238384156) (lf 18143888220177) (lf 18143888220177)) (node (lf 11732412989545260630046) (lf 13690830920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 7969903251635556663322) (lf 120410617757850) (lf 120410617757850)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 8634058103580927934504) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333810761) (lf 125358687682646) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 8191264192615101841456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 85768349646872) (lf 9731940489) (lf 9731940489)) (node (lf 96768634421388) (lf 8634103141776224976940) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972619) (lf 7969741112153366380552) (lf 14966972619) (lf 14966972619)) (lf 7315742765)) (node (node (lf 85232590831888008332066826) (lf 1026937269984591896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309031) (lf 100063611781174) (lf 4228309031) (lf 4228309031)) (node (lf 16577667287) (lf 8560181039900245147660) (lf 16577667287) (lf 16577667287)) (lf 3187075)) (node (node (lf 6644097059) (lf 8412634117704157593628) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 8053850184) (lf 6644359235) (lf 6644359235)) (node (lf 6510338135) (lf 7674755349754201849888) (lf 6510338135) (lf 6510338135)) (lf 3391797))) (node (node (node (lf 1376393) (lf 3309935) (lf 1376393) (lf 1376393)) (node (lf 128104984289417) (lf 8412526040109193527340) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 1035947769116541018) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526599) (lf 7969903271426765963326) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 837764092583575576) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 7527109350565335220276) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 7969876220142187741192) (lf 114912791199888) (lf 114912791199888)) (lf 131407076245678)) (node (node (lf 18143888236565) (lf 125351037239320) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606745) (lf 8412697182392592056374) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882121) (lf 7453232284685629177876) (lf 66526426882121) (lf 66526426882121)) (lf 3244301)) (node (node (lf 95119098552483) (lf 85769960816668) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 117661435084876) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 7453367401470543560740) (lf 53332689952801) (lf 53332689952801)) (lf 3457347))) (node (node (node (lf 112160656195725) (lf 3187075) (lf 112160656195725) (lf 112160656195725)) (node (lf 102815948431523) (lf 963864884029227052) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 15436021862) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755017) (lf 8560199086184591867974) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670547) (lf 1026919677798285336) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686313) (lf 954862083492184116) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 8781695088973470040072) (lf 14430134419) (lf 14430134419)) (lf 991349)) (node (node (lf 4228128799) (lf 756690505747988508) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777876) (lf 8781559987581718446100) (lf 1777876) (lf 1777876)) (lf 3293467)) (node (node (lf 88858040197222780681601030) (lf 8043591156435308150824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 128656551526476) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 7674737338654227218470) (lf 15369789635) (lf 15369789635)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3244383) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 92367030386728) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 126458065109076) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474179749) (lf 8191264189316566958122) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113261375897744) (lf 837768490630152199) (lf 113261375897744) (lf 113261375897744)) (node (lf 90673421238059478307651620) (lf 963864886311043116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 7231844327605877866504) (lf 7449747535) (lf 7449747535)) (lf 13355929156955920744490)) (node (node (lf 5972893717) (lf 6443040792) (lf 5972893717) (lf 5972893717)) (node (lf 3557187605) (lf 126455917625396) (lf 3557187605) (lf 3557187605)) (node (lf 118761551593620) (lf 7969714092754625363980) (lf 118761551593620) (lf 118761551593620)) (lf 8121032793)) (node (node (lf 87046200935750735069642768) (lf 810733702887145500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819292335) (lf 14227767368) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 8560226083593100328986) (lf 6241869901) (lf 6241869901)) (lf 3195179))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 92367030583336) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527527676485877828) (lf 1035945570093285462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798918) (lf 8560226095687728234544) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715081) (lf 774711497837576216) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1035922480349102124) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7674611221371986198536) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 120407194837147) (lf 116556286296088) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 112162400469046) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 8560199054298754662412) (lf 135804653068487) (lf 135804653068487)) (lf 3260675)) (node (node (lf 15235063971) (lf 8043735265026314502172) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1053968763756265544) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 8781559994178788212768) (lf 6376087639) (lf 6376087639)) (lf 3227961))) (node (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 7527091331768779194412) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 120410416439491) (lf 15301640288) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941351) (lf 7969930293024530235454) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1728659) (lf 981879282806915096) (lf 1728659) (lf 1728659)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 85837127663781805736230924) (lf 8053850136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1405189058061467672) (lf 100063611977782) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 66526963769429) (lf 7453277320681902964756) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 125905692565667) (lf 1053928082765594652) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 119860458373196) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600452128) (lf 8781695104366632828964) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227975))) (node (node (node (lf 139275) (lf 3416479) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 94566053642284) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 909820591069544490) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139051561) (lf 8560262136579375169606) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 116558702747794) (lf 100060390408216) (lf 116558702747794) (lf 116558702747794)) (node (lf 797232803100295312) (lf 8043744285419708792884) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 6124985642184786214924) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 6375858207) (lf 756690507358601244) (lf 6375858207) (lf 6375858207)) (node (lf 102816283967642) (lf 117660227125306) (lf 102816283967642) (lf 102816283967642)) (node (lf 50033349713947) (lf 8560262109091584475156) (lf 50033349713947) (lf 50033349713947)) (lf 3211553)) (node (node (lf 88859811120685952352403462) (lf 819747495990444072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963886874932985940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 8191264187117543702566) (lf 15504007331) (lf 15504007331)) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 8633995053186144632872) (lf 3288670247) (lf 3288670247)) (node (lf 48933166964745) (lf 14228062292) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 8560262121186212380714) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288473613) (lf 8053850119) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (lf 129207851638955)) (node (node (lf 5972893705) (lf 8053653528) (lf 5972893705) (lf 5972893705)) (node (lf 33538661720085) (lf 12080578612) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856315822162) (lf 7453250294686092181516) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 761917)) (node (node (lf 10805829789) (lf 102265050841116) (lf 10805829789) (lf 10805829789)) (node (lf 1564849) (lf 14362001480) (lf 1564849) (lf 1564849)) (node (lf 6510321693) (lf 7453223284083444187168) (lf 6510321693) (lf 6510321693)) (lf 3457325))) (node (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 11275272232) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 1053962166686449754) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643271) (lf 8781695110963702595632) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027071633) (lf 954855485616750616) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 6863008549512073887796) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 8560081958509419560968) (lf 53331750412365) (lf 53331750412365)) (lf 7449927759)) (node (node (lf 120409073901723) (lf 14362001432) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974220161190) (lf 8412670160794827784246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 8560262104693537964044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 12013887651) (lf 954848890963263516) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 128650914381896) (lf 15235342531) (lf 15235342531)) (node (lf 122610177982670) (lf 8560289137286418513952) (lf 122610177982670) (lf 122610177982670)) (lf 3506491))) (node (node (node (lf 81000833945388945089052676) (lf 3539315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8412535047308448284716) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 15704342624) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870068535266394278) (lf 7674737355146901635140) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801122323) (lf 11543085080) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 98964100153396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 8191264170624869285896) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842)) (node (node (lf 88521223348365) (lf 15435874328) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115739) (lf 128655075131446) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 8781505944386189901844) (lf 66526426865689) (lf 66526426865689)) (lf 3178773)) (node (node (lf 125906229469349) (lf 774711499716657192) (lf 125906229469349) (lf 125906229469349)) (node (lf 116561924366530) (lf 1053954470105055308) (lf 116561924366530) (lf 116561924366530)) (node (lf 6913040483) (lf 7969786164642314584102) (lf 6913040483) (lf 6913040483)) (lf 3457353))) (node (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 1053944578930204834) (lf 112161729380396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 5903588682303826657288) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659625) (lf 8191291228506517274698) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12282224787) (lf 1026920777309929496) (lf 12282224787) (lf 12282224787)) (node (lf 3959873587) (lf 963869284357554228) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 7231790286609372577804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147447)) (node (node (lf 14966595743) (lf 8043555121041219354652) (lf 14966595743) (lf 14966595743)) (node (lf 4094124061) (lf 102262635233338) (lf 4094124061) (lf 4094124061)) (node (lf 12765561280206010400794) (lf 7453223280784909303834) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326241)) (node (node (lf 100617059377319) (lf 837761894499958824) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173379) (lf 981901273442500692) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 8191327237512327004198) (lf 1876069) (lf 1876069)) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 8412670153098246389800) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 1026938369496318038) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616135) (lf 7453376415266868084784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5435957257) (lf 810733698323546136) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 1035922479141093420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 7231871349203642138632) (lf 14027448519) (lf 14027448519)) (lf 129207784521898)) (node (node (lf 50031738724379) (lf 13690830872) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148162708) (lf 981884780365283382) (lf 12148162708) (lf 12148162708)) (node (lf 135804653084887) (lf 7969786150348663422988) (lf 135804653084887) (lf 135804653084887)) (lf 210014640652350)) (node (node (lf 2617548835) (lf 85769960620060) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 119854821228616) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7453340377673756033056) (lf 1826911) (lf 1826911)) (lf 3244337))) (node (node (node (lf 79791760605869320014209030) (lf 3457387) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 7527082324569524437036) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385855918090) (lf 8634103167064992415834) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407277777063) (lf 7453376422963449479230) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 11274616856) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8412535051706494795828) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 7674701293364533772296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 131407344877774)) (node (node (lf 981886983952629915) (lf 1035947767908483096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120623145) (lf 8043744286519220420662) (lf 8120623145) (lf 8120623145)) (node (lf 66526426882133) (lf 7453205263087864905748) (lf 66526426882133) (lf 66526426882133)) (lf 3293449)) (node (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 122609909481630) (lf 7969759141945038684196) (lf 122609909481630) (lf 122609909481630)) (lf 3277119))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 837764093523214380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173398212802) (lf 128658162139236) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870067985174806694) (lf 7969930296323065118788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 954862082686615576) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227708629008) (lf 8633995059783214399540) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14295916739) (lf 8560226073697495678984) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 86321998758028) (lf 756690504137375772) (lf 86321998758028) (lf 86321998758028)) (node (lf 11584834534455804051482) (lf 102262635036730) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426767385) (lf 8560181044298291658772) (lf 66526426767385) (lf 66526426767385)) (lf 3162395)) (node (node (lf 1026919682362613922) (lf 6715425583125804515368) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125358554316997) (lf 1026932873280389196) (lf 125358554316997) (lf 125358554316997)) (node (lf 7181459523) (lf 7453367402570055188518) (lf 7181459523) (lf 7181459523)) (lf 3342667))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 33538393350187) (lf 8412670155297269645356) (lf 33538393350187) (lf 33538393350187)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15638249640) (lf 8560289163674697580624) (lf 15638249640) (lf 15638249640))) (node (node (lf 14362591378) (lf 918836583665713176) (lf 14362591378) (lf 14362591378)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 7969660049559096819724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798679)) (node (node (lf 1564831) (lf 774704905868115996) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 12483231802) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 7453340374375221149722) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 127005875298467) (lf 918826688061177896) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663250626) (lf 981901275053113428) (lf 126457663250626) (lf 126457663250626)) (node (lf 107598678076773038304280644) (lf 7969786166841337839658) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ae2b7856b1d5140660169018a06f029424680808ea31d440405035817240ce24f808ea06302e4817c4a1011d40b61238044a0571f2c39b47318056013c3989004a01300ac8045029816e023a813c27b05ad409628280ee9fff0e947ff4f819f020202811c2b31eb140862ce8ea8a03f02e480d501d8f9a1f6e43487daa0370afc0475019864e07ba80bc21d0f9f00ac040874b10ce1cdc01d80051eb51d3e040874b0e9e219c42c87370f9e00e400383eaa02b0cbc1c950138582023a808c03f1f56064a807c3271eb14036130800d0249016600e8058a0173ea43c8500984320b7477b8f58a00b122401583a52009401e015900588260fb27fec09d092e189c7fe5001a0020202801c7e9097d3d867b08080a0031d3c7d4803a8eab1d540404fff8d121102763c5c71d8d3ff611884190e5b00ac3964ffb84fa0b5a7fcc74b01013d6e7ad81e8909f21bc42786d69fef00ac1098021006d3fd61ac83869fe73ea43cf4ff187560ff27f7c5c709813e067c081ec8f7f21143df4fed853a0bba7f5c5c71fd302047b4cf6903253f9e40987949fcb060429080fe9fc705ac0258fe28f9321643e447d58f861f527f1c387024a1f043b3c8130ecd3f860d581da9fbf1d340404ec781021304763874a9fbb3eac0c64fdb9f521d1a12dc35904b53f662c584d70b4215ca7ebc04d04b51ed643787b49fab21143c94fd384ba3f4602a8fcf8f2a204c3a44fcd8c8a100a7e5c0ab053a01927e4c2c104053f1e38c885d10de21b239ac7350ff53f161608f489f870a740b0480790de201a42fc86110bd1d4e3a980808feb21bc3fa4fc18df6169c3904fbf82f60e4a7dec0a700853dfe0548f7e90f321ec43c8f369f77128c0474fb9895e16f27dbc0a700c93ed604180648d6f00b43a8878701021adc0f74f7381023dcc3c74fb390ce1e327d8c1a30c5607ba7d7c0811f023d627d6c8590f093eae3b88fa990b21cea7d0c02d04323e827d3c79b05b91ece43d87b29f4b022c1c94fa38f1e3e2416c4fa1803e00da3a2c8690e893aa636b87191d5221327cfc74b0f1a020409182609f373e6c3904f9d8dce3cdc7cdc7191d5221e27ccc04d005a068c7c7825d0f063e16434878e9f033e143c24733805a3e3a398c7d501021ccc3aa47278f021e2439387310e6e1f4c7c04f978e9e0202396c0810e961d3c393872d0e6e1f3c7c0cf8100753e5642c87ce9f271e047c74f918f12204c3e94f8f834607a27c1cf8301013e3602a82d71f171d147c4c8690f393e1e24e808e9f0b21643a74f838ea60b6c3d0c7310f413e0600383ec9eff055c0324f7d806e3d460408f510e6d3dee42287649ecb3d943c04f7990ce1e027bbc8690ec11f2e43387ca9eeb02043b08f7390d21d327b8c04d055602847b64f619ec21d4a7b7c02d042e079c0c6878110ce1db27b6c18d1ed702047b4cf510ed93d9e06180fc9ecb219c39b4f6390d21d627b0c1e71ebf1cc43c44f5d90fa20ee437883a9eb71e2404087310ea53d660d181e69eaf032c0a14f5585ae3d4e040879b1ea3219c3a54f4f81063d3604283929e970b347a4c1a904053d1e16681a904093d16378871f1d2f3a5c3884f438b4a172a7a0c01903b53cfe0eb831c9e7b06cc0da86e48e6b1cd44324f3b8b2e06242e64f3980be121279bc6f10e411e9e43787a69e6b1bfc1f385149dcb0be418f45cf8e32173c772886c9e673b8c00d4f318dfa1c82797c0eb0a113cb617d831e9e57172c3fa8ee590de20623d4c7191dca1ea2794c54107ce39c2428c8510dad1fde43087f68ebb1cd43ae4f278fe6201643d88049e4b1454791c7f30ffb21ec3fe4f2186d60db418382729e3f21843d44f1d802a005c2fa4f1b8332017c0ae4f198e06151428b4f17859209c278ac2c704e53c4e1ea847c9e23113423e4f0f8b96133642f88611035130e261808709993c36375853d09a213da785c01707ad06b60d681ab06dd3c261b5836f03563c1e16482729e0b09140234f038636031c0764ec387663b0a780c4a50766117a77fc0c301d93bf631b86e49df73bec66e8411199d3bee7788cdf082a333277cc2d91def1e04433879a9deb12ac0c085310b711ee643387b89de7021c045819a9de3109c2078cd09ddf0ffc38283fc9ddb0ffc320c6370c821b92775c2fb06393ba637486071dcf1c644128ee590c221c2771c1ad035e1b92770c4a507f93b7e253845e9dbb12bc0474edb819213b276cc4a102ee16e276bc0af1dab05cc0cd4ed3815e010a768c0c301dd3b3e25084ca9d9b02c412080449d9709140224ec98f963b1e43387e89d8b0b143634ec3894a115a760c4a10996020c2de4eb5875a3ad275fc49f0b770eac1ff45b78b76022c2db4ebd893e132a75dc177094216f275cc49f07fd3ade05980429d6b11dc24e84569d67127c1fe4eb189ca139c371831d1d5f074400d4ead8b1e10dc35285711d571c644028ea990f621aa753c2cb04e93a960d882709d472174411c86f10453a862c786ad051e3a7e38c8797109621ca74ec58f086e15da74dc6511d193a662c585729d2f216c74ac87b10f12fce5f98c051d2714fc6104bf38a86153c5f94e9189be138400d4e8f9d1e1a9c51a81d716253a3e7478a4b03ae2772747c1d503b227aa746c1b1058e082a745c58b0b42135c2b84e898a8212ec74447118dce1c42744c3e7085d) (ReplayFast.packedGroup 6 0x181e37486068bff1ba42ff46018dd21802422c86110a120be430882e90032184400482590c22092420c86f10d51f8e43787e28ed721bc3b5472b90b21caa419c85910651ebe42c87ae8ef721643bd475b90b21d6a40fc8671ff11c9643387248fb3219c42047c590ce1f623d6c7c50f591e663e28798903b207c40e480d903e2032401c81f10051fee40f87fa8fcf207c3f343a990960ea241fc84b107d20c642588308fcb212c3f247d790961f5a413c84b104d1cbe43d872e907321ec41c482d90f620b23e1c7c3109120de3e18836902b1f0c40a47f18f861fc2409c813108d20d640988348eff204c3bf4811908a20423d8c8450f611dce42287728e5321a4394477990d21de238cc8770e3121b643a871890d721b438c485790d61c6242ac8730e31214e43887188daf215c36b484d90aa1b5a3e3c8530dad1cbe42686d687531f1c1d440138e5e004a395c72b00251ca639480128e4b1c9400948f5813600ac7ee48f386b205ac15a83868f1f00b4811478d82ca23ca3b0c0a700811d6624f8fcc8e9b02dc767474b87663b8239dc0b31d950a0e0ab906481031d846ed8e1b1afe3804156804b03460a0c6cf80a10102348414082171f45020670d82831b3e35fc0b28e0100963ef465e87811aaa030c10c80a103460ab401680fd0202020c0c08e490e9a09ec7da81450222028482887370e76219c42c874b0ee202040c784970b8a1d623a6c21903460ab4016825d1f321e443c7861b10b221a439d874d010240dc24b8e451c7e3afc2928e3b20e2391a3c0c16511e91d7e0ad80648eb3391c2928e3e850738040d18d7f0096386c156907f1aaa0a0c6908097050200940a58fd2850741fc6aa8d7f1f1232f400f8e1b013a02fc0b98e010346012c156802d01fa040c00a80cf019a41940a28587050601f40b68e490a4214cc72386e5021a3e8439b873910ce21a43c68f9f0eb209744a080e104f609f42f2830b03c23712141c01f0432027405f81a300960ab40168283021a391c29285211c7e42147244283803e086404e80bf0346012c156802d18e23e8439b873910ce21a4392875f0f021e343ac8013024a049c7c78f5904ba038c2ee84d906b60d5438082830b1a3aa27c4c0a900851d86830876120fa0abc8358fd11af232246848d7b1ae608640248281034609747c490589fa305ac7e8802d201e32b468b8d9b013a086400e814902223f767ee8036a01f012c15783590346098482f8219201d417e1578c9320be31e27e8c04b055e37446518d991a2a0d6404e8149003a0a047e8506ba0d632b483f8d4b021637446568219013a0abc83a5085892e02047ad874b0e9a219c43487370e5200ec1f18012a0d70abc026906b1af2322468481a3013a0864840c2811f4541ae026907f055e05ac1ac9081034609843c8885920d5420e640814b18f142060268d151a8e0a0405f814b04be1d94092507f82e63d9a3b0d0610ec241f66be8dd50f0b37f402583590572068c3c248f3809602fc0a381248ec341843b08d7b195a23cc1ce50118b9210a4808507b8be2006a83cc47b098d23d604e8107028e3f747d048f39ba205cc07e80c31a96007c06781030152086404e802d02d6012c15790791c1a14240868fa10e7a0c9c42288f30f620d3c2a788f4a0f3027429285211c0e383c24b80811eaa1d2c13d886700d21cdc01d8413081a382c23d8e028f2f212c3cb47618ec20e723c2c2610f2221643c2507784320274157810720eb3e84839c73b10b21e7c16e50718046108c01d506f820e051c833d00d03191d8683090670ec141ae15787858f0a00b419390411eb141a604e8fa0a0cf068c0b9804d055e03f40818015002e02f406680c320ce322469d809d0432007c835906904ba0c7c13d827d064e042c6bb88f903c241b62f2869ea0d7068c016804d02de362429885211b06361c20b803b0e6e219c3c0878d1eb20e041305069834600b402687910f1e2164434872b0e761e143a6801300763e3c04083e30c36121c1ff8d82a0cf02a4822814503351d868308ca31af205cc07e822d017a0d640b5809d009a0abc8328145024a1d84434879d05b94196054819aa0c705cc07e4ff58572012c0d1835904c21e3c43487bb02d60c9c7fa50619da60e7282fc097050205243ca505d817a030c822905ba0b605240a38cfaa0b734340a58d3e8f2b01341ac82610f2a204c3a490450006015282cc2af20ad403e3c888590f0a00b4157900ea0af028416b4fa39f46097282ac3270f114116026816b06b24114092500d809a1dcc3b7884510d21e4c3b0900c9f133e243c74fd19fa2097a829c04d014e1dc43c8818d04ba411e0a29046a0a3027401f904d04ba1e3c434874d0ede02040c784870972132c722504d813a00dc0118e3b007e09ec034847b1c8a3da420984291c9238fc72384ab0a3a41327c9c02d209a101439b861b10ce3e4a827c019002e078478980f2a09b00dc0118ff11c753da681b85c71ed1412e00b83fea093013412f904784f60192822c76504c1410e2de85bf1fab138c2c347659faa1d923e0c8130f811e2615c802d02d63fd48218f588ecf1d9c3c45041842e4102821c78510b21ef2820c21d19652a1e2d38a868fbf1f0c3ef49a988ce26a281fc8670ebd40f67ac82571df140ee062801aa07305cc0474f73835207722b7cf7304c1)) (q (ReplayFast.packedGroup 6 0x41446cb809d055605fc0d180fd01fe0c94199832b0f1e1e0c7af8f850e7e097401b803f04f6008c0348da108f61ef46d3801b0852104c7718da90a32368a6d6c037007e008c214842b1b4236a46d6860f0a0a0f7a3b2c1250eca098283ac10d0e923e340d182ab010234fc83487371ef23ecc0f3825d04c20c9413d835102fe3d343af507181fa00540f081db049e182c34f895aa0df3b8c0f0506b9f5200ea830c4ad0b75417e04e9069006e008c6ac5051813a0aac13e8fdc9c37386c3c8504f8c4e122c43a504987420fb23a4c749012204340218c92a0230b442518fb182fe023a3a4cf8d03460aac0408fb120923434140825d0f223f9c7d6874903ce0c94808904d82fe3d9a808cd0d20b6404469f504983460aac7698c79050209743c88fe71f5a1d240f3832520fe31e48419011190141163c387b1069540f61689037895a023a811c04d1f4621ec1408d10a023009402a4fb19f1a3ec48088fbd192540460d1804d1efe09ec43d4fb19f1a043464981a3009a3ec443d500f82da402624b8752a00f0054066831f03c13f8e168808e9fa3013443d4f8d9fa23e3411782231be23c146dc4fd3900a168c2b84fd1821a36640508fd319463f440508165055604447d18db91ffa351c803827b2012008c6ef8fe3028a01940568deb1bca402e839803e9fc7044401580a11ee2063424387711fc63ea401f4fe39bca3f8a804c0a1055641cc01b50078556013416b887b0f3e00147ffcfa9006d3ff60b28147003e23d26f6c47b00d13796214842b082637b46f88de51ff314143078fef87560f6a7f1cdeb015a41e27eec1a10042097480580369fa704346cc80a11f7a3f4668a814905020aac0268877000a21ea7e7c027034201547e7825c9f9b3edc7dac1451f113ec613d815b1f6d3e8e026827d1f453e9e08580369f47068443d4f8d845a328a3dec3b1075e1b92086c3990103020419287bd021a3e327b4c0af00813d460a58f68821b04341ce478590da20742e544b9812e009c1468876821b1ef410b80810f7a1e146bd84b91a2e025c1568ed3021a2e167bc8fa6821b380468b8cad003a05cc04b82ad064a079c0f6819d033e36f47cf887704f604346a580c301fe1c2419b86e30dc20c6c0ed80f103c2093c30784830d3e380c28385250986381c705840d08de2e12086c09702d6012c156802d021604347a890689f3f05cc0a2814b1a96030c7cf4fa188e21f9c436410d803a025c1569073007600dc7d1810d1c191e163de82ad0972020419281a30f0a34241408fa104b91e160d182ad0f0a3e863c88fad1f1f085c0f34e1b9f5a1e3a3c2c26104ba0d641408d2089731ef47de84b91c361e146be44b99f7a1ef404084b91af63804656816b1f1e366c3c08d4b02220c94700809d04320ab47d881e7000a067c47a80371b7a051439f8fa10f4209ec82c4fb19c02027410c87871ebe3de43b9873f0f3606347fb9059028a36f413d8fa09f1f05cc1418d4b02163e3a7d1c4870c360f94703852508053e3e04e82191eb70ab483a45aba0d20a0c6a544b98f7a0ab47de802d01020c9402681a31f1e16ac65e8d7f1b3e086404e81650f021e3c6aa87830f0e3d7c7c287730e7e1d4c12e827d1b8a09ec7d08145022202747ad803f031e02b425c8e448b57068c15683250b560864644835911e609847c287ba8b57068c02682ad005a0c943c787830f0e3d7c7c2877304c209741ac827b04fa32246b98d77013a41dc0b38d3b0ea6030c7d08145031a064408985ab1b0e3f946c44fa181863ed47cfcf031f3303fc38483369f1f068c15683251f3232f410c878f0f063d7c7c2873f04ba09ec7bf8f8f1aa93e66192904103460ab43c787831ebe3e1439f826104ba0d6413d8c891efe34ec7c7c10b20d13e3670d8d7d1bfa0ad41ac816b03463dbe7b782609f1306343ba8f818f420b727b4c0bf10d53bee387834e8f7b02041928d791bb637446ea8359056a1ef468a828104be1e4c3df88f28f7b35e46ed816b1ba20ad41ac8dd501020c947de8ca3013a3da46cc83871df61ef43dd8d470f5e3e14061826104be067400681a104f6006c7f18db9028a412403680ad209e0c2c088822d06953da66bc816b06b23e047b481571a8d3da66bc835902d63da47c0c0a9056a41247b7c7930f7e0e1a7b4cd79017e0ad41ac81451fc53d6e015904c9eb302947b44efb82ca41ba778c02d20793b860508f6e928300ac808487b85563e8a3cac2b50f2921de0248f8c90eb00b47ad4873805a3e0235bc2bb0d6d21c61568ffc8e631244398486f855a4022393c02f0e4d21ae15a904484b7013412d4869891a3fba433c2af05b921860278ffe90b300bc7d848518cc23bea425c48b200d0166024805890930acc7cc484788523bc201dc02b007500de0158036807b00ac01e4039805600e201fc02b007d180e37486028c0b1ba43024125809604920f3c02d03cd0976026825c824f012c093412b809604aa1f7c02f07dd0fb601783ec80ab012402a443d809e10f21f5c02f07d50fce01783f287e300bc1f84129809604a20f5c02d03d507be01681ee83d300b40f441ed805a07b221dc04f087510fe027843e80af012402b405b8092016a18cc6ed063113ee37584fa89ff1bac27f44fd8dd613f227cc6eb09f1098602682608883013c22044f78dd613da12fc04d04bd) (ReplayFast.packedGroup 6 0x207c7088f5f0e6e079c01d819f081a36f4701860b0a0a1dd63de83da8e9b085c6bd804b055a00b47698d9b0142059408481151a963834061817f01fe03f47f28525064a383c70384970ea621cc7af862703ce38440cf8f051b7916ae7c6810d042e35ec2d58d9b02ca1d3465687751a2e1e0600e814911e91dd601682ad0096085c05081650f02352c68887751c15344606189411c1a3f94707848d1fd51dd605080ad1aca05140c688f50eea008c3d08e0305ae11ec6884d65815a0194033827b08f60b5c701879f00463ffa3a6cd9b1af605940508217055a1d340a48f888e9b3ef468b45ab821a16ac048809d008632b22d5c08102ea3e340868d7b1da616ac68b8d6500fa05b43a68e0e9a5f07a400883ec90f712bc7f1474d842e32b400e80370e723d8c3a287371ef21f2c156887b03ce0674008800d033e36f43a68d4b018603fc7f285110a623834703841707d51d36656801d0296038402a830b04f6076c0f0824f0c1e1d346978e031c16107c4894d65805a0ab40258217195a007401b8737103e121c7bc903f02ea21ec0f381ed001a186c6b280ff002e030c2028d4b1c0e052c2458497024e382c7078d678ad23b626b2c48702ea3594707848d0936382c70982d12051359630d84870a62381c24c8fe31c2521ee656801d006e1cfc3d087391ec60c9407e907f017a352c0a580e1062a21ec6de45ab821a3e346bd8ed30b5602026adc33306561b926acc2ad0c421ae23dbc3a90f8d16ae0ba82ad042e32b405487b702da383c6958e130b560a0c83287370e721cfc6a581451ef23d8c3d080bf003e038418a8dbd10f607b430d862b1a52381a695c2d11db934a62558d2a90f70c2c192833b204e41c23dbc0a9055a05d4025802d06fe16ac14190650e6e1ce46a58145207e207c7b180bf003e049c092848701c2038c269858d06e6023c18782d106ba384c3db849b20bd1d7e7c883f08e930c2c0ce81da821b3e340d1810d0502025c026821710f504367c680811a52342410b810d0ebe1d240888fbd19111d7e0ba80a9050634ec085819580863222086cf8d1a52085c68481a3009a020408680a110f609ec6ac816302d236247de8c890ebe356c0568d851dc206526adc065028a06546c284a12085065606180fd1fca0c946c3878f0b921e1c3b981948ebf35640b1821703460284026887b04f60ab469d90690e6e3de47d9878f04c20c941a88f4d030a1d7a6acc0a1042e3e8c6bb81a3009a21ec13d8d591912359c69d8d65015a36148058d5b1282362c01b803f1b0e008c2098d811ff2360a6b3c0a11eb5356610b81a30142013443d827b055a3f32086cd29021a35ca696c4a10b7d34ae29884029a5301347c682ad005a020469480a102ca356410b8d67022a04246958cfb02fe030c07e80ff1fca0c942928d2d0f1e41d46924ee1828a42426b3c21702fe05940c2908f028a424482d4d599a523e340408fbd212a044410c81650142068c0268d5910f609ec6b280830432068c15680c301fa424419281451dc1359610c80a1055a3ed40324d638852172401f8fab031d356e05082ad20e5356610c81650142068c02682ad005a1e0443d827b1ab202b46b089411ac6359c6b290731ab5359e02682ad005a3d626acc06500d205147b888f51ace008c23d8d58a12b0594050804d055a00b410b9095022a042466a8c8102fe030c07e80ff1fca0c942928cd70f1e41d46655095842e05940bf908f028a051c8488c80a127186c7f15091818603f40768325061641143c7508f842e02841568f889f9f0a1c7e7508d85ea0d727c6cd791f1a3742845c53107f9422605682b3034600b40118e1d08f601a413d825d10921e447c2861b1f523f7c75f803f07ca387a843c49f0989421605484caa0bf20342b84d5b8122021c01f905f0826356c1d5851d07f942061d583d6a0fb00641ec5077903e1d5439b87d520ed402e04882ab0856402a3a4c7491ae541e6214803ea0ef00ec00383ea9df30ab43108ef903d1414624690510306389a828c487091e403e04782d11c55400e40f90029fc70b443634dad81ca36ae0e4801a835b06b40ed4d67890e3584246848f1aca359c0c18fe29a5f1a7c2f285f303c134a67c682170e91344613d80688e933e340d182ab01021d2404e8dab1a223434140801d04ba1e447d48da9006d34466d587491f1a02046d68175013a068c01682ab009a41dc68881171a5641fc061832501fe3f943c785251a5a3d7c8078d249a23068c0ba9077013a4144688907f01860ccc195832501fe1e3c7af873f006e00fc0118d230f7a34a4695851b0a0a1b9430683da9a5310b421484171a5e34a4692849f0a5a3bb2811c531080936b66d587491f1a068c83b8cfb1b5a0c943c78f5f0e7e408c8344dad9f1a068c3a490771b56408c6d65077813a0aac0269080a047042c67d4dad81023e340ba809d0062068c155804d10f6408c13d828119f641a407e8737002a03348038f79063e079c0ed9071049e0cec305869f11d136ae3a4809d1f1a0aac040810d1b5a36a6026810b1a7e00b408b8da902fe030c07e80ff1fca0c942928dab0f1e368c0b690759ebe40226d6c10d0e9202747c6808120a2365c83a817f1b5a41da812c351072536b60568da7018603f4192878f1ebe1cfc01b803f1b5a008c214805f1b4240946d450778186))) (q (q (ReplayFast.packedGroup 6 0xacc0d181450292416c6498d9f06b209843c8877b20ba010476680ed041a365c1858027050e070212ac2b30346168c3ab8cbd06b23d4412a82608eaf0acc7e787571a8d1d6e16282ee8eaf0acc0d1835910d6098405e87911f5a418c192878f041a3da22d1c0510566068c0a2814b0b4632f4841835904c237543c945a39fea35547b4820d02e64242014c10d0566068c026802d01021dbc0148749008632f46498359201a09840c787931f0a3dec7ef8129090e15a42d18cd703023bd40478ccb058a126466d40298ede043415981a3005232f41ac886b04c202fc12ac7931baa3202014c76f021a0acc0d180291a420d644358261017a1e4483180411f5a0c943dd40298ede0434159804d005a0204014878102ae34a46aa875b02e6023c7668487064637147cb831502da23a472484af0d3900a6040876f021a0acc162825502ae34a47268d55017e011c766820d048e371472580290c4236043ab475b817e1d6c0148d479d9a3712694c2b303460d6413087911f5a34a402347bb841a1e3a3b7c10d0566068c026802d0ede1eec3a48043197a0d641308f851fbe121c047818119ae126c4388cda9a53083468ac3270f1d1eee3b78145021a0acc0d1804d005a1e043dd8cbc8f03043415981a3009a00b404087811a421eee1ac816b04c23e147ef848720711e063c08fb68f1b08443c7478185ce011a3b7c14504aa04323a4c16b02ca367a12ac0810566068c17182551a4212d61ac816b064e3dba12acfcb1f6e325c65e821120a904366e880811af234ac651810d1a2a1d243dd8d9902ca1e041618093003a00ac02588f5031a08343b8876f0ee608a47d487451eee36e401c805500ae09ec25a875104aa1e346a382ef1a5202e46f544b588c2121c25a8deb0172131a3ddc081072a1d223c0c149072a36623a4cd2b1946043468a80931ba235e46ed82b506b21eec3a487811b311d266958ca31ba2376c15a810d1a2a024c3dd8fcf1b7200746bc8dc10e6e00e46fe820d0e86015c02a827b0e92351c6948deb08c205ac015804b0102377c24387511bab1efc6ea4ddf816a1312694c41f1bca377a3a4cdc10eae02fc7a8874901c11eee6bc8dd11a56328c0868d15012600740408149029636646a38def006e34a46bc8d150296351c10680810292366405a8dd11bb60d6415a8dd50f763e1412f8df384f60bba694cddb005637546ed816b06b20ad402587bb0f7e3ddc7c2875104c234a40068569025537be0a48d990296351c6ed87370f7237564798d83864a41fa694c2c51be6123c24d8deb1d7637ba086c081072e35e46e8810d1b32376c6ea8d2b1946026c6c4410d9baa34a410680811a56328c6e88d791c06055c6a3801f1b0602fc6e0886b0eae06740d080e1021a36e26eacd29010234ac65181451ba9380e6958ca31a5202046eacfcb045236e2694c0811a56328c6bc8dd11b3a366404d8dd51a5237f66e08737006e000c002886a9b830d6415a903f1f66370400682609bab026c05581451f9636e4032827b1fba0ad46944dc186b205ac0924d9d873602026c4c2b506b21e026c1c3951bb535f61c6808e9a9f1a7c37081af0bca0c7c0ef4d2b8b560202694c3971bb5346e0c18d2a996703bc07a80c7063921c636386c50bd61a7a3c0c16520cd1d361d083ea8b5702c4021410d853a0c2c0ed4081810204346ea8d7d1bfa00b4159804b0b561d3465990410222045c0858d9d1c4a353c0ba828320fe030c68d83251fca03fc049878f1c4e14947af816d2012387a3a6cdd50e9a087c1088e291e0a37023a6cd651baa37f40d1804b05663ef468d8ed31b3a059408481150292353c7128fcf01863f940bf8dc101fe389c78285251c52387c313849710e916ae0868d7d1bfa3754040874d196641046948d9d02ca16ac3c08d1a8b57026c0b2817f00960acc0168871015a388c7fe8d4f018603f407f83250b563eba438c09b02ca05fc02582b3005a360c70f8871103e1cdc01b803f2112104c7114d838136059402582b3005a36247119089202200dc71587371b06207a6c4c09b02ca05fc02582b3005a3ff48288d4f0ea6207c0618f5f0e6e1e3c01f8325085204142928e249b0b030c0824d299bfa0acc694809100ea027c0498e231a3640447158d851c3e18ac3998d878f161f0c35c4d85893e4212694c1a3009600b46948d1b003a00dc39b87391ef21d147b1878f064a41fc6a780bf02961c940718057073e13bc23083c107ae3872694c17f03460acc01680a91b0a186c6c38e271a5634a4715862b1c3d361e054804b02da361c243849b201d361e7ef881f1f0a1cdc12e803704f6007c7bf8d4e9b0b0acc424873304f63d7c7bf873f1a9e007c01b4d83856601f424d90891c4e00dc69487370c3636067bc87328e9b1d3410680468e9b04347698dfd01021d346b2c0910085344630d83fe90e3121c24c900e8e9b37546be817f1b3a05940d1804b056600b47de8d1b02923f3c6e08043010e02cc7118047048a38a43a6904f1c3d1d3630585ab0a62149440f8e271c4a1db42e2818e8c1703fc00b83fc8b57122c2468e1f0a62389a014c029062a0382086c0811f1a00b4156810d1af6012c10b85ab0e9a32b404e8111022e042c6cd8e0d1a9605d4141907f0186345c1928333065603fc7f2801d0a36149470786e51c0e05b424b88710ea6) (ReplayFast.packedGroup 6 0x5fc7f280fd01fe335c19285251996125c7ef87531f0a3d7c12e878f04f60834177400d82ca0acc0d1802d009a334c0068cbd022a3354061817f1fca03fc66b8511091a171c7ef881f0ea23e143b6881104c216c408f8190801b05940d1802d001a12342458cd71996030c0c083b58a6203fa0d2cc9302123202070c2b301c1043605f8081021a32241ca80e38566068c071410d816a010a05fc0031a56328c6ce81111b3101be1db83b50dc900f63ea83ea801b013415a83590add000e0408003001a00f4656809b0736366a01ecd65000500360018081034a026c006839b1ae5003600181a50126026c039810d01020034686803d072a348201ec21d01c100360d2810d010208741cb803d0006069404d810d034601cc037800d1b3d01be0d18f7f04f609743c88fad1b061e3a01ec003034a0434040803d043a0b0c04f809b034601bc0398091005a0e5469f8da7017e007c0bf9011206a36bc6d1862b0e6621243c1827b0e520e846f68da087831ef41eb403d8006069404f809b021a068c037807100e600b40408d9d1b3e34fc6d38359017e007c13087650f2205147d48fad0e563f2c1cf8d97042600f439983e30c363ae46d141a5800606946b28c88834b02041cb81a484ab136c28341a7841a08447f68c96834b04340d1800300e63594071c4b5197903860d1800d86b20c9c70d8260800702041cb8255000635ec637810d01020b5470082b902d6087419383a91b7a038c7088243001a0ae410e8327075236f40b58c6f05aa02fc00f80370e6e1ce481f8f790e8a079c0ce80e11a2e052c1e040e1843a007c01b87391ec602fc14e8fcb03b6051418580e081c7380415c821d064e0ea46de816b18de0b54071800d9a96069468b801d006e1cdc39c903f1ef21d140f3800d034e0f0602a8125024e015c1a98ea0834f05246cd8f9f20fd069615c821d064e0ea46de829d1f963dfc0a28d9b11ea063400287711f5a079a071c2b9043a0c9c1d48dbd02d6012c637802d05aa02fc00f80370e6e1ce481f8f79103e1d147b181e703da121c0d381a50c42189470982c50782345c0a58057024a049c02a80e30d5a0d4c269828f0f321b5a1e0c0ab1f96023c0a2817311ea366a1d4c19f1fee3d940f3428b895a0ffa144c2f9063909560018d2b1959000e040839700050706255840482531ea418c40c184860bba001c0030182020408681291afe0874684801d006e1cdc7bc8d14825335fc094821d02ce35cc0e087371fee00dc6bb801f1f96055c69d41c18566068c7bc8fb30f1e0e0413041299afe04a46b9821d01560acc0d183270f1e1e0c3c38f850ee60974823818c825335fc15981a3043a0c9c3c787831ebe3e1439f825d006e09ec00f8f7f1a750306001810d056601340168081018202ac05a80b90e9204a46908d9f1c8a00740a4821d1ffa358c01b8d551c8e1cdc0618fe5103e1234724418f803a107c23780391fb6015a094c7490566068c1ac8261043a0952060c003021a087406041218e821fc4260411d830203f2060c003021a0acc0d1804d005a0204094816b0e9231c40608d21003a00dc39b87391ef23ecc3a28f630f1e1ccc130825d064a1c041ad811d02420a1c83f80570e4a37146aa8461073e177407184ef09aa0f043e38e3b07520f74313860f1c9503060b58c710e9205b415981a3009a00b40608f7f1aaa02fc00f80370e6e1ce47bc8fb30e4a3d8c3c7873304c21774380835b023a038c26a884f10fa3cc2094c10d00060acc0d1804d005a070412a826106b20d6c6388d21003a00dc39b87390e7a3de440f87451ec61dcc3c78733090e0c9438081291aaa41fc6cf814900ae063c23084b709923912094d03f02510956159804d005a1e447c28fa91f5a3f7c01b803f0e66121c011801d07ca186c69185bb1a490706040810d0006070415980c104aa367c032814505660134016818d11ea1dc43b680231f523eb440f8e3b007e1ccc24383e50c3616ec71f42558566068c026802d02e63dfc6aa80bf003e00dc39b8f79103e1c943998487073e0fa40478e3f058a3e4c7268531093639220e0c2b30346013401683591bfa09840a287911f0a3f2c7d48fad1fbe3fdc01b803f0e66121c01183e50c36371c2dd8dc8825302fc0a58725024e015c07185dd07d213641e087b6818309ec14e8fdd1b89000e0408397000500a62f286108007043415981a3009a00b40408029016202ac05a80b9191232f46498c790e92334c1ac8149201a1d941308dc1031e000c7c287431fbe12dc02b4029821a0acc0d1804d005a02040148d7f191203046b98167025234240e08327031a1dc43b687731f5a207c0f784870c361adc7628d8c8383068c0a2814d1a76030c020820d048203b46bb830b064e009c14381c106961ec43be4129818235cc0b382b303460c9c8298fad02520c9c3c640c1856603040a282551a123f3c7668d7684ab055c69d8327008e3b341068d770f1e0c5482241298f1e35dc10f8ecb1b15030615981a3025234247668d77050e0302094c2b303463f2c7db8d7704f60306108825d064e386a014c10d0566068c026802d010200a412a87490b461d5c6358cbd19260d6443587951b824034130800301820a241458743031e1e4c7c280570b2a3dec7ef88571fa604a23abc2b31f9e351c1598fcf1d9a36246cb45a380a2)) (q (ReplayFast.packedGroup 6 0x185a32cc65d0db2196263fc4db192531f6378871c98ef113434c4c7580c612120a5c14b18fe31cc0a48c7c829731d463b814b190d31d60a6814718e9417e0df86ab0c0d41760088005096d416e1bf8d2aa0a71cdc3e583ea99cb104c2088ce4a0a3134427b504f841e084c65a4ff39fe60b62823c19b1a813c8e2c98f22a08b076466dccdb0639410e2f1865a9e4713448218f231e31410e06e8d4a87c7059c1f15041842e0b72816c2ad10e940a639381e8a03b09e4180836aa02b149407f500f833e403615d81e8a01712f4804d06b0fd93ffe00c8e910a151f263e487dc9ff319147074ff7859a40527fac087010a1b227f6c4791fd70eb422b4f6d82ce3db22bdc57b02853f7679e82029fb708bc16e4fd78ada04aa7e9c4e507761b927e7c0c705fa03b27e6c3ad003507be15981ee9f8f11140864d879b0e07a24d9c4a90d220eec22c498b90aa20fc34548a993163f1c45480dd13653f1e06c80df124d262e473898b01b62ba27dfc6f30e213ede26d8fb58e121b927cfc6a91f3d3ebe2ec85fe9f3f0f1433585fe9f2705d46d34f8d878e332a278c6d109e21812695c5931a553e26034815c9ee311342414f6f90aa1f9423a4f698e1214da7b1c2ff01d20c827b0c58b0b4a15c27adc111022e174a7acc06305453d460e9829e8e031c042ed8ea89c27164c3758e129e5f36a42e64ef5909a3b863fd84f69dbb13e43fd884c9c270bdc1c18e129db3210442e8ea18de21c42726c6e10639392e1ed84829c93209c3d54e4781aa057a722c5d90c0138fe33086129c77095c3464e2b8aa238a626984f88c6b18d43724e2790aa209c2ff4e25907e1a32264c49109911d2612b87490d19384e1ba8e129c4716942b94059803a00e47ed80588ecb1d944294cd799ae13da392c6e70e49343e0a58d0e9c3f0b1c0d88204943f0b040d482350409284650f8a11078a280270ec6cb0da2145270dc6a70d62210443e8dee9c271a9c12b88570f660d720dbc1b703721b92708c6e503720dba707c1a904720812706c491074a0fcc80e84409c1712541d2862b07e5381e694845e9c07013c249881e9c030ae40b78f969bfb05ec1b3813a9bdf1be438f4ded816a05d40474deb816a05dc0474de5857e0a5c6efc1ab04e1376600b8d9f1d2203ba65bcddf196e08746ec4ddf845e085c1168ca89bb719ac5d84dd58cce198c5d54dd190f2216a6e4c4e30f19371e26d8f2e9b8b17643024dc188ce118c67b4195832a0faa6dec0b7015233f225ac48b082612d41f84db98d123e8a6d7c651041501567ed80549b5320744364da78592023a6d1c69b1e01368614081a31fad367e2f68d9d8e0e1b926cdc087010a1b126ccc2eb00c20a8a6cbc2ab034209f412e4d8d8932187c1f64d8b810e01126c4c179019604126c1c51d1b0312ac2014d1d894a34726bfc3671e2d35ee346837f04a60da26bcc6cb0e3935de05580689ae70e2418083689acb018c0b04d638e2e352c2d387f31d2a1c726aac5d70c01352e268853b09f120b641688209a5713446954d478e2e14ec2d38fc11a7f173469dc81d110134ae29d8fc109f21fdc43f4d2989c6160a692c0c50275348e36f86109a4313742834d1d87660ffa68bc063054d343666b84fe9a1311e41d683d699b71b8430b4cd78ff621b266ac5a50b161732669c4dd0a11332e3fa88230bfe1b4427b4cbd89ba1432656c1d9064131c637885e5089a16046388698992f1abc38e4c9387aa1432644c7e31031320626d850a98f3075c1914c718d5e167c38e4c6f90aa20fc3474c6b8dbe18441d783d691eb136c28448e9889a161a435c59f1e6d1f1e1ea86168f77179434c47b7889a16023d4c7f50b4e1e5640c85ca8f1b04d42c147818bd2006a3bec5a50ae91dee269876f90121d963fb84f88ebf074c14447578bd2179c00d47499072215a3a2c54f09f213dc06a83bf02c212140c284b30ba51d0e26e85808aef16342bb473981d60c82394c5e50c251c967e387108daf09ac1b446b785f60da2326c1ab04e5191e07583228c4b1764347457789a615da2eec2c906ce3efa2d1c02d0fa63e547af8f97001207a22b7c04f092a207a277c0a9011d136678d808e89ab027c049809d1a3913261d28419096f0fb425ad02b00750fa60bb80b7205d0f8e157838683c7008c04e8231084a00ea0d3c5eb0d3106963a987c1070d065681580388323032c831410d8b66138c2c040e382f2032c09d40e18c3e1ae205fc0b12059020630783d880eb03140b88151027500360f181dd05fa0c7a001c081000600342d58cad073604446cd4033809600b415c816b1ec100360018081017e0034048807501c600cc01a809b013e0e6c6b98da7032203846cf80c3058640447d8817f1b5e127c07e80ff1b460c94288862b0ebe1e3a071c00d01220654086800d00ea024405f82b3000602041f181a507d2324c0718095058631e40d380c302fe404407e903519b60c94665878f0c56361a1f4cd6500190f8e086800d010216ac64980a319a50696048804303490036001800d1b3a0f8c0888d7287c7367400680bf00060f8c00180bf001a367408880e11b3d0f962f9907a87c70acc10e81111b510f76323864d0dc9064608581111a7d038610e80e0801b02fc15981a3005a01340018081021a34ac6448c9302ca069400680b901c604541618cd50186) (q (ReplayFast.packedGroup 6 0x46c28a6c58d0dd644a48a68eaaa37313c47544d7586f235d28dbc58d0b262be25e4c58d0b32164c5e451b5811a006413951b382360db28d8c1bf22f546be4128d54a35b169c38e4d758b3235d2523c6a30d4e291a88ac5db0d6244523c0c7810c25466e19d8b3495a315645685127903a200c3fd86fb09a2169c8934f93a306111409a90e70b061b7c3718f0906d6185c23c815d23363e4a66bc6eb19ad46ae6b983892349466e02f919aa283450418c51a98676295a8d3c6b11621469678a90d6a3470cec59451a1867629426bac3c90d4a1bac436885318de1f9c4128473050e35d28cfc33b149d307e29f854f183d46762ed86b10d1543b635386a5147d438e87690e3026a466e078815ea33320946ba519786020e241b551958712464e38390d6a1db005400b90eca323014c43687e708e526868c89193134216544d851938b2e16745de51918b32164c2cd89a49f7f198c7df518f83aa0a828c6cea31d41462e3318ed8a3130eec2fa51878ace3da28c2c25121760a9a8c1c4eb0272160a8c0c7050ca945fe1808d9ea2fb0ecc2528458a2f7176435191799dce18024c5c5d90d46262a8bbc49d099545d6382865ea2e73a442838509075a45c6073801aa2df43dc7a2516d8cd62b528b5c6fb0b5e3e6a8b4c66b133925461a38950928f45a45d0855f128d45a62ac855d122113362e684cd0e2140ee2838509075a40ea8b3c01708bd30662d38c18a2cb1b9c3748b0ca2c7022c07e5161802e03c28afc015028545764a283391695456e17382a6a2b3139400d515789fe13dc18a84f08c4b1a8c31251558c22185c0ea867ea2a7443c27b474590ba21943fa881d0e8945463828536a29f06e40d58612a29b134c2a79129229744ec404514986762cea8a3c54f0aa62e928a2c661077e18428a1c179019604f28a0c6d509f144fe05b84caa27b12a4362513b8fee0c4c27c513986fe44de08d836a8ef715343bd9128a26b0bc41b5513385ce075415351318d622ec2897c6b118a544b63588c0ea25716942d38beca253134c7b0512789ee145420385ca9e4f006c184885189ce1b92423c851108d15de2698f270aed44967b08f279e4e13da794cb9118223ca45fa51238d623a5a890cc590b4a312a88fc0a5200544764028816a237153c27f51198692239288bc2eb054d44561f3862ea22720f434751118356185a887c7fb221b2194750510b8dce1bac576510982e2023a883c98d06ee2b3a882c54d0a9e2eb2881c54d0a9e2eda880c85d0e2143fe19d8347068a22ca87ec185073943ee0d882c704f114ee2a6854f0a762e62794c6b11e5131be3518c6ea1f335046b485c71ad943de3588b0e98df176463750f585961b12879c54f0aa223b2860cb0b0d462c4a805c09f2015250604f8940a00f030c8034877812e21da7edc2af1fb5423e05282dc9c0300b47004d638df6358a25ac09f0969038624c80e09df3086c77c4731813e1cc2437c09d10dd35d63518d74a11312cc8604fa7803e3e9a832c41920c93ff6844908e9c5716347154fd782da3f5a6edc6631bb537b605c90868efb0b0c6f640c1817203020c7c58b0ef9026604c818e820f041c7fe425b856a096a434c0a310d1219e050886690c312444304859856e2162853c17d214d42660be9098a1e305cc07f4dc58d4637127fbc17f1fed36be1678dae9a97164c6a5457b82fa15ea84fc639213d3a961638ea4a1c7438c03450ef88b6116426e83ad0a1943b6139808d08b143ae3159028a1d304d42c250e7826a43962c186e306dd438e042808704e6006422c50e1895e437e165808ea1bb1b741b450db837e0a4a86cc135216d435e1808336a1ab0b04104474f802a077a0cac74f0002002c0ca50d38352081a868c81f00160faa867d05d03d54336370865aa197027481450c985f60daa7e2c2351f89431e13e9058a18b12a416586950d8540a682e9028a187067c10881e683df068c0f74d7587923712687cd0f18be1aa45f34d0f8d4a1a8c5ee414d829a343c6ba4d81a1861c243838d80a18712ac037908aa183104c72d4851a0ce2142842c36f052e3c22423d06719be211c6715067a10a419a85fc3c9078e27fa6eacbe1078a2eba5d4cbad1baa2ea202ac01d00a915ee069857aa17b067c15c81e6a177029c03350b98356077285bc4dd0b0542d60be8d24a1671b943de90b18bde006a74bc6f11d2e1c72857c36f072542b631e828a9e2b06c478a50ab85720c9c43940558126015401b50a98222026c01b50a7894e15f42de50a58be2112c34c50a3866a0cb479e86e50776006a360c1a904151afe35f808d0d81428613582a0a13f1b6436f823d1e7a0b0410241c5833e079c0e287798ef21e0a84ec6a90bfd4036315900ca137163426984f6a0d7067c8354da99b52174a84cc57d0279342e27686e4829b05340a38d0a9cb7396c20f84251cd5396e72b842b1cb5425e1568872a12b1b7c2864c958ace1594648c4db0a19323e6478c95080e3242832c41120c9424626786e4882b10542108cc2a11f423c72c842d1cb5423e21184251cdd42262068419082e398a842c4170826106473e5083834621d2399c2b30e650ea610983a8a0eb33442048cc8a0e33eb40f4506b841e40b2834c58d1c51419e8338429085639ba833ce69085a39aa832c40b1989324e2f18612990f1a0433f865d8bc6) (ReplayFast.packedGroup 6 0x132a47dc3bd0035025604a84dd026a161c86c84a70d6a48bc2df85070a3e23e4783830111f6257419c8b5a91f73c1c180889586760d1c47d46b587aa0a461d68458812b46d404a82910b6e167c3768895247e244c21a86b524122fac760921915362e7c5f389449d831bb421b91b3031d1ad61e984db242a1ad41bc8a77086e475c2f18705110d244e3768351179a10d44898be91566256c5db90e717cf0de42ad878491f30c1c2f486e4912b46d404a82910b6e136c283851d0a3e225491f88f9242a313247cc4352492143407386b506f229dc21b91d70bc60ef49204895812a46d4148835118ae10d44898c4b15660de447c42919d823c4a04ac29107aa025421acbe70d4a1a9c53b4095852248fc8da8895012a10d4626521989762e7273bcc1d0e0a42ca443d235216510d61ea86ed086a0de49234435831e10dc1ea8bea812b225414883d5247e46d45e68c4b07aa130c1df86ed028a169490c885710da3a54402881d2496439c7b785cf1cee172c0248051012a061421a815d023615cc3668f9b0e3a0af408a88871ed9492e1ea8be8912b0a441ea923f236a0d442618913242a169435a837914ee10dc73b84bb14d91ad62d2858b0de21bb40a2818f10ae21b47cd804f086e10e474a881d249631f42e585cd068e1ad405188951ed9244e0a28bcd1226312437886ed0b4a2ac41bc885710da3e6c7978e95103a0cec1a3816718fa172c15e80a3070e06343dc876c9af7176c3588d7b1bdd32262388c890b95492e2ae8559120d0a46148925124952a6662486a71531494663486a71569493e92786a50d4e29e2927cab30d5a2fa2925d24b05223132926c3391289492e148923f236a492647c91b386f22ad247cc5a50b161bb4436881d11f231a40c7843717d5464e12991b291f33c4c24184b30b9614e4283850f0dbe1b8c0aa8f090f8d0a4691f91b50522464c47c923797ce1a945e748f991f2120a8c9c33b068e464c91b848317ce1a9c923519392b21a9c52d4291a47e0a448c99215868e250a8c9d21523260de453b843723ae488c91652478b4a29dc21b8a6d0986491625d8e76a42b49148c9c5a50b161bb442b8f9d1d2a0dfc19d8345242a063c8e3843714322cbc8c98be29857465c6b9811b1e2a3f6486b87090e0e30aa91dc70703f6178c33b8656852346d491f8f13090612cc14888f9a4761e5e19d8b48852323e41488379067648dc52d42918b4a162c02886ed10aa215c2e78f9d031e0cec3cb8e95030a0dfc91b8c7d073a1a2416a829114b549161bc8ab091f30cec1a3923711f1490e1c490d6a2e31b7c2f485e722e21432920c01b060e1b9291fd23918b548f625184caa477465c6b98155222214341368e90a4730d1c4a65237a32e35cc1c4815322220afc1ce523586121b92919c65b0cae48c625683fca36b46d425390a70b7a48be04481831e41487e8da90e31506487c8da8c050d4e0de43768433031e2ff2915c33b1665475e2d28a7723ae2ab28dad22b21b22ad48da922d8676296a0c7c58b031d48ae90f922b245a436435383790dda10cc918922f031f215c4028855107e16940c78f6102361b44366868f1f3647ae12991eaa463162c917cb4906763132916d0d92369295652a833b154948ae86c91b523f32d3419d8339129d46d66b991f908b646d422e522986762d328fcc3d5232e35cc0989111010a0234136845f0772132c8fc52038602480a8d2c3891c8f35cc38491a485271bb442988551e3e1e5c18c829300a2391a913c18502b5439e25d8bb4a1c7439c7c990e297f7164c2c58bfaa167006c18390b2a44b06fc77452238e0e46aa910c5a71e75244e2ae855912252f9e5f386ad1561487e90a8c68a43b0624797521b875a117290cc3791565485e62f866b176948561a38958a427317c3558ab0a4230cec5ab520f9f6e1592906c6610c212f362ca858b1799482e1bc81bf23d130662d28c18a41348242c7858b17b5482661d859517a1481e78f92058da60c62901d1a506d1480638385ef0dc947fe0558064a3fb16bc2d28c229383270461d8591138d27062c58597138147ee56e858f15f147b636f86db23d947e600d83ad090a05542864f0786de3c1c1b54987930e26242c88af8930f162c2cb898691ef0d1c47b51f78976172a8fac66b0ab218048f9cea30e2147c636a91e6a3df0c047db51ed83fe197a8f5c37f06d947a642991e79e3e209418c91df0c09478626e91e0a3cb17a40e586129eff3dfc24251e38e0a1b928f0c507075a0f628efc3bf01aa14328eecb050b2e263a4d6d1dd135a16544e351dd8b3a165c5ed4bd397a616542cb89a697a72f4c2ce89c2a3b71c1c859498393062b742ce8988930716542cb8982a3b31694404887f031e44e689c8f36a22344441394a7b9666162c59a49b194f6162c53e42858d460a1476c49af935e162c2c889b0935f2fdc2cb89aea3af1a948ce4f0f9e1e3a828ced19d1eba471a770c6ab108120a67708828a3ab134c8e9c4d1183926ee2cd89ba91cf0d0447351118bd244428e8c58d0b2630da8e7c6a90792335a4ddc58d0b2626ea8e6c87d238d472e44091c6a39321b475487fb061e13e28e3c6b10df21c728e2c4d319ad470e19d8a54a3830cec5a251bf8676294a8dec3c9199546ee1c4919383f6464a142c5d91d422174411883b0c020a1431251b186f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7142718587089206b46e88617073234240ae41c58e02465c78d8e77004e02540d686170c260efc1e8867f1ba21c141bf838b071a0e640ad815d01aa221c26786e306de3c1c78a826d24d60fec0e286af09f6305c73884fd0fe63a5458b8f3923f21bf438f44fb8e0239dc0d6861707a2184c33f80270e0a221c2678dd10732056c06a8661077e465c04a88f921fe2b4c750873509f523e6380809515d6465c4f847019d261c04309861107a223e40e5923491f304d43808e930c220efc04a88f9162e2b4c929912d15d523e601381351d261c0430883d111f235cc3098fe11e960e2c5f7837f077e046c04a86ed21ba494460b8e71223645bc26992690a9a440c5d98e1b14dd437674987010c220f4447c8d7321fd2fbe382865b0cae3c045f749f1812a27c25f7c3fb10e11c0633081350236009c04a8e9321ba496c1df8bef0cee46943808ad315d62c5c896cea110ba1fd4859d09b15fd1c0637690b324a2305c738911b189a134c93491f90a9a440c1798bb30e0229ba88dc6ed169e2a9462a8dcd18b20bcc380c3790e0142ce43c8f2910f21bc4388885d0fea426c61c859315321bb44208379237d21e643c919b182644b474b85a524552fbe86e80271d26496c1e883bf0cc204c409a80950cfe1c1485984cf2236009c09a83d10e0a04c485984cf077e046c04a8bef24a2305c9348555888a15442aa8ba6a4d339c427b8cd70fe60de44028aa51c462a6a5f7c02707a22fbc3829268a4d71c142de8529095e197a934d0d721fd496e30b8fe10486072c1ce923502a649b492d4fe19fc2076c1838368a43f39c48b784d31e7247e419c8444a3f32d3c2a68b26a2df1bb46258a9b188e386e1bc8e1a90f30cec43c8b34a2372b4c57591b709ee1fec4328ea1162d43760988389025a03f27c9c33b13e93ce692891b319ad27c61a2833b13e13ca619d854f09d93c8e7918483077a017c8194f239e7211f4221808e9d2717a42f392349cef1b842f48f069ce3164c2c68c3a9ba30dac18392349b9b30ec2698c069a6b30ec603858d09f92b4e5698ad7160a15345764ad395a62b468798ad095a72b4c2a98ae690f3156458e44ed966a154c5904445929e245c2a6892e804f009c09a80951a6a48bc2cf85bf011a111425584af1b0a3c842c383bf07a20dfc26786db0dbe1b8c275801b0a760dbc78a914f0cbe19848cb84ed01aa373443c916e9b9b14ec2b08dcd1ba213ec3f98e951ca73f047988b4290f30cec59d84fb10f21fca6e8cba718b2308c62a83e70d6239c26e6c561180e3ca460a4d858942111423e4d359f2643a2276c095004e04d40ad815f09da34242c386e30d6b0e641b5451f9ba23a82276c027026a057c02f815b0732498c1b684490d6911ee25385be838b017c684847b0962023a013cd85004e13b41c481c489db0f4447c85d0838b0f4447c926a804f16dc04a8d850a7615842768b0315de39dc1e8860f1b9a17dc28f8325232e0e240aa8bef1ca634d46fb8027057208440e24e77a4e649d40cb810289db3614939851f09d915de2c9911a8a3f0f4428f8d89248d13b66c283d10aee23e473b839921ba13b273bd27324e923e68a7923489db025427645779b0a183c3309273012a0f4429d9275030a0e6c0cc839900862fbc124867f09da1b74377836b023604c40a9857689db48d400a84ed11f12fbe78a85d1a2c60da2136c1bb04da023a29dc53b17de3a4c9344577812a49cc37691f90aee120425985d11032206c403885f0e2249448da83791b52164c3a2c58b17fd17462e985d10b2644aa2bbc0951b0a0f4427692730b6e0efc219921f0b2615dc3a28e77128a2d2c2d38f228e8b164c388874509a2306a93acd8902b549ce8cb813122212fbe5f78c070a8e2e2a938c58b17f949be1fe8658a4db02dc79c526ba2c636241b75269974e14f4611525ba4c6496c242453b8a7648fc5fa8541172136166c2801722220402931c48308fa054c265808d1e41231619d88c4a48b169c2d28c1aa223465c09680fe9b0b1ad491a8d73002a040235ad11104da48d228fc38d1b090256930851f012a137486c81350b0e129c35a4095812a147c1e983d508ba2c5c92284db24c6495a933c55d24cb156446e52638e1223e491a5245898616dc5818aef248949562d28afc8aeb162c2e5911d0ae9147e04a925509ba436409a85070a1a161c91780eb094e16fc28f88f91e0e0c0492b8b16a4c30bec92ec0eb063d49165708aff16262b5421b924495df169c2d28aeea4ab025492a84db0a1a03ac58b925d24af495c475525da2e247ba92dc443099545be8b78b12a4ab498492a525786822b0292ad24b012a495c0758b1711c2495492e811b0cc20dac1bf925aa4c31b8c925525f886e063a92ec6df24aa185408d8f0891c32384472854b15e1496e58b8b031d42216c74a8fc115e9495692b86df012a03ac3088b03162e4954470c55d0a86238292ac66116062c5c750885d100e495292cc2d50739495e2b2850e82eb05d40ad525595ea3f6457f525393d619c456a524b8aca141a56fc6ad15bd49262ca858b15b5491e8b1836aa48323642a28a8ea47f15742a18559121548d68b1801b242b04c478351d7a3ae152c2af8b94a3af243c2a38932a36b2a6c7ec8a8ea2c70c1c184801a9e2717a40dd4ec1a2c6116a5f3c5950b16246a489c483015a) (ReplayFast.packedGroup 6 0x164c9384a6b8b26162c5724a5990aa17647124a55826a2962527d19910a528a63de83d8943b1ba48bd4a1b81e2056a44cc2cf1fb9009e04385be8027009c0098887826a29aa43cc55b17211dee04584c48a9b1394757412596760d044964095949e38aa009c12518921534092801305f63cfc04a877b14562e8c60186710b1a134c2a98a708ef72c6c609454d824a025460a8bb7189631642c9854d0b4a2262092c125143a30e400982fb1e7e02545ce877b110e21e45fe48878ce228a243cc5931532156417d8ea110ba216c43287f510763a548938d7b05f6306c6228e93110e21e23bdc095173a156417d8f3f004a48dc52a8bbb143612ec3388e931d42217442d886510763a5440e8d7b0b962fe43bd912a94ab2e7417d8f3f145248dc2ac82fb0ce23a8442e885b10ca1fd441d8e95224e35ec17d8bcf183631141e18e930e0a424427b4a1d824a3132443c7050dca133c27384e509ee3abc1df8c868aeb1394372412580260bec79f8095024a15d44438a55143a0d244924a5594aa1634269855305f628b43388a719d4221743fa8a7094ab281c1a4890e910f0bec2c585a516362e3c2ac8a2110f219c45408ea10866216c4328e95103a3cdc2e5837f0966432423e84810c1e05541904575802602542ba8c0505f63cfc5d2855317b20f0c84d8a2d0ff619c4886457585f63cfc04a8b1b0aea15645e18a21086e19c452a4575812a2c6c5c74125824a15d462d477b8e0a3ac43724575812a2ee460b854d80260bec79f854d15b215d4219877b0c1e3baa3bdc5a50b16321c23e8f090966046c2e5911d09f515d62c58a4f0ef504960098095004a316c92782fb012a04945e28b91086e2a04443811b026215d2092d24f177204945f5487985f621e40988e930c22184c1e88eae96371694269859305f6153c56f880910fe13ec79b811b06fe432256fc7f714e12b662a6859305f621e408d84fb10121fdc84d83bf1d261842540c661182e156452acea110be476244cc89917d115d62d28437097646742ba853b0ab229546084a71949e13e252ac5e30e0a1b942728a5494d70bec52ccf091dd529561eb8eaf0c291ea62a687a91e19293e06a831e9493225c27d4899878612ec2a68f2b2135221e73b8886912f20348e548879e123c1c4f886148ff316645ec40278ff2009c58b46878b2a164c56c4027912e02540098135004e1fe48858e770d0e167c44c871715d6153c09a8e7715c2221c440881d0b9612ec56a488796263cdc8e38c7d06fe221c5874899886a2bac44c85930a9e0614420885302b621743fb80d51d42451427f489995d6164c2a78f2e912f2c0c3fcc027012a004c09a91970d0e167c3fc8c5b23661bb421a81351cee305c2c9884110fa31a45ad8f31238e1bf41bf8c670e3a221e1b6836b0d5e3c5437186dd0cbe45f42c3481b908221f438e47f9812a004c09a86870b3e465c01387f910360de4916481b826a465c37684351cee02548a485930a9e214c79787f7030a056c06a84ff09f20efc366920d0e491fe60098135232e48a23f3c4a708b11e5606a815a8d0f04d487185848bc3167c87445df81ba38aa0e2c5e30c2900965e488868027004c013809516062b4c0e28aff249229245708ad509a60f0c25d8025213610dc3fa92550f2907166ce8013977a009c009412589a610dc2a68025878612ec27b84710fca1fe2009c09514e22f24009802506f2049454d8ab314f229bc26984370a9a0f0c892412586f246fc09284d30a9e0de438a914d0b4a44ec21b881b23ee29aa092c379233d00963768025249e21b43fd8125173e2f442a683c3097613fc6d48f6f01aa06140288160824b1bb442b8e9510da203427d8125038a15341e191c4838b2b7c5db41258dda2fa4598818f0dfa1694179856b0d0e1c72012c0250676035e06b86ad0d4a296206bcb2d0d4e293a012c33b16921bb4436881d0a9e0cec8e2802507862c8c21b914c804b2c6c76c85a5083a172a009c09514e205140e2801306f22952009cbc90dda0d4443687e70ff620345408b4f17b62e9c44c88971b9a30ec62c8bf705e60f0c37e8ead1d5210dc2398d3502da17842ef802501ae04947bd801295033ca45e486ed10da1fec19d8b2b16422d141e1909a94e337445388b3306762ffa538ca7115020de48d08a8495031bb45408c1524be2f12540c6ed23460cec92f8b3894e329c435686a5150129c65e086a714e137468cd8c0695bf10dc8944a49a1da2b7c5244d9d812a2baa5fbcbdb1b9a30ec74e8c5897df056c0af80a900d12ef66b98f15232e04c40968b818712435c38480fe9543134c2a7914b09f527c600c83d691f314ac3724887910e16542c58bba910f2ef42c78bf690f339dc78486128e6b178c6ce4701970216545c544fb89a6388a0e2c1c50d4a1a9c53a41c597ae1ab455041ad8bd2072c30b40278e023c6c01381ad1b92138c7e385b50b0e11246e8838b011d06b60d68701232e009c04a84fb0cc219dc0e28735077e0f446e8837f0732056c06a8879243e2c5a43cc6f110f23ca456948798e2221743fa8577213630e239ac4fb1e3639dc04a86171e12090c37186dd22c61cd4790839d0112023493185bd0ace3c0429b473587160e3404784431e4507160e28c1689f739dc308861307a2458c78441c58cc219dc43c8aea835b1c0473b8027012a)) (q (ReplayFast.packedGroup 6 0x48a409241f58bde07d432d483f84da2fda419d2010035049609280951605202e09a836a824b049404a8809169a0d044a64799879e1432092c095024a2c122b5c3d9052700640ee4125a4ba015a04ac1250526162c04a856b0aba1e642d288d50de21ba435581bf06f23e6c429886d06fe2094406836b023615cc368870f0c011e66092856b0aba0254149858b0dfa1ddc8d288c48eef15642a18a668e331b542b946fd8dd21bf233ac0d50ce915ae04a8293024a15ac55885a50b161ba4355837906763b647ce886d0cc60dfc4068c2b16ad15ae04a8293024a15ac21c833b234a296a367c8cd0682294221cc5a50d46162c37483790d9e0614797418f8b161a8c2d286f10bb21ba40a281bf06f247d4420818f24be3e7479788190872059c2e580a3031a12fc3f887768d9f169437886a30b161ba40df837910821c640c78f9d10fa1e641bf871d073a1a24367456b97fa15ac888922c8ad71a8c2ec86f10dd206fc1bc91f5031e0d1c2b5890a900b217442d88071d2a44e42b94095824a025440291a524ad20165fe911124ad1d1e1a088ea8dfb1c3c8d842938526469437e829304da1e5c09246fd8526469404a829304da238c092834115750bce35185d9037e47d419d8b1e8527049404a801305e62fdc5ce8aff05261e5c6b98f1524861c1c37e8a97188606fc2eb86631f7e3a8c30046fd8de2201441081bf150e448c54a42f3824a025437486fd05e62bfc3cb8d731e2a490c383874717f62ef454b8c430d56462a3a3c2f30de2202c54387471529202e35181bf104220163318c448e8f1ac43318e968dfb02545fe813506d604d41b446f58b262baa1b4c39914350bce2a1854f17d9049604a8057024a0bcc26d858b1b3a1ba42d28b1706d2046c55a81bf06f2214c436880d0dea3a621b4cd9d0dd20dac1b78ae506fe094c37787050e423e6c43e837910762acc55786b116590bce092858b0ad2015c6ce80950dd20bcc6b991971e2a046c92186db0e0e16941b486fd101a46d474c81bf06f21b4436a91e88dfb220443683791566471c55743698b4a2c5457b8b11112e3f62179c1250b16015c6ce80950dd20da408d8b170e8e30c45a18a8f0bb20bcc37e81bf06f2214c5e88ea886d316942c58d9d0dd20dac1bf8e5310fa21fc4208b1706f22acc52e8a8f0bb2135c1b447478b1615a46ce84d716891bd636891f08ceb0efc2874125812a04941368b01249a46945a5426d826a3c24783836f1e2a09b2092c05717ee313204ad25d00ae049404a45e18d4620821e5c6f50dee2cfa149c5430aba24c2092ca55163620245a483411285025602b88090249015e0098c63182e367404a805718b22a94582829306f20c045a786fd05e2176437483cb1ce2373475443cb8dc604d42c384331aea2fe45ed429380ae2a9404a8b0506f231642ec8d9d182e1ba41498e711b9a210442b885310fa20e41b48d7b169e488c62a4293954a06fc1bc8c591b3a1ba409a919706d60dbc7848f07169e0dfc78a82f30dfa0a4c13687a51845015e02b8ab486d30bcc37e884484db04d41b781b900320dac1c68dc909c616cc2c3826d1e361162147c0d5244e351a02bcc17012a0a3c18082f10b2636743748b1706f206fc38c87ad063203741b4895b037e1ba42c9837910aa209c38c87ad063213c40a285d9149e3aa437e86f91696015c0c7868917750da60df83790dd204d459c825306da23f41bf8292851f305c2c980951b3a1ba42f0828f162a312c1bc85a51082215c43e880509f6046c8cb836b16b20dfc798428f9b3a164c37481450bb20a3c6b982531e2a0da41bc884110ae384443e88391af6015a1b4d197023635cc1298593160213ec405883f0d1a46548d3428f8bb236742c986e9028a2c5c1bc81bf10821c6442b88551c2221f43d688051072209c6bd805704a60da45a582f30dfa46e418c4057837e1ba42c9837910aa209c6e283cb078e1c643cc91b121b60a3c04b80570e8e20cc11786748d9f0b5414745e18b2636743748135232e0dac1bf85e1162a2d640df82928bc304d41b7825306d60dfc2c98d9d0dd22c5c1bc8841167231bc43e86cf086617843904e118b261ba492f8a4f037e2c0269fc3fb0cbd025604a8c5a90130bec5fe8d3e812b305c17d85931c223bac784811b09f620243fb809512b938464438c4c9ba313946cf4d9d8d561a8c5594d7990fe3f02149c1350dfa0bcc1bc82931f36094c2cf90e49a7f0e249018709222134d67ae868c989346948cd4bc9814a0ac47aa4b458dd22f242ec8ab318960de45a24bc997920de48da8c4914b92f26429886d179220347ec8b4a98932f24404479582361e52527c6e9149d20863888ea31c891e962ec86e909a21cbc41087a51b8a13d418c4c1b95f20de45484bfd802a48525fcc44922c52fde26e8ad897a3133c8f34bc985e61c0c4224a9395f60de45494bc19a7e1c825decafd06f22a5a2b5c58b10ae2014420887d0df63f047ec856b06fe046c89a43698b4a162c1b4836f06fe046c7cd86cd1d312eee2d286eb10822eec43e8d78977716942c5884110ae21f440288390e4613ec346837f23252e7690986a70d462aa25a2ceab1fb12ce60df829294f7164c53d4b338b2626c2543c5a5150d2cc62d285a712612cb62ec868c95cb38447834ad9826a1e342c3922f08f52a067738fae94e3) (q (ReplayFast.packedGroup 6 0x161a52ec58314af04cc00d405780ae474c5ff4a55811e16d62da812f0b05293e58e8b210a9e2c9a498ceaf11ee24c2524c707148f239c3724951875623da49ed23f23ad24ce06786e49263039418f49279ce6339473f490f8e122142485ce4d0c2523f6072801a91ef0bf417f801a91cf0c0c47346b78d6e1112473c3050035236616782048aaf155c484855d1715155e2ab854f121d21e62ca84bb0ba515562d38c1c888b15542228879180d10c625d843089cf1c2427383050dc9135e26b85af1e69221e748801b01ce1422391c7231bde311c2d28c54909f018c24048459ed21c2441fc6e3066d20f68fc8b3c9043010c1244817966224ec2d78932832b00bc0ca480987ae03c417c87bc8fff04bc2c347ab996e08cc117821f1939031e06380c90dc91e9618283368f2f28345d8866917711c0e02e815c871713ac2c1436d84d6179434f869b09521bf41c5836d025a023c17182a302a60e721c5c38b1af91bf602e82eb05451b3e1bc92248d6f1adc2a9855711911ade532855f11991a2e38286568c9b193435b45b3823a14da2d0c5d91f3d10e637c8c2e87972abc0df8b1086130eac20042f38086093a147c66518cd0a16335866d141909b66d5831c812b0f2404a418f86f206fc3d24125956a06fc58b4095878e2e2202bc4d309ae2fd2009c057012a004c627409580ae004c04a818f0b16164c61f81251811063e0098057012a063c584895118c1063e930818e824b004c02b809518c2137409a90d90b0e129c09280eb16120a1441f418f8026015c04a826d031e46945a8418f8026015c04a8c6118120a3c0098057012a3184443818e84db004c02b809518c230243738aa7184a169c136830105e630fc58d8b0906f22e7441042f384da0bc609a919684db004c02b809518c230245a8826d051f30fc58d818e84db025402b801316a2318456c86e314aa063e19d8b08812b004c0c7830105f602520c7c18f0712391c0c78bfd2221063e0c78013012b025402b826c831f497402b8013031e164c605418f851e469404a80570026063c136c26d11ee2afa136c33b11cd063e147826d012a015c00982f105e6004c147826d00ae063c04a428f812a015c009828f061220246b98f15173a30648cb92430e0e046c37383cb087216844108c268b430de45508a7e88732ba45248b0687972a4c61e884123990c260098057012a0c241e586a72352291a1e5c05700260a3c04a830918321b9c21c83cb161510e65a3833b15f50f2e19d8a5716820de44104309851e004c02b809505e2063c179c3411636249a147c01300ae0254179813515b20dac8cb84cf06fe2e74443828f06120de453f8a8b227635e2184cf9d0676169c5a0428f8de21b9c5748af30b4e34ac1478f9a85e7307c2a18bf085e32cdc58d8b46831f2d1c1a0893c812b015c0098c6280af063c04a805718b5025602b8095060248a20c7c057012a0bec5814057812a015c0c78285031e015c04a830116b20ce44ad4285860248420c7c09505f62c4c02bc09506020bc43718057031e16cc14283cb24590a162d98057012a0c0436785b3031e015c04a8301245a1ba419d8a7b23621c3421c82f2831f063c02b809506020bc43718285061204d42c384331b92167c91685d90d4606fc1bc91e7107a21fc2d043098dc6372409a85870866167c17d92670d163a84335830906822372184c30105f62b02142c095031e37242cf805706020a1418486cf8a9e4522184c1350dc6161c219830105f60c2450d81850e061bf42e685930d9d1c0e35186e906f23cbc2c99148850b025417d8a4b012a015c17d8ad1012a0bec02b81350dc6161c21986f50dd245b4142468b90ba1a2c42d46fd9032205c345c83b1d2a168631291eb1e6d0f2e2ec86a30b42162c3cb418f8b6602543718ad900ae0c0491686e90796162c0c743cb87960bca2d9c09500ae0c0417d92568b431ba4905418fa3620d1c387818e80af16cc2d08057012a0c0417886e3156a176435186e9108916ce04a82fb162d16862d08057012a0bec18483070dc20bc437190d9026a161c2d9812501aa2c5c219859f0d461a2c8b9801b0a72112453786fd14f11a2e219859f0bb21a8c37481bf06f2479c18c883d10a61eac3458595104e1abc7228dc50cc20efc283851d2302006c224919d17c91bf62ca83c5097632222d0c5d9012a0c0417886e30dd22b6437e8a5d151e2a6c38185a109ae213c3ff8f1911b11bf6374809505e20bec18085d900ae1b8c56c86fd0d4621160df837923ce214c2c5915c8dfb2b0c57b87031602168426b884f0ffe3c6447641258a1a057c23c90ee812b02540928c568d1b163c5eb4125824a469447e80951089049647e85d9012a1bf441f8013173a04949148d7304a63c5492186ef0e0e1a345448a91153e16bc3588d350e391a360098b9d11fa049404a92291ae63c54921870704a606fc2ec912f0d1a20f44128ddb1c8923f604a8c5a918b1c1437288978bda42c2410c4d710da45ac406837f226e15ca37ec09518ae225c4108057024a02545f98c4911fa163437e88c491fb46948e04897904209b429d4821912e015c0928095104123168d291c290431bc42ec86a30dd220844628c390b1a134c8e448c586161c5c18683131836134c76e48218d461bc453e81bf104219ac5c5489780ae025409a9197108b) (ReplayFast.packedGroup 6 0x82610486c104a111be29a86e488d711ac237897501ba25c2237c0d901b62902235c8cd113a037c461446388c635842358cfc88c711bc2318cfaa25f0abc6bc5009813e40243b740938916172420784c080b3024c02c47eb88c61dbc34487eb0fb610f2726c32510b11dbe2318e4c8ae3134c3b78570a25b034409d512b8826101c664512589b6478a0a7c1d71bb1053606f814e829305340a4498b8dd2262a891c6dd0dc2195288ec1fb049d396e33084191cb5433636e90cc995733b42fd8cf69937326c3448caaa12b0f5484a87c6a237005c2748f298b0e3ca42c05117a3e630ba4e3c9b70b26271a61bc01b0272491a5e6c3cf0892120a346cbcd0d1a30da888c26b21420a94055c0ab00cd443e2f481cf0f8d443632f874b0d31442e2e38169032544068808aeca20b0d0448a51038cbe19e2880c3c915c543f60cf821303d543d61898315235e214a876c26b1ae543ae6c4924301c543a639b80369c4f175c7134a818d462a02600cc0d220a31425d0c55318012e365d09105171930062ac8c00931f26dc06e898ea1cb03f400a820aa1c703744ae4f19814a3c6286ec2e9054d3f7632f8fdd06521b927eec2cd1fb9436e063801aa1b30cdc0bf89331f6e03fa865c4dd0a1242d62c390b50b01332e6659100a193076464950bd83aa184a858c0af033542661ea850696cb2d9400d5091895e129c0d34ee1813a08c4770508f855e12e2846cf49044a3fca3e4c5a518f90f361d1843d0f920f32792d05109a23c92817c4af1f39400606280c90b053f8619382b903d920fe36d883e83eb1c140fa8e4700353f6e16682029fb312648754fbf859609e27dac49f08053ebe0fd824a9f570f1484e4fa184763c8a0a4ccff1a7a05246a0466d8cde19b45188663146519b6334866d18b919be51b8bb90cde318a7a4c0211e913e7e118803e9f3b0b443624f9b818e03b27c8c1b704e1357e6b584131abd3dbe2538fea991305946444f5d882e10646b74f538c7e08127a5c7a105ad3d2611280369e730dfc87e4f35819e0412148c49d05213cae17b835e9e5305f409d4f23865e0e72683c04d0096341a790cfad201d3c661588f5318753c366798ced1f4633c2778c04d05563b9e13e8f549dc30aac16e4edd83620b1c1014a9f81962a7a756c08300853aae25283b308093aa611d8044906f1884807878b106e19ca751c5a307da3a76005801110e9172e24d848f0b9537662f18dd89d273ef41244e7f8186040273bc2cf0411394e7f9803a9c9b122425f4e478bda0fe432d44f989a214fc88784f89c8b1ba439286cb22f1390e0758ee49c4b1b7c2c1858707761f9a711c2f9066d349e7218e211a4e3c5c1408e089c373a442834e119dae0e726ffc391073937be17390a09bb319dc3094dcd83ae0a226e4c4550b0129663748a589b7f491c065801a8a6f0ab486544fd946a1a9450c431790461fd44208607062e13f21f4c3e9093e14da6cec171016e3e1a6bec171027535ee05284be9af300ac8004d758c8a16ea6a7c2371e91351e0598183205d34ee163808e9a6b12441d283ea837309d413881b90d3134ae06590989a3f1a5487a4d198bca1a6a689c09d0075339615c8386996f10cc34c4c9d85ea0dcc1af4c89813606347d5803898df10347304c618c1e19e262ac59f0a3d31262cd84fe988b1abc7a2472f85ea1cba621d0950c2d30fe16581b7203930f677281de98770ac484749bb80c6120a4d7c9bb135d30be3518fae98571bb48b24c25818643c260fc0191bb1307614b8d4e84b309647784c1b864e42f260cc2af0ea61e847ed4c098c56382c7c881ec97fb107c011803897f31e1c39e8037000a07a25fbc6e91dc12fc62e58d3b0e412fb617582e3011d2f6e2c7885297af3c2c0774bd183a60c725dec2ff063d2eee05b8fba9717074c77549e5854e0a941718278916f22dc1a3834913c922de46f8345116d2e262d28f309707017488b4b718112022c362440b9ffa331c2058ce28f53164c3d44b6591ce243a5b1c70703f648ca053c0a700d12d6692491fa96af179c5a8c3d30c212d3e769816096970eac3084b498c32184c2f383d6968f07cc0dd44398de210e25a2c64f0dc92d0e2c08587021a05f404747018e02164c2cc8b82907b1c1c32d44ed89da20f2523c7071d22291a5a0c5e9039e184a59fd14f04f12cf60b881429673058459bc15d018a03c22aad1fd0aaa30ea598ca5d00352cb660886b118292c86291806e963f006c0989246963b13941de45758e1215d258ac5a70f092c2647e8160960f0be46cf4afb8b3e1c82579d24115492ba61e984df0a192b965728b710b1e2d92572c58b0b2a2d8a428c70510a12b6656c8c070b2a2f1256cc5930b322f6a568c4bb0b263e82146d15f04e10a1e1468dff1a3e0a1c6e1428d95a209f41468d1895a3344c1408dbe9587239c5584abf8bce0f44308438b82660e2a55dc2bf04e92ac62718fb48d171a2c9374aa7857e0b1434d4aa1857e09c23bdc0830ef52a7e0bc80fe952f05e406580fc952b05ec0a14a6186f20dcc5304a9386e64232547c2c904f12a2e344825c950f03ac28686e3063d299e19b8a4f82fe03fa276c4ed0ab2293a2a6ca67121e153221cc6fb087129fe166820488f711ec2c34a7d85f23e6253dc44908f9299e17c8fb48817102c6674a5d89d604cc52e8a658fce)))) (q (q (ReplayFast.packedGroup 6 0x18ac43d8d04a0833d4c24483a51f2a0fb430d80a3005e013c40f879b210633b476580851e0e41046775083805e013c24482d5074a3e541f6861b030a088c78c8d0510f60e722d4c04f0822340c05f8cf31ea637f467580a3091600bc0b487531ebe400c2d44f5385520aac15682b119e233bc68281b1047e3d4a2d4cdfd19d605a402784111a0602fc67980a30916011c782820d047e16a46768cef1a0a067c60d902d212633d2801c08700853f9e1f686271a053dbe6fe802f19e60294112802100761cdc3e58f791ede33bc156819f1072079c6828325095e12a46808cfb1c0634d40b685111b1233a27b7cdfd19e60294112802100761d043f8873f0f421cdc3e584871ede186c7c18d05095233ec0278d350a22439454f832f19d233d40b5912e9f0733cc11280a505623e0470f82d904fa33c27b7c487014a401467d84a91a0a020604084c09e4300842644d8b835233b402289d9803206d40d98d8b036206f404380af016602c4679829f036233c413e8cff19fa33ac2e4801907fe1914681822713b1362e28c8d8b07f93c1e0d4823704093be604f803a9ddf0e5467a4e25814a13026fec413106f3b4c63945a9906e3c84639408188261264425900507e2003c67d85a9010234023cec3a510c21f747ca8d8d08321e726c3c02d0eaa21d43ef8011088135ee0269082831b04445fc8773031a0514695832719ea35ec026804b19e233a40658dfc9af7207c43a8737000a42a2695c1ed10e63de400090e8841f086c10782191a0633b46398b850e7633f25e4c79f18752e160708d0310723c1463948439dee07b241cc0a5057608643f3c4131fb10a4623b82908fcb02840b480088afb1f9467887330f161f0c35c86830d1233ec2be8f008fcb12ac0c182c91b4e0d9c057857b0a62038c6c483331fa23e422bcc0710c42086c399878b0f861f94341868919f615e478047e584360ab46ac848f093633f468087e5000a068c67882c91a8e3bbc63947e58c42086c1568b8503d10026310821b055a1a3c026804b001233c46748ef903d20d9c164827b0f1609d43e187d98d061ae2347c2ad005a21d43a98f55033a068c409827b19e21ae46bf8f170d060d8c78345798436058c03e8579096608446de8ceb02ca05a43ec42118766129431086af04360ab46d38cf10e661e2c7bc87c30e6e1ae4341917d08ee33dc0f1821118e515e6310807d02c60ab467e80e119f212941d9868f0fc233d42bc8da719e21ccc3c587f10f8635ec35c84610d0611623f0c16f02d61f66680857d19d11a3e1d984a51d86117c2308683097e356440987ee8af333f40708cf90766188403e8163055a1a3c674816d1a0214c42bc8eab02060c9452481ed0bd61e2c71287f108c235ea347c62100fa15f4680816919d6032c0cc8dfd19e21ccc3c587f10b5b16b426043a7809e12243e7427f830a059467481611a550206245827f10861f647ca87e907da35ec1cf8011074211840408cf684ff058c158848b0d721a0c13f83ed1f2a1fb46bd84610fce429c00b8ce902d633d419780fc84ff0e7c76f857d19d205ac0b28cf5073233aa040c4a701c2340c158848b1ede1f9c2be868319d202040b5816519da33d4675827f19de18ac1078d8684ff058c0708d03014a0b34197808f015e31cc1168f211f463b74678400f874a33ec1d08cf7001e001c005839f01c2340c15880a5091600bc3aa87510ea6400c3f887c31ef63f9c23084c104fe1ae430d862b19de0e9c6808f6f214e15a46748081025633b41a88d9719e23a9470f827b041a2f221d3c0a5056221a438d8ceb19ea3b4c1668c731c1e35e41128cec84ff16541d283a1074e002c052848b005e31b435284730fc21f9441c88550d1e09fc7c140e181c208bc61d5071846e3dca070c61f08220ac4052848b0f3e1e6c3d18f950fb21fc46c683f101c235ec260839f074a169c341846119f61f9c6804f8199e60ac410680a508263c846818f8120c71f4c39f8d8d000e00ea790c2b1014a08342098fd919de08e467680211ddf41cc01d483785620834052823f048a33bc676862b170a403a407c17f0206148467f840f082e33f43ceceb718e51a2e0d1868b19f2085c806468b83460aec7658ced041e09f40f4878f0c360c9468e8cfb0d1209747c2879d1ac233f475c801720c6415c67542119a0a3acc2988d01042218de38d8cf48423341475985311a02126c2928cff1d72186c2968511093e02cc0bf8da719e20adc31b85690d16191439d8eed19de33b419580cd0346418c67581690b8a16c41089071101d1a2e682817f0166127c6d38cf1056e3acc2988d010936149467f8eb90c3614b47778d03011e0b341618cef0d1633cc0d185eb043607a43c587c30d721a2467d8e0722fa032c23b8f3319ee33b46558421106d18de682817f0166127c6d38cf1056e3acc2988d0109363ae430d86371a06023c16682c319de1a2c67981a30bd6086c22f81e919f61e2c34487c31ab118de682817f0166127c6d38cf1056e3acc2988d0109363ae430d86450e7618dc6778ced1b4633ec34486b904223c8442151358a6218ee38d8d008c6b18ec31a4fd180ba058279ecf3d198e104c72f4f3d880e103466e4723888a155e2ab91470abe1564492471f81de3b92297c71f0de21c8a28cc5230a321b92294c5290a5e3cf26b0c0a51fa1) (ReplayFast.packedGroup 6 0x34741d58cfb19ee013c011821d1af1442e12d8cef1e930ae48d1417384b633bc0bf8cf505723a6c67e817319d6028c7568c730826122c815862b1e923412815c21d20513d260458089225d1d36203874c8d83125c67c849b0926341467d83b32159030614b80c088cb06dc13c425ba216096c0c2846518e608ec36044658222096c2328cf3047631cc0c08f491a021cf43b9817319d6431467e8e9b8116020c265446588ca37ce050809d106f20dc675446588ca1e7c7d48f4918e63b4c16a86c182fe0e72232c2d51be6096c2328e9b0d8233e48158ced04a219147468ffb19e140ae0d48daf218e3412360ce9b18e63d247d4802b1be6096c2328163011205fc67a82af05ae44e411c86c11a06186c0c08d01092e3e5c005902aa2730b546f9825b19da094413e8cf11d1a060431f9059a32a340274dd1a71be6096c23280891da608dc6758ced218e34148d48cf103623a6c67c802f02fe33d482c827b04e61a5467d804f092244e28d3c7370f363d248d38c72a3530aac13e9056a34f119412d823b19e63b4c6758867234705fc67a50c785620b727a4c25b218e340c11e823919e633b404e8f48a18f096c23290c719e608d467680212152442a863c08b013a078c7cf8cf7085a106467f8cf91fe314947f84df384b637cc11a81731bfd423667b8ebf19f137ce863825b19da4234679823d1a0631cc010832508ca05cc67590a90e7a03ec3d88efb1be542368638c7300420c942328163013a00dc39b87b902fe33d4816c09d055e42341c3827b04fa40b2863c25b1da608ec6ff502d99e20d447524df38aca33fa12dc25b205a31ca12dc17319d604448d1817319d6026c0bc8ce902fe33d42328083011200dc39b873d0e7e3ecc3b987a1234e080c76e819d035233c467690c704b637cc67951a782e633ac0c08d0108ca058c07d88b90b4e064a8d1c0890042008c6768cf7035208141018707065a03dc84151a18c8a0812232c20d01060114232519f845e33ca816c083008911960448c73233e340c8168e0f08c940b68cf8d030c7e34140bf81812059467e1198c72a21705cc67550e5822233aa816c63b19e9356650f839c8f870a5c1774579921e0ff2108c08f1b4e0aa416682c319e233bc679804d034640f40f4809d205a1e2c2bc87c30856356467e8689042233ea2d6c2bb0442121c255849f094a340467e8cfb0856027c2d683a6a19f12b42024ea982fe0412311c62319ea433c6788073055202e480990350946127467c8d0519f6187c7548c73065e3b747e2820d1e4233b2311c2af057a188a867c2ab056e188e6798d050172128c809461d8832088431390ce897f287c232c22919d90d5e05a903886a7122c010842b1df21d043f887370f96027c1a98d050c3e130425a900519f6129c2d38d0086a7022c245802108563be43a087f10e6e1f1481f87cb013e0b0425484af19f634041d290051a6a144c30d86230c3a144425f846518da03fc8728a9f017a0cbc6748fd719ea05ac2b6835306ae049c810843aa18b027c88544d5841a0b3c259823f047a08e431f8c7319e613546768021218a33e42098ef90e7a1dcc8ce808b1ede12bc6758d0122170444885519d859e1b1a862c0210c7e12cc25685bb233a33dc341841f1df21cdc7d987c51b2e33c48628cfb08c612241d1843ca33b0b3c25686c2a33708ec11f8cf301c2340a8ccc4111c493aa60588ea8a32b1c6c6825193847e01128c5c42523030ffc1d58cf6a2f702fc679503d8c4e188467c903d1a0945be1068219008a31ca8b5cecf1a01459614f827d044a275a8afc4cb19f9452e0b38673865e33d216cc04d0ca233e4017863f1a0602440438083010a19cc63980b3015e44ec67e8ceb19e6122c155827d044e3d5416c81690f4634043f89093012633fa339c65119f218fc681809100421064115803b0e6e1cfc33987a119e63fee1558ffa8ce702e467e86730916123c67c86511a0919ce05a8ceb017233f404880830042186c026867319f212d42888835056a0adc67a8d050c92193c6c4c32f020a32ae0668932906b00ac40f816502ce33a467a832f1b1119ce05a8ceb017233f40488087004200ac02686510c8a341468182b70856207c77c81692296186c0de87370e7e3de441a81a119de1914681822b085619cc7f88caa83430684159821303d13d967b2803aa2bb1224245848d19f633e468085291d55453e2888104832305b40b48ce9032233aa8a6ccff022e1c3c460514b8a6234028a4c1830d2a451e2c385c0a28b1a0c13c513b8162023a89cc167055e207a815c41904660fb4815803e9edb059c02682b50ea23db43df814511e60e1c674835102753fd634a8ff4a26f013415a8f96a03f0ab41598cf3203e33c2695cd2b225f186c36350e9894616fa853c22d046633cc84f8d02a1071ef400d50719e9200dc67681a90046006c3de8cf690f7045c84142db805e122402780a310f6101c20785a919ee33fc68080bf19e63d4c849881f0f360b7416d8217044609ec6778ced0c1e41c2849c16302ca33a429080cb01fd21ee051802f0912013c05f8cf31ea621ec3f68f9702d205946808ce90196024c841cfe519fd41061978cee9d8f060407f487b8912028c017804f1ea621ec68081691d8d21ee24483a51f2a0fb430d8d350a2241040b3816519ea33a46c4832f19de)) (q (ReplayFast.packedGroup 6 0x5c32590cf080a3414255863a80ff033c0668015041601fc67c81b58c96194c372407f819e033400a820b00f2341430d8203019633a403b83e1036a15e463985a900fe05b468084a7094233ec67e82b51f0116a624c80bd002a027c04e8cfd19e61274250823d19f6340468183a50ada10641f6879d0f9a33c47bb87db1fae0ade2208351228901fe03c857918e6341424c802f041a186c025807f056d15e66828499005e0f84106804b1da61cc46758cf302ca02843a982e98f42431a0dac0cf019a005410580791a0a080c0b9808f036a31cc8cd80b319f906d60b9808f0122033c0668015041601e46828499005e080c106861b019633a4025807700fe06d415bc72d1efa10640108d03047233b20dac173011e05b40b28d0119d636f46f58f8080ff01e468284990c36012c0b981030e0a1b9431c8d0308321cb40b68d010a4206d203bc015055201dc03f8d05056e082c06682e8856f01fc6828077060a0adc174c0cf00f10ade03f8d0500ee0aa400a8205056e33cc1578672856f05cc50f823b047a33b46398d031c02188c67e42b599f2082c1018fc50c360834398823d19da31cc7908d0280ff0ac467982bd19ea1abc03f8cf900ee0aa400a8173056a082c1018fc5041a1cc411e8ced18e6340c3118cfd05da0d4c7d842b5857a33d4197807680ff01fc03b82b519f60ba415b8d0485d3005c00a8daf0ca21a4418285a8856f0aa40b982b519f612940478077002a0ac467982b705da080a15bc2b519f6129403f82b719e21a5c00b83050af10ad603b82e90ce60c1403f8077002e0af415a8d0519e2194434985a9921e433a174c43300fe01dc1548015041636bc0d3407f80ee0aa405e801502e601fc68282bd056e0ac467a8cf119e643ec78a836706a20a5c6748ced0b52080c106823d05d208ec681808f18e6188c0108cfd08560d4c77c8cf90e6e12ac252903f1a023f5c67d45a980ee01fc68282b719e243ec15e838919e901fe00a8077055201fc10580cb019e0cd41978cf5187e3daa16cc4130b5231ca069c30501960cbc1b5407f85b212b467c84a919f60e942578d01094633f403b807f017a005c30d863f1a0610441f687cd1eee1b241a891631fae01e40698ce88d9301dc154801504f233c415a8ff719e90b6603b82a9002a05cc04786c904f233c415582b519e633d436182d919da0cbc7e246c9855201dc00b9163019e1b2403cc649168901de1548cef0576341403b86c519de0acc67882b919ea01e41b3801700ee0aec682801502e61a4c3958d010ec614cc7934763a29213ac2e0472b99de0acc67882bb1a0a1a5467d8683057233d403c836719d20d441568cf300ee1df46758ba319fa01fc03d80bd002e171c2b68fd70ed21f7c40a84410b620e94288923119f101e667782ad19e605cc1548077057233d404782b319e200541758f1680ef33bc1598cf1057233d415d8d05055200540b98077072609e41828693066624ca03bc2bb1a0a12a467d84ad19f20e942578d01174633f41598cf1055a33cc15c8cf500fe01e403b80bd002e0d448b1836719d215b47eb87630ed23e543ef84410d064214676819f0e56008463980bf0b523f9a5d1c2bb1a0a05cc251901e8a5314442e185c719fe33ac2928ed319f231cc2098d348a3312a43488e06836b045c67f41b3a21614a468081b3036a146467f81b100320ffc6828cf1010e129467d86a10d122e8c8c98c729747170c2148ba2a217006420045ad8c420aec11081e90f161fc42d6509f802a41e60b980fca0830c0c8f69200a02f00b48204ff1891e126467e8fbba06a33e2700c20d02e608f46818e0105da404a7b5c2b519e13806256835319f100ce0d1804d013e087419380330f1e33a47d68e011a02032c7f2887b20f233fa060c2bf0181344e10c8d129e93186c3158cef047a387a726c4ad02e62a2e162913a8127027c6778cf9033e40343c587f11da6024c675474f858a3eea01cc09b022600e2398c2470476196225fc499005e0adc02684bf02de15ee1c28cf4897f104c04f8499005e0adc026881f0e6e15ec398862b19de287c6768021097e00ea398c04d056e12642bd802f013e1d4c7af87550faa104c0b9872d07e2144425f8cef1c9a040a2bdc02f013e1d543ea841302e6186c39683f1041a144407f8103060a033c114873519da3b943a74385813e0e5467581691ed6431212fc2c1047a0bbc13d86af213e0f84253825d19f640143e68f850fb62a2c3218f4919e20adc34488610e62097c1a88385024633d4674857b1fb93d262538cfb200a1f543a08413013e0a5c6768021202d2a2e70f82050f2333c40ce82b71515097604f81730c363d2463984131fe233bc160823d143e387c047820505de33b467884af094e067413d80211a0a33ec15b868904ba1e447d49017845200ea7f8c1730c56341425782c5011d3d260b98ed319d60b6c67d84a7202644ec67782c50c563412773c04d1dcd20de0598ece84b705cc15482b1227633ca10ac215043633b47668cf282e744bc12d8e9b19fa05cc67c808b0852107c67f8ff119ed096e74d8cfd04b612340c08d0084b744bc12d804b02f233a212dc25b19de3d2474d8cfd013e442c12d8cef02c6405a04fc09f014620da885d10b225f3ab4639427383560a5c139510b8c3605cc67c825b19de058c045910b07fe) (q (ReplayFast.packedGroup 6 0x3dec680832500220fcc2d7902502550a2e0488ed31b7a37f47ec8c72830f0564682849502e60284047809100fe33d40208cef005a032c674804b00ee02f41458cf9030e03e429883931a020d440b68f751fad061e1458cf902b2341424a8433024e05cc050808f012201fc67a804119de032c67480cf00ee02f400b84050c36061c8a38d0085170564682804119de18ac145415981421b1c0b980cb019a033c03f8cf5056a056467d861b07ba0a2c67c41598d221a540ac86e4856b0284362428b824e05cc050808f012201fc67a804119de032c6748077017a12440c38d01038205946758ed31b7a37f48148c728383012c4398ea3064a203a0c3c02d009605b44398751064a3dec1c983511fad049e050804119de033c06680170b52340c0938eed19f1049e0b980a1008233bc0c38d05041e33cc89d8126830f033406780a1008233bc2d48d030c6a1b1a0acc333215d0286050820d008233bc0438045024f087463940a1808233bc05081c119e2121c01680cb19d2012c0678077024e33e425584a5095a34042c48cfb1a0a05b42b686890ea61d5415b8f5f0fbe289c3c7828b18f22bf419d8c4a824f056467e804119de02840e08cf10346121c01680cb19d2012c03b80bd18da061c68284af0952340467d816d0ada0b641d287511f2e1d5443a8f7b1f2a1f7c314862d1fae049c69a844108760d541ad85130d0a40820c3c1a3090e032c6748077201a18ac3c58d7b0faa05b41d18d01074a129c67d4159814207046788487010e01fc67a804119de032c6748077093e40442508cf91a0a3404315816d1af5028603f8cf50082032c067809f056a33f4250849d0b120284639809d013633cc1ca8cea814333a404f8cfd093a33ec2508d010ada127c6828ed319d605640508cf3030e02fc32c41879da633ac677809f19fa127c67c862b137a061c49f41c1890e010467780cb19d201dc0e0816d02ca340467584af095612847698d0519f233f4639862b1bfa40aa0e0c48700fe33d40208cef005a032c674804b00ee1d443a98f970eaa3dec7af8f950fbe07046828519094a127467c8cfd0c560e8c008900d041e0e5c67943a3810e212c1d14519819633a40258077090e0104677802d0ea23dec3aa87df038234147cb8f95010e02f400a8cfb056e09e41a88fd71a0212ac2508cf919fa18ac80283a3808631ca15bccfb1a0a121c0258077005a1d543ef875310261a0c3dd828b0ada34042558cf90c561ae2145c487002e110421f83a308c20f6467b41c1890e02f400a84ad095e12a467c8d0119f615b47eb83a5056d01fe0208cef005a032c674804b019a01dc05e801506fe05ac03f82b505163dec28c8487095a12bc254875519f2340467d87df0ada3f5c1d283590382110228cc28b1ef601fc15a80cb19d205ac1bf804119de012c06780cd00ee00540b985190c360f7431a8cf91a0616a42e08cf101a614cc34186951a0233ec24b856d1b0d17060b58077017a005c0d183591af61ccc09584910f0615a467d8f8508be1a0c13045a982e6086c1108cf3227631ca299c0d30d261a5437285870a66170228cc6c700fd11be867851908dd15e629890ce851701fc15a80cb19d205ac0208cef005a012c06780cd00ee005c3a885791a020a2c245848919f233ec29883dd1d550a2e00b80cd019e01fc0658ce902d6012c03b804119de00b415a875102e6121c04785791a021e1c1bf801519fa40c40598cf318e608641458cf9092233ec363861b0e6633c434a80d28af3125c67c828b87ba0a2a15ac1730122027c04784a319f901fe0b98d0500fe024404f85a9011d070634180d319e101fe68280cb19d205ac0208cef005a012c03b807f056a1d4c7cb8f5f1f2a0704288913519f218ac1f980112031070631d804119de00b40658ce9009601dc0b582b50ea63d7c00b81c119f218ac19390ab2186083c10e8ced19e63b3463942b58936126424a8d0119f233ec2988eaa80ff341430d82b50e0a1c1c03f8d050e36340484881730b7d01fe0658ce906fe010467780cd00ee00540698cf1064e01fa15acd05019633a40b5837f008233bc016804b019e033403b80bd002e005437285eb01a633c40d18359056a09843448cfb07c61d447bd812b0ad23b7c31d43e3802e126c24784991a020dc667e8cf90a623aca15ac04b00ee02f43c98f851ef63f7c0958499092a15a467c8f0119f5034e1b5827880ff05ac1bf802d0096094c1ac81ef06e22c647d686b31f2d01060658ce90096033c066807700fe0c9419a832f0dca33d40b582b519f200bc1f181fb00f217ac68280d321f61264678835900821d4c3e088f2808343ec67881730122027c047804119fa12746398cfb214e1a244fd43e380fe0cbc67a817307c6024404f808f19fa128c250905887c7005410282b519f200bc0658ce900fe0cbc67a816b019a033c19a86e5064a012c03b83e31a0a15e467e848b0ea61f040b58077002a23cc1c38cf106a21a4c7df4579819633a403f8325065e33d415a8cf9002a08141f18d0502e62eec251808f01723c8a1f1c20d005e05ac0258077002a05cc24c87530f821e842bc8cfd0b52023c6de80b919d633cc82b83e304f623cc1a8827119e116a667e84a10c7515e624c820d233631cc7c08413047a1cb430f8d02856b01fc1978cf5019a033c19a86e501f2) (ReplayFast.packedGroup 6 0x33f404880090a664354106823d006e340c3a0842b0fe221a408e8d008a67287c6768021016a33ac05c8cfd00560244042914b0a6608a46818037047a3ea41028e1f22ba33c489b86728a6702e467e80b519d60c9450f8ced01220024115842b007e1cf43b987b11df6431428cccff0a273f9468044c599e608c4262873d0f6219840188085022e08241928efa898b024401c8ced143e33cc08b8f9e88df021c8ce445fa296064a01cc021012200e401d8ceb044a02d46794441855a00240b98fa91f5a10ec03b43e39be613021eec417084642321d4cebf19ed0e8e2f28616832b18f42dd90ad0cf20edc30b418d86e233cc68184a3096605cc91e80851b7a02cc6758c7307ba33bc1d183e319e206340ca81691a0214848744195855a08b46f9819519ee008c83990a8832b0ab40888df3064a0ea467681ab045a00247e6801b19f60eac67c84911a5506366798ceb18e633bc156822d005604446f9800902e604740828d010a221494360816919f206340ca861b081a19fc33c8cf70c1e09221f1c37119e612cc681923d1b7a33ac0598c7309460f7467782ad045a00ac0888df3001201341f18325023a340436081691de23df40c68ced0046186c6308cf687c70dc44378cf28747128c91e80b318e60f746778cf3045a00240b98cff07c633c41d1878f08770c9407e43e3a47a02cc67f84a318e60f746778cf3045a0214363861b0c7a33e420b8537092233ec34a8d9a87bb021431f86c68747085c1568df31f5a3de43cf873705ae09f4676873b18e6045c01f8423082e33dc67c83ab21590dc6251835b8172132a1aac32f0c6d0cce0048173056f144407f42119be633cc04d839b19d507066398df319e6027c67e8091011a0b1416082bf1a0a33bc678862104421ccc3c587d5042233e40e083a5074233ec15accf7051711dc26242119be633cc1628d0503df0b0c67a800902e644d407f41b5874a12543e583ed0c5633bc30d8d350a2200bc3e28fb3009e00240b981b519e22184344856903de33cc160823d040a0674130835106b2083e0a18ce883df3ecc0b98df31b2e207c676816f1c1e340404685b8836b0e9424a87cb07da18ac677861b1a6a1444017804f1e92387c6798f811be633f440f8835036a33aa0e0c4191b1906d62598dbd0f8a1f2c004817302de34047f284a119fe34ec20b8cf11a6a21842888d66830f05cc39f87a1011e404c1678cf31a0a37cc11890c682d702e43a7412b9dde33aa081c62b041e03362d18e9d07e502f624f8cfc814317746744005800a00ea03bc2191a26001600281e6808306d41ff400980ee02f400b80cb019a033c674804b008202840048d05058a0b4416582cf19e633d46788cef1be60d64016816b020633e42bc8d0108de33ec7eb84931ee9040e02080091a0a0b1467982cf19de085c1688cf5059633c468a8041001234141678cef005a032c67482d119ea0b2c678835903460b146798df3014202340258077017a005c3c18fad1f0a3ddc7cb826102561244341810282d701040048d05059e33bc1658cf103460b146798df305a233d404680cb19d2033c06680770c360f7431a8cf91a06086c2e0876703d10026020800919e60b0c15f82c119ea33c4677816b0f06061c30d832703dd061e0b587830082002467982c119de0b0c67a82bf19e2061c67c832710b1061e020808d209505ae0658ce90082002467982c319ea0afc6788359058233bc0d180a1011a01dc05e80171f0a3ddc130812b0d061a24081c56908be33ea004c041011a033c0668017002a0024677810319f205ac0da840501f2081a0b5c10319f200246778041011a005c0fc83fe820702f40658ce90082002467782cd19ea0b1c6788359014237cc0258077020631cc01584990ea23dec0958569045a0b5478c871b19fa0e740accebb1a01040e020800919de0b34769925880130104042916f1be60284020808d019633a40258077002e0024680849b020631cc0ac8cf91a2237cc6bd8cf1059242ac67a41599be618ac8358ced170a049e75b8cfc8207028401680cb19d2012c03b8f971f2a1d4c7af8173024e33e4315900d10e6004419283f30a22040a093c0a1019633a402580770082023406780cd002e05cc0938eed0c16340c292842d19fd049e3e78d790c3601fe01191808013005c004848f09320dc2004c02d1be6028402080cb19d2012c06780cd00ee005c3a98f5f001233d405080cb19d2012c020808d002e422c67c862b215500266f9808d010a0b240048cf11a06068c345900d18e601fc67c40a18082023404280cb19d2033c066801700fa05b40b2816b1a0233ac67a8d1b1da61df41668d0518e633cc677821900fe33e441c915e80ff05cc10885311a0619042024041819633a400b80a1038233e4020816d21163402020c1730142023c0c38ceb1b7a0564682835719e6123c093809100fe33d40208cef019633a4025828b0d1d061e0ac8d0507c6061a145c1c119f2028400b8d10830f032c67481650142070467c80171a220104677802d019633a4025807702e6028404780910ea6204c3a88f7b030e33ec0ac8d05024e01fc67a80bd002e21cc192839306a204ac2b487d908bd07060ac8d05024e05cc050808f012201fc67a804119de00b40658ce9009601dc05e862b09320a2c67581650ea2070443985a310ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34140078d0302e6086c050808f0946001467e40a1801e340c10d809319f2189c0168d051da633ac16582d119e233d43998ef710cd01c60168d0500e23b4c67582cf1cee387c783914b19e233b4022804d012633e4017800f1a06024405880b319e633f4155827d044e122c7aa4093805a341403880730126045467680a119de276446c40a1801e340c0168d051c9a028467941158126003c681802d1a0a39346798073010a3c1c67780a1855a086c05087ef0f420b72050c093001e340c0168d051c9a33cc03980b319fa37cc25680a107fd024e0078d03005a34147268cf300e602cc67e8df30012186c3288cef055a086c049879f0f463eb43f881e9033a006c050c3ab076633dc67d841d0edd024e0168d051c9a33cc0078d030ca233bc10d82ad05b900b6038800f1a0600b430d862119de024c6768f07010a0112049c00f1a0600b430f8cf90c4233bc30d807100e602144ec8204805b049c0168cf9001e340c070809319e500b6016808700e500b60078d03005a467c016800f1a0605cc0589013042a33ba016c173005a33bc0508cf30162404a050c071005a33bc6c58ed319d6045468080a119ea059c41b8cfd091e01c467e888d11163c62050c0711da633ac1668d47040633f48a59017091e028208ac0711da633ac0b9849b02d21c6c67a82cd011e080c059901719fa02864468f18805b00b468086370936003c6818ed319d605cc3f28cf3058644ea016c25b1da633ac016807d02ce059467a857d19d100b612d809319e637cc16e802d00121e7c3cd8fad0ade07a467d819d0766006a049c0b100e70114038c11519e602c4049809f19fa3af4106811519e60904676823b19de05cc0078d030126027c67e816b1a0a188480787870f7e01c403980b11da60024050901b227633c41618cf5064e1e241c38ce906a2058409d40a199f2083408a8cf3048233b411d8cef02e6003c6818093013e33f40b58d050c42403c3c587d50012127467d82b71c15024e08a8cf3048233b411d8cef033e02c4106800f1a063b4c675800902e609fc89d8487012601ec5d182bb05720acc67e8d0519ea33c472683b9095e40f467c8cfb1a0210441d285c707da1f443e988111ebe07ac192914f0b6215b40504093801e340c0b9811519e609fc89d8487047633bc1068ed319d6024c682816b1c9a12bc67e8cf91a02104431381691d45024e0078d0302e60454679827f2276121c11d8cef005a0904676820d1da633ac310900f1f5a0ed47cb81691a02128484984ab19fa024c67f43b59a0633bc31086af009e226c67d84a50cb109fe08a8cf3047633bc106800f1a063b4c67582a9058a0b0c15f8d0519ea33c431081671af6123c24d827f19f904560938ed319d60ed4677800f1a06083400481730a3203f48a5832f19ea0abc43381150f4633e43f8848b23310ed60078d03041a3b4c675800902e60ab428c82db19f20b743d187f1202a33fc2138869076a340216ecdf305b90b6e156848b0822189c71287ed1f2a3eb4697400f801e049a0c9cdf3032509fe41b8d00801f088c7698ceb001e05a4680853119f20b6c13f8cfa877312a45454223801205cc07f400fa2f614647a98ed3001e33e408acceb013e00240b980ff0a4a14c467f8d01022a123444288831fd1003e7698ceb05b633ec004822319ee3f34245802f013e05cc007840f19fe3c1402380ff19da0834293851b1de206dc678400f9da633ac16d8cfb044633dc1d6848b005e14647a9809f001205cc1dc800b001e207c68287e9095212f423080ff01fa26cc56184568a333b4c67580090b8e172428c43b99da633ac16d8cfb0012088c67b8fcd033a122c0178f5302e617047ca8fad07d61444082832507723e3c67745c1813e224c7cb4223891600bc7a98ed3013e00240b9840707423c1407f80fd19da144419283eb0fa63e547af8f970446430c4448fa119dd0ee611f8009140e088c67681a91d96006c04283b92146353a16cc48b080e4122002ccf919de0014676819f0b8234148068fad17910016156802f013e121c043800902e62e1468284a9095e33ec680804f074a0b642ee8ea30ea6207c7cb86271ebe1cdc7ca8d0307d6453c19280051d9631ca2eec00902e605a46758ed3066631cc69a87d30faa3d7c3a0843b0009170615682d5095233ec2578d0105b2013c04f8487011a05cc8018c7300423dbc6bc85b982d233aa2d1cd05095e3404017809f090e06a40d88ced19e20aac77381918b1206422bcccf31be612b42528d0519f615e40d481b119da33c41138db88af3129467d84ab1a0212b46828009041608142c4857918e63b4c7d04579885615e22c4c16f0ce515e6015804f0562121c88f8dc10756006a0d9c5331a02123404f8a1f19da008408e84ad094a33ec0d98d03085608ac01d90090e8233dc3f883ab0982170c67f8525080106ce11e81b3234114ce25590231b0633fc214809f00320e7c1d583b319ee33ec2448533041a387c46c8cf10fd63412299c3ab19ee008c1d98cfb1b0633fc2149008823b05cc01b9012813704448a5809b064a00ac0048173023a33cc1608f6d1fe214cc6828cfd0a6e25042458489091a33fc67c8cfb1a02194428e8eaa8a6f08cc1148d0319da18fc50f4533817205cc2439012823b0b5479c4037816a33ac0888a1f19da008405a8ceb0172) (ReplayFast.packedGroup 6 0x33b43e9860f03521e8481381dc80ff122c0078c73082637cc39b87410f961fc40404073806633e401682d5001e31cc0b98e0f19da008411280930e7e1e847c18073040a168c0474073806633e401682d51c1e33b40078c73044a0084049873f0f423e0c26a8d04806700b46f9800f18e600240b986451ff214cc6768d01004208942468115018100b60078c7319e600b46818073013e33f40198cef058219140d94033801e31cc10e809f19fa33cc03f800f18e605cc0908ced023a33c43998f790e6e049c04782c50586341467a848f0065049e159804d013e33f46798073001e31cc0158487095600cc2bd8d00823b049c08e8cf28243027c67e8cf300e601fc0078c7302e60482093c09f19fa33cc039807f005a340c0078c7302e60834121823d19da33bc090c1210e6e3de40d0900f19e23414256901a8243003c6398021001205cc77c84290183405467f409f99e63af4039c073099601cc0b9809f203633c204fc09f19f633e467e807302e603048098cee818301fc0078c73200a1f4c7af821d0e65027e67e807302e6404c6778cf900fe0304682809f1a3e33c204fc48b001e31cc209809f056640aa08ec2bf0f8503060078c73057608740078c73013e1f9a039c02d00fe33e4039808d01820bbc0078c73073633ac1cb8229043a33d46768cef052e3f1404d8cf0818301fc67c800f18e6030467e809f082604742548cfb200a1f543a0803f0736439208eccf9001e31cc03f80c119fa00b40398d05023a33ec2538d01097e33c4090829719da0084049839b0e7a33ac3b990c482430234177411d890e33e403f800f18e6030467e8413013e41743938d05201a33bc0168d030866097c25840c1805a01fc0398487011a340c0078c7302e60634818849d1a0a0bbc6808cfb0182008c0108cf719da183c34040c184f60484677811d19da03046788689109104768078779023904861d2833307e61f347c283551f923b743c8411d84f6067c0e180b38bee1a02039cd03001e31cc1068243047a33b4677802100e63414807878b1ef21f5439b809319fa127467d83331c15024e2098ef880e7003c6398021001205cc0c68cfd013e12d4209914f064a01ca03fc07f012633e203fc61b00fe33f46f68ebf1a3a120a03fc00f18e600b468180b3048633b4010820d00fe33bc30d811d090e12ac25284ad1a0233ec68282bb024233dc1d58401021a049c214812b8a4a33fa093c04f013e003c639800902e63be46bc873702da05bc3e58ce919ea14d429685290a4a050c1b2850920161b94230860907bd048620f9008823b003c639802d1a0602cc1218ced004201fc677820d0c3605cc2dd8cf7083e3be439b8f79183633d4161808e812700b403f8cef01660b940498cfd001e31cc681824319da0084106841304ba3be468087370e7a3de43b98c1b218a04aa08ac4290b86048477c40bd8d1212cc24a8023083e118c1e685f70cf502ce03f8cef0c3602cc3ad82ef1a0a023415f862b19e233e42dd8cf707fe34741cf8cfb017a33f42418dec817b12540078c73013e107c3f540b3805a01fc67782e3012633f413d861b1a06003c639867b0bee02cc67c862b0826341405e8ced052e3b1435f84a920d902f6109819f00423be40e1877f0e7d02ce016861b00fe33bc0498cfd02e6347404784ab016612b468240b39a0233ec244804f001e31cc01582bb070a18da049c173031a34143158fba80ff186c0168d03047a0b0450f8e1f054a0bba016c00f18e605cc016861b012601fc677811d143e33b40598cf90c3e34140b5811481670b040078c73036602f203fc02d02e618843138d0519f20b1481b4073a1fa00847b2402d801e31cc119802d1a0a19840b9807300fe33bc32c80b303de023a03fc073005a3414330800902e6404c03f8cf92246049c67e84a11a020d5407e4127801e31cc20c8009013e049c6768fc503521c1c8418cf705b2008c3ea87411df101fe00483f7003607fc84f4073801e31cc0b9807f19de04741608a1f19da01cc0938cf9206a06cc67e4127801e31cc01084c919f6127408ac35319f901fe0168d05001e31cc0b982bb0166406c0478cf103821ccc7bc873700fe33e424c80a080ff003c639918b001e31cc03f803a81670aec0078c7302e602342438073014233e481a84ab094a33f46808cfb08560e9c2d6816d02de068c6748cf519e20d9c6f2819f19d9028620c902880e7003c1088c72805b003c639817302d60b1467e808f013e121c25684a919f233ec80287d31ebe01cc04984c9004233b450f802d19dd024e0078c73044208ac6778a1f19d901ce0b9816b19fa003c63984a919f612b467c90050faa1d043e98f5f090e10ac04f802d19de193c0398537007501ce0078c730012008c010807199ee33b47e281a9065a420a016c00f18e600240b9843b0c39003e039800f1a0602c4679822f00e200b468280a119de193c324800f1a0602c467980b319fa024c67c84110916186c7698ceb02e6146471287ed0fde3e543d083f110ce14446c48cf48143024c67c800f022a340a038c09319f2003c681807119de028408ac085010e02c405985a919e633f428c82da8143024c67c800f1a0601c46778627005a34147698ceb02e60284679816b058a0ee467e808f19f6122c20884af074a34041f68ec910d102866778093005a)) (q (ReplayFast.packedGroup 6 0x33c467d871b1fea3412010c00f18e600841168325000a045c237902d1a0a452c0408dbd19d500ce0b9800901fa0cb41118709000a021c296806f008100b61fc801a8017125c3e580050122003c639802b07e20fcc209800b1b7a16e440f4005801205cc07f804d19fa00ec0028cf9006633bc016800f18e614942988cff1a0210a42e184410fda0f8a026c03b000a33e4016803319de0ab40078c73043237cc0158173093e01f40c6808f059633c4026807f1f2e35ec7d4861b03c60ea203fc07d000a33e424f8173011e0b44050407d800a33e424f800f18e600b40198cef043205cc05e80a11b4e33c403e87dd1f5a01fc3c7407d800a33e424f80c10c360ffc1cf807d19f634140b980bd0142369c6788689007610f42309086818301f467d8d05000a33e424f8173017a02846d38cf10d1200cc67781a3007600b4156800f18e6086400487330f063e143ed826106a2131c230843f0ad2048c10740bd805a00cc67782ad1be601f467d800f18e600ac682856f0f36086486340a199ea127c0b9816f1a0214c42df407d9a0a01f467a800519f244d43a5409f801e045c639407d800a33e41d9849f001e31cc016803319de08640b98da719e23acc68e861b05161ccc67b8f7900461cdc6898423025500ee0028cf9001e31cc016803319de0864004817301fa03fc192852d0a623404246849b092633f46828cfb031a0ecc7c382cb19e21e3c7bc873703c633dc47391db1d7d00160048173000a01f401d4005801205cc21d800480ff0c94039c00920f100160028cfd001e31cc0168df3006633bc1568219009e02840c68d052052103467b8333181233ec24e828a80770adc01d404f8c56013a01dc0730922125c67d803b1a0101ce0028cfd005a00cc67782ad001e31cc10c8df3019a040c027c627031a341201dc00519fa12840078c7302e63e1c01d840d056900ee0028cfd005a00cc67782ad001e31cc10c8df31fb234140c682cb0c4e33c4399878b1ef21f5439b83ef000e344a002c3e1005a00cc677800f18e608640b98839000a341401d90df19e100ee0198cef001e31cc0168219107234141f08005007633d41688fb0807700cc67781a30916003c6398413005a00cc67782ad043200240b9803b03ce1e2c7bc87371a26001c07f8511007900ee019832719dd00ce016800f18e600cc15482cf1a0a00ec67e804f19f201cc30d822d00fd01ce0078c73005a37cc01982a9059e34141638cf1007633f40278cf9082601cc67680e11a060b547c0809f19ee008c1168081801e0204639404f807633f401982c719e20b3c68282a9011a00b40078c73009e35d43228cf71a3a008c20f8cfb018202f2027c033005a00ec67e82c719e20aa46f9800f18e6340c118842b141a01cc0fc8ced1a3a013a040c0930e7e1e8461d407f81c2340c16a800f18e63e0403f808080e70084112827d1ca500ee01982c719e20b3c682802d1be6003c639803b1a0608c40398ced1f463fec34186890f3e33ec7d4829103c633da039c02d006600ec681800f18e608c400481a9009e01cc7e68cf7084a2832039c00f18e608c41678d051be607e468e8cf9218e10643d09062809f06a4016800f18e608c401982c719e20b3c682808d001233ec344818703c633dc00d83ab076233e435084190c3e282c0fc8bae807700cc1638cf1059e3414016803b19f219143ac8eb91a3a0edc67d8689009e08e4869832d0ae9013e6788df3001e31cc67682251f4500ee01982c7059e00ec0278cfb05220eb423b8d1907b1013e01982c719e20b3c682802d1be60b54344804f041a08e4786404f80660b1c67882cf1a0a1a2401d8073005a37cc16a804f1e1a027e0d4860f187a434a01dc033059e34141668cf5058e33c4154802d1be6003c6398cf700461034060809f19f606d439b822d007503066f9800f18e6083411c803b19da1cfc13e8f4a813f003c6398cf7081a01cc01982c719e200b416a809f21a64594676409f801e31cc67b840d004600cc1678d0509320b1c678804d059a33d4154802d013633ac1168df3001e31cc6bc85890fc20562039c033059e341424c82c7059a33d4154808d005a37cc0078c730c36190c31c81f9040207f40398cfb051633dc01183a1081a013c25b40739a0a1264678804d05aa003c63984330d121a8402789f31416103467b807319da0a7c13e89da80e737cc0078c7300560024307908303be077417d827b13f60e047aa404f801e08b46394033805a003c6398173006633f47c38cfb00e633e4116804e80e700cc67e81732065013e0198cfd22d600cc67e802d001e31cc0048173009e10640c68d05013e0ac46f9800f18e600ac2b7879b218d013e248804f006633f40168df3001e31cc0398d03031a341415881910e5a35e430d80211c1e33b204fc58901f901ce0168df3001e31cc0b9808f094634141749062806700b46f982d5001e31cc01581730066340c118808f090e01cc2bc8cf901c234142d184af0952082c6808cfb0b12013c1978c1919e901ce0078c731a0610ac0168231001205cc0398cf907f628340fd810480e7186c0078c73005a08c46f980e11a0a12a435d8cfb200a1f4c3d08ee105be33c413d8f14806700b416a800f18e600cc67c80730c3618fc6828f81056201fc11680819be6003c6398093000e008c010884b19ee) (ReplayFast.packedGroup 6 0xe1e36e86e308c90e168b489c88703441c1b9837b132d0d9655e855915710346068814084bf1aa412f41698df205a2145c53d05150d761568da086ab1bec8d643538b1a15c2199c41122550cbe224911a8643005452e431989161d32089c70502250bde14d90b885d31c1472342df8952347a024c0491a0d0b760bc8f5685b73c2c40442d98dd62b42166c6eb1de90b1e2718b4285870c1449942bb8dce3b6215cc2bb18110ade2c684fa856b0c0c90042b39726169c5cd42a9875a11e41ec429f86ce020c0428a95051a03147e8409f813e3cf420b840f0812331204fc09f053e108c20d8ccc853f395c2148cc2813f027c72c429781ce225a14ac5950792153c6654291a2fa1d0a147c5a717e105de2678516814305dc050428b8b26449a13fc1ff037509f6375876484d7134c71487950ae509862f187c684bf16648de425d82060f6204fc09f1cd1096e173918e8483037c624423b837e3552118c6011c92083a117cc670d6231a2115c44907a2120a113c17f065e3d9a0b4c5db0d6218c20b3c16902ce147a111cb4308a62952110c37d00a6167474f8294843717ac2f78278842b1a7c34c82cb0d8d06a628281a88427030c2d9421184de06ea107c2f506e60c62101c597243907f6166820a83df1b8c26f84e11d5e0e8c281832083d70be42a641e98d5606fc41187a7240a1802094c6ed0b26154406e81e90dda164c06e812883d31b543b241e78b2a47da0f1c50511f5077e26e844d216a14320e1c63f1ced070637f8e1d0c6506d679b887d0f6a201c38c835e83671bac686419d827605040be8580832306440ce8a14835345841ed41a180de0ff20cfc01501dd06765088191078628220c9c0e5112d064685f8a108127024c2459052813334dc73e8e630132338a064c0c922b1063617c8b071065061e062813c830702a40334173a4322f3a0b7c69f054a12a47f64009801205bc335866718b905be1478c62809b013433591f282d700641388277059642920acc61f0a2904ae2f98038824f00540ee41238eae1852090c6a314b104760659196822f18543708320822b0f2484e41138bda0fe432a4103802e03b2070c0e101b603744c640e1936a036457540cd93a2036458b40c1944a0d0c57b40bda48a30e205cc171216102d61a288ea81433bcc2df409f9e7a107c667409ba2a622da040c5eb0bca19e203fc171033501f626e86f119a6143429c83bf222d01ee17f80e5195901de1be86ad232101ce12b82f707060dd41ae40718aca1422027c3751599013633586068083060c2df403f84d61a7a01ecf71079e00ee00d85f304de00e6226869e806f271c2cd8597180d00ce00d8e910f3100ae7388745180d008623e8483015a0192008c5550e39003e37086d9066d002e0ea8dd880132ea46ed8bb8800f1afc36384a90d3d001622381a6800300140078c73000202d46758111001233bc0078c73043a002467780071ef201cc192878f19e2088c3848005000202d467580b919fa02140078c7305d6002c5508f91033a146c0f38cff00f62502005c00919de01cc19280070f72001400080b519d60d441c48cf502ce3392004c22300e60c9400387b9000a000405a8ceb001e31cc01b832f065a452c0fd8cf500120d441c382bd1a0a194403c863f0a6e33e428d8f5d116900260078c73000a000405a8ceb00e60cbc67a809b19e200dc0ff82eb1541001e004817301fa001400080b919fa02d46758223001633fc2908d010b8e001c677876d0122003c639811108bd002e1118005001e31cc000800719de00dc3828737016a33ac05c8cfd01220024214811300722ff403840078e6e003c639821d000a000405a8ceb017233f41118091001e31cc0038cff0a4a33e42098111007d001e2148113007d0006111800119f2149467f8cf3004233bc156800f18e608640028091001610a467e8dbd000e33ac1ee87730226186c5fc400b8446000467c85311a02149467f800f18e633cc0108cef000a024422087710fda001c67e848d0b861302003c223000233e42988d010a4a33fc679800f18e6001405b8ceb022605a42e28192800333cc0108cef055a003c63982190446144400087370f963de4003800b009e07a400883ee8017088c28880010e6e1f2c0038cf3004233bc156800f18e608647bc800902e633f424583eb002210ec0f3400780021cdc679802119de0ab41118511001e31cc209841719fa33fc027852100163402000c00902e603f40078c7319e600846778219044614440028091064a0004680852119fe105c04f803e80030ab40078c730432001424b800102d233ac6de8dfd012601dc003803d0f1500060028091001e31cc01580cd009e33f42098000804333cc1118511000a02440078c73005600240b980fd0e120cbc1968cf5055e08b40198cf900421cdc838887b0222340467584970b1236f46fe8001a0ee00040494021806633e40078c7319e605cc00480fd045a0cbc67a82af04461444002809100561f2c0108d03083200ec2628cff1fca340424b858921a100ee0b9800901fa088c288800f18e6186c0fd800b0a264532010c173001203f41978cf5055e0cb411187090a22008430d863900161b942958d0080431ee40078c7302e6002407e822d065e33d41578005012202140158e0f19da008467f8fe51a02125c2c48ef11c06))) (q (q (ReplayFast.packedGroup 6 0x33c52441eb87a22d920edc1db05f207ac0ac85e30e0e0a240e884b70e6a1d343de84a51dc9076e0f581590bc61c1c33087451e82076c91941eb82b21d3c2f181eb05111d3e3a281590e0e19843a7904303b707fc0ed474f8e8a3d040ac85e30a5a29223a6c1590bc648323a2c1590e83178c71f46cb8d96288239fc5e3148d1cf62f284e68e77387c46c869a8e7317a4102800e8e6f019c151473385123b940748eae8e6303540d9472d87aa348c84c472b9d5e179c0f547278cc21c7e30c83d10f011c7675c847e8e332d5c91981ff148d1c3e2ae854312691c3678e84e68d67169c359470386fe21aa379d0b7094e1b3234ec197025e3e222dac4e30b6906e60dc869c8d931b241bc837313a91b5617c82891ee60cda366c4dd2169122640b834709111b2e2c9859914251b264f0837513a5009e041802681ef1c1c19b820101ee023a360c4dd0dc91a562c985a70dce215c3fe84d10a2d1a4e17c80ff01860c7a29fc30106d72a7c1b543a98dbe14b441e43a789ba41ba1c2c59b074d05660048285070a0564335866103f60ba43508639075114de1a38956870b00240ac866b0e0e0a145d28b9703f61bc42d38543122a14dc1c2859703120d1c5e083a906fe388a29bc6b9068e0ea227dd143232d115e07c871e84431ab4110435181d2006a0accc4f0d2a1b9c34889530aba1b043368c5d1dca13ec14480d51b5a03ac605815906a22de41c48b1b0a6e31021a8c5930ebe2aa41a8837508ae310426985a506a609f421986ad173a2f741f2816b0d3d115e3af8aa906ea1c2417c8ab108ae175462f86b10d25056634886950d823b940758c0b0b26035462e86f312a6157417c8c271a9614fc26887f310fe1ff4248815906a91b0634a869112a61ae41a48a308d731c1c17c86611dca13ec14481fb1b5a0cdc174839101fd1ace386870f01be13446a587f31d2a1ff40ac8c7c8d433b9406186848d2b0a1400481fb0e0e254c1a38b0b05f23b9419b80c307223b4444b912501fd1a4e62f8aa9173a1d22348cb0b068e254a347c2c314cd1a2e0f981c904991a166d5828883273cb417d831d03922e2c0648685118a064c2f580e90cb51a1606491e28ce72b4c19d84ec8cdf1394462465b85f60c747848f2d018a03ba32cc4410a110fb61bb83831712169408f83ed10f906d61bb81b48caf0dd45fb465588aa1a62159c2b30b4a16bc5ca465387063a543d98f310b3e3cac08d90b68c470b9c749915a8a1f143c03186228ca32ee48828b248c9f074c17382511706010a325c6bb0d7a023a324c1b704ed187630e85c115890b4e0fb82d28c8715946694571877e15c2320c1bf041d18ee17682e5011d18e61a389148c6718cc31bc341067e22d2319c8ef069227ba19ec33d164d18c626d88c48c5b0efc7744629933e22842ae899a8c4f4004076462399a6142427085a88c430f9435045a98b52057a287c5090a1e137c1ec461d86e60de452f460b88860d6a2eed1e10e85172612685ab0495068636f86e3034105d60bd81748b8f0f24483453f89a214fc56f45c5837e08c22e1c0631aca31d44dd8d9d02bd04563688114852b16641e482950d961b34414909c8b830dd41b98a3c8b77018c15245b98cbe3b0c34c403b879e00ea04acb91012a2eb22d8c4b51b92006a01dc3d911d204e401d45ad87ca1b9222bc1c91b5617c425b443f88ae10fa2d4cb3d02c1168e1e7850686cf0d9c09f4589818603fa2beccab01fd15ee2068de08af3134413e457383b2242a2b8d1f30c0d01d603a839c8adf0e4c1ce456d86fe31522b4c6f10999153633f86108a3303ac28c87388a8f03ac286453d81d6143a14ac6a9052909ae2c6826a8a6f0bec405453398ee1b7c3db4225844a329a298c1990e050dbe37184b504de0dba294c97d06f6292a199c33319be31bc73545279ba60874658451b8dc21b74371865b1132448a28cc6e30a11145611c91028a271a6434f82cb1f210b261648386866742241998cd089f7005c7728dad051113ae56a84d586762c92264d21718d11226577848915f10a163378285175619c451844c59cc639bc2038e7c898339b473d84111d0508de11b8046897f3a4428644bd8aea2d9225bc6e5096b13ac274801a879b17941e68214894b140c76d449b83aa37642f29154892f2c141078b76892b157c2a3893689273a341244491989e169c61341a383463582247c1d30645122e1d889ab0b2e2f62244c5af15e1121e7328e050d12397223cc37312e511de2f884550d4111be07088ab01be23aa140ce151a660a0471744638112020c177445f82fe03f222bc511127a2e9c2a2891688831b8c26f84e11b561ce221fc93d12722e642ad8c22887b1b74370865680cb0194240443b8d561aa453b44198cca175c7d5441784d217cc5a341a18342197a207d0990dbe1f1a204c269080317cc0dd43f38cfe1ca21f8c6f90b4a1c821f7c6e915010fb63da880706be1b5474c43b7876e21721f5c54f20d10f8e473801b0be63eda0dac5a503690f863528ae087bb2d9c3548b78879b1af40d341b5823e16440da43b9838e006a079cf0b01e50ede3fa906881b70edc4c780db01b22bb21dbc92f115a037c47643b596ee165c4cc40cd819a25721d8c5950b3a27121d4d16d162d0e9e2c98988874b254c3518958859f3a3410582cf1a310e8629080e31a51) (ReplayFast.packedGroup 6 0x18486e47b3809a0e1e17383868f471c1437087f911ed0e1e0e982a121f62f440e982491f7a010c7a88085070d1bce37086dd0dc60ef489e865e8d431b3422c808b1a4a1bca31bc3c7078a2462281cfbd054d01360a7804c892b1b943de850307ad110622087990f7d01ce2cf8e9680e317bc31b404d809a0a2480382f90e0e07ec19b817f0d260dfc26a80711e8a1abc350407185f21c1c0fd833702fe1a4c29c87f0809b2e7426a86f1009a12545f987a30e2221743da807300e2164c40547a397e61fb224ac04d0f661c1439887bf00320fe42b387a280e7004c39840718fa22cea026c80f009a01c417d8f2d1dd603ac0748f09071a36ac0c3848b079e15946904071809a203c37884d5092a1c4442e87b509c2202c2cb807301d601c2026c80f09c21bc45ce84d503261944335871110ba1ed440585950b2e01cc0758a870c8e1efc1df81bd0f3201345ee4073932e27344ca807312f9203e3788b9d09aa1ecc3928495892a19423d9cb9d0326194437884d50dce1c9442b85590f66202e5518c57169a01cc5ba48099286162c4a646a183f61c1c35088970ff30fe432f47f18512072477280c905f21c1c0fd83370d42225c1fc8f69205e45d23f7c2f901f237446d547ed89aa0aea3f5c6e30f3223da3f3d1d10fcd196607586588fd30d446d583228fcf2fec60144e18dc6138426f826c8fa70cfc3e947e586ea0de456747e185ce09423efc373068e231a3adc0130eb51f764e1837d15391d6e3ad8acf06ea292a3edcb8b00251f665b880fc8fab1f544cb837512f91f561bb837d14c51e8e3d087a3063d1a76041869c8fa743fc56047d198262a0c0398b688f9f0a746bb46718ce225c41ba89808f97162c4d247318e6226d42cb8c048f8b128c362479b839a1e6a3e1d0fb049d0826104824e80a725ac4ed8053142d1f063e0837506e628e23e0ca4d06f22ada343c68715ce166456e47b98f722cac2cc8b348f7f1e740e4879a8f7316542c98b288f53458c40547a38192084a3d0c6e305fe16ca3cec8f706391e6e47b88fd063d199e33385970b3a2caa3cac5970b2a2582338c37d06ee28ea333c9910b2a264a26ac67109aa199c0678b550682255a3c9c131163e0e640ad47918b1e165461a47839a2e2d223a9c0a9054514660758ae90a3214242708eae89ab1354338c0cf0ca119ae2af85591299135633584d50ce2033c3c187530f1f1e444fa47538ea631e479f878b87a60bf41a8474786761d1a3b8cb13149601cc567466b8cd61da23a2ce5b20ca330c20e8ccc8aa7154c19d834111611d0647b863786a20c7a2a9c9df068e22ca26ac7710aa6002c33090c924a6135406786711f25154e2a98b8f0ee2154c3388a210cc21e2c2a980cf16760cec5754553819e154c59287830ee21d140eb86368aa7154c00987830ee219c4067874503ae28b44ee89f5146a384c4fe45538aa61cc62cd85931389154e33087710f060c2c33885531d1e324a2a9c6710f061dc42a9874103ae25b41be89dc8aa7154c3388771019e19843c7873103ae1e461a088be8e6307141df873106451e3e4fa878b83ae324a26ac0cf09a91e0e0678781912a495a3bfc33b15c11d163a087708a5314a43a2864d86fa26321c6c089071a19323bcc37d06f226021f6ca2b13f625ac1f68a268ecf194433587668ee73ef412847718eaa1da23b6c08503f20bca3b4c0cf0ecf2d4c1a089528eab033c33586508e9b0fe447b473f87a6221a38cc5e30e3116360fb82f28a6f2ccc4d8858d15210f8670f874c818f031c077438587c22c4a186c5e320860eac91942cd870a26142cb8ae682b30f4c39f40cf861a0b3406781590cc2373429b876c8ea7075c3a9474586160de4294430d868e0c32359cab10bd22cc2352c4e10eb1187e2f38610861b0c343b489568a6f178c3aa8b5716c50b360ac80cf059a1d9c186c0cf02b2198438381fb2086178c29b8b4b16c50b36166830d0c3e1a92353c8d70d2b1ab448f461f82b219841668029061a1a54333853717e60efc3788ba5172e164c2d390511e4a1fcc30f8e9506a91a5629b8bf3077e1bc46168c530e8a169c3b9430d82b2198401480cf0bca14dc38381fb20860eac5b142cd868e24b434a87710a6e0c2c06781590cc22fcc3ad81d5217a18642ea83bf059a199c5d28b97176a44c41898d62859b1c5c3788c2d09a20c3416646958ee21a54352cc0f0cce2e3a34ac53717e61dc43bc86670de2033c0ac8ba5172e2ed434a86b30d4e1a944ce8a6d170e1df603191328ef314dc5f986f1019e05643308c2d18a61d142d386950cd2075430c83bf0ee72ec43d484111e491dc629b80cf02b21c1c2f1923b16e215f23b7cb4b0eb11db6587866715a914de0ac80cf0a6e1d543b3c7670cce373456a47698cce24523b3cdcd161d14de06781590eaa14dc33386388ecb256435388d68ec71d8c602859517851d8e2c987f88eb70de41b985290026298a3aac6610bc607ec17484e70ea91d660e5801a8eab19848f2801a8e33198438c40cf819e12923a9c6610c2a045c3a8c5e70bd20d4239cc0c301fe02240bf87388e9f0214033474d840a0b041504745981e164c629466998ca1a9c55644a5894a28343348bb0894b19c43338a3283b7118c6ff40cf82b219842f186110e0e033c1d587bd065a410a067c66102b2076c2f18b410036)) (q (ReplayFast.packedGroup 6 0x10f22b7cee5016203a423285499bca23b2232ca9f232d0c260e987e0859300fc0558893038602041648f63063a3bac19186e30dba0bf43c58fcd0cf2144c17381a70c7e0922164c893007e15942708509038600fc44980ab03ae07243a083ad09c219e418d8635034d07be49f894c838700fc44984e1249500fe449803f063a0bf437086dd0dc63bac7b180ab03861ca40f78fcd0a260c8c282831d059211920f7c03f0a91070e19188930d02212c1d1403f807e0e32095cedd0386346201fc0ab11263b940f7856f0a0a00fc09583d30e6504ae1428f730ad6077485c80b1025617cc18489310d3e3ad4423403f9126141407481d9039a0a144878fcd087e130c1ec8ce307ca0eac833803f0d9a24c22b7c893015607bc01487c71ee602c42b2856e8f8f0be477280ab112607342b2856f0bd6307c52341ef85f21a0433f81ef0e6919ee227808e867b18cc5078633067a245a30fc1fb01610cf6319833c8ae713545dc40ab81560a241c64549863a1b8c92588928157224c2a48565087e02ac0eb886f001219e44588ce312e60c2483340ab8aca224c2a480ab0cfe15bc18485730cfe19b40938973108e3a6c07f456f92b2074430f87408a93152433d856f223a0e322b7c549047215ba33dc2350add152644980ab0f8e15cc33d443f8a9210fa3e3c0ab0cf60744483467b9ee615ba2b9c1d107a61d02055c893070e19ec0558465863a0bf414487410aca19fc2b989590ca20c241e784c3108d02ae449867b01550b2637182890a0e1a0449940ab863a0bf436e86e31dd6279405582a10592119421ec899073902ae18e82fd0e821b84144838705c63f24055843d0f8e1a0233dc90b039a076444983870cf615944ac866d061225cc4238941098525ce21f86bf12d73a144b3d1311769256633688b092830f3c3a048b19a4224c42a488b0926310fc15985b71d05242e498890a927f12ec48f493183b2224c1c3868112623b9418f893392a2146a498c1cd03b20c6c4878a290e0e0e32487c3cf06a1242e0e689079126159470d4549927a1522375c3a31f9a41b2310cfcd0d3d131e3a5869e8983131c2518f870c410dc626183712149104605e84c08443257c50089d713fe1bac110421f8466087c20848fb800e1a6a31ec74b0c7a1eea479c2cb04e123b6476907b000d23b61f2869a88570ccc32842259cc6397c2158cc6843308948278c990432370a112cdd7044a36ea208cca108223292475cee30dca3ccc2f381dc89f3280c50084f9141d0fb61f689f2842f23ac10b821d196923ae653822d1bad222617391848af715ec44448d991360e72463cb23067e2eda459c29307b522c67318ce30816107c7da8e7c915b0f5c26188a18756211a44cc0851131226e42b8e9b1e9a132a44cc089033522561e88cda91071c7c2614059908e0162243c883090e103443d443d887a43341fb86c491270e34446c2f90d851a4e24f835a8adf0e34058c2f90e0e0cdc1c88692808b01140428083016215ba442c397066d149e29388849117222c7e648859106087c442488b875a07441ed4233846608746f484131be9149e119821d0a4e37ec3448df09113329464f8407194115ee2bd841f082637722bdc57b1bcd007e00f801d0001221664d8ca28e8b32946458885195d0cce3a28332910b415465f488399b232c43448ce690ff3ff483a487b9cea399c3448e0890eb1414439c3cf102915262a485418ab6150449c4549929e1524611486f898621ae27085070a120f3c07488f704d921a62708c791096141a433cfc51f920c747e78322817b491405e45ed8dc20ef2038c6e10bda01c2430c939184606244dc485984ae2a122d7c4bb17d502f661085af0179215e0468fa48d873b4418f42c5858a1b0a425c60f0f160c7241ccef3227d20de0ec8cb3064520d63ab88e71f6d20ce1ea91708f231e445e5858b17a9204e26e8813075a161a2ceca130b3a259a414c301065e239a2ddcd9f112e292215fcd170b760afc23243178892295a08ac115062d1d861e8879c817f1d8405f82a6903f2d842ca8b6c8e3f2afc757871e902b23dc18f481389ba299485b459b8b2e166c49248118b2224ea3f5c7eb063d203e1e88a7a9017178c8924619990e18623fcca8707a6061a3cdc79b0f391fc607387568f9731d47e6884e8f33191c075800c88df29448348a5281c311bc070892c85830b04105477985420a9c7468e928ea31f1c3a890948e5f1f2c4d143e9811a0fa21b3c6ed0e5d0a562a7829483d30de40f4436386ea1de20bdc17b06cd0c8600b832085930d8c164450189be1e6218bc6ed062d078e28081e28f671bb487a444184f6349a0b7c16f0d3501de2ce8076832b12b40ca42d987860b62111c4e30445024e2098092830f24c43ce404d830e155c0c385390882064c1c3804d1b8e1f52220c93d030f11040c382890fde1eca220c1870f7e005c220838d0e0a13943f6c3f90fbb159c2d94441830e0e1c72180eb0882196e54b8bee830f061c02683870fa90e3673f8bbd0201061e1c3801309aa01348dd81930de21c44432881d10ba208c1c3865b1e5a0bec7758f09071a061c27080c504da07240de8f3f0e2a19442b2850720760efc1e787430c0e167c3ee81e717b90e1e5c58386838b19dc0e247b38e0e0be40fd8ee5066e0394527404d809a074c77587b28fa3) (q (ReplayFast.packedGroup 6 0x1ba140c41105260ffa109c0c90cfe130c14e8413108e1942064c0230192117418f41fd863e044e4a885251901032601180e901920c6c31840c980460c7417e80c90d0213841a840c9863a0bf401180c907f20d42064c0e900461c1426d85b30a0a336a01fc03f022603240fe832318f213e20fec4c30322075c1ef8679033f10843284191863a092417e81fd0a390326089803f0986008c064831f18f20f7c32888f707f20642064c4c30046067c18d81d7039203242b38723042602620cfc251049219dc32283df0ca206462b3809e822700fc261811306463cb418f86e30dba1b8417f82fd033e19fc86987ab03220764757806d141a02ac22f83ab005209dc51b84d50501117e0ec867f1e5a130c05583331116144c13b820705030a044ee419f82260c7c01f82ff05fa1b8c36e802d8046159c01685b2822700fc089819e840f129451b419189860a141ef81910ca202ac730419f8cfe130c2b38bd7033e089410381f98f562832089c0230e0a00fc2b38723083a178c063403f8986008c01f851906463cb463c81c90ca207e408984c683f33bcc42b839c82270c8c18f88f707f20bfc0e4848f1e5a117c11c8ea503f2044c1998fcd10e1117e18f82ff0dc21b7479684db0f4632447e6845f073a144c44c86c488bf0bfc22f4519807e146418d8249044e147683f839c8a3303a4011831d1e7e18c427cc1c9098f19e4104403f807e022c779839d10ae3d9c796403f8986008c01f8323063e0bf4263827b03b20a1434086510e82138486987ab015638bc6fa8cdf1ad60ab404e8ff31f4d13861fc851a898f0c7c17f8323098e19fc216829307fe10a2263c31f0046117626d845d0a362544286445d8646008c26d86810c1e143201fc03f06360bf436e80e90986008c1a8845d0cfe118c1d584c58ca21306292822488c719fc07484db0b661414091829c88bb1b7426d83f90b66146c2828c86807f03a42618023063a11740ec8285039a1a04318835121a61eac32880ab007e39f42828b210539117618e80e90046136c31888eb0cfe1b6422e83ff07561844149445d8cfe10a4216cb571d5d10a62b5829c884f1c1444b865e803b00740494425a0fe2ef407e442391420f6a20dc41b0843159c112441f8d7e259c3cb8e84883b1a0404c42918a3a0a4220dc4db0a8d1056760801708b9104e2828bd68823023404382ee84271c1477e8212881b36c42098da48817211c8408225844a069c2168421084e3312201c40b1ffa105443f4079880601e4206841f1c81100e71e8cb9082638e21c6c5eb05810c260e885e30581026626183df01310b06428866f00350ace7f58214853b19f4261842a845b17ac8924225834e076e0ed84230836337a0edccc9085239820e1c3fb096106363518a30815728b425d8a18807f00fc4608559117902660d38650807f157c2ad8a2e8047008c01f80ab01ca03ac76980471d6e02647de8043010a020c176839d090a1204445804c8157008c7728323063e3b3417f8ed31d520e7204cc565004600fc0728ed3008e3adc7de843f00860214041808705da1efc1ce801902ba009c026824503ae02ac04c83890c3e050c00484030b6213140e14099807e008c02187bf00320214041804d03a635fc1228027087e15941c98651026a1f6c20883e5098d01361448eeb0725008e2b2803f0046013404c83d1030d026601f8023009a02c421f809907b6005c1d783ad071a3b940c68009022e2a7c7638587102e3a0a08bcce3022230946da40b181d621ca026c099004600fc05585190a763c2c4f8804d0c1a075c0ec8fcd18d622b4058818d022e076c07f41179dca00fc0cb81510732161c53e85b705661cec2b98e82816300fc01180ab0a32026402688ad03ae0cf2026c023007e02ac28c89f101320a2439488ad177218cc02685c905820942055c3df20fa03ac74885088133008c04c82250c1e1d8204cc03f0046026428c860f1e160a2408040998d0219641ef4023804602640558ee51b9a18442f187388157008c04c803f0a7a14ec0c380ab002e075c44181a7067902ae30a81170bd2179c47e4099807e008c1c682891dca37340ec80e50cfe02c461280ff08c63c8a011c225007e14f429d8309034e05143288ee5013212140aa8157083a338c7318d911b6a008c0888c88813300fc29e8225061214ec0d386511dca039417c8bb9019e24c404c87bf0c3e1a2c27481c30be211542d88d810779026601f853d0a76089418481a70ca22ee40678ce30e023b9406a8289028a13e4055822d069238cc14e8098861300fc29e853b044a0c242058e9b0ca23b9407280fe883b0a1435c80088613130c3a5849f09060b2602f84ca844b19e4340861f0719070e0048972834f08940d3841d083e338a0d3ccdd084a39f2055cee501aa14ec7b980b10cda338c6fc821d09f101e665d8407197d00fe449803f008e010c27085650106142407480fe807f00fc055889305920c240e180791ec60a2418e8eeb0646094417e895111ee1944550850505ca0bb41e784c1108d01e601f82c91126070c0e486350ade093c18480ab09c21d042f8873304121db43bd82fb00f2069a3bdcddf0d3d1cce2f880171dca0be460f908306620e7477982148c6b0eb43a0456f8ade0e32260c77b098115be01f82e5046a0724055856f11250826127820903fa) (ReplayFast.packedGroup 6 0x19e40d3401d8b4a0d4a001c01d05f21b0c00e8289004207643af82850d02073400180230e120be477284db1f6e03a448783e50a0e01c406880c90d7e462441c8fe50906014c3a18fcb05ee0dfc1c48a7f0f5600b42438a34805b27dc507895f140e06d4502402180460074772828900421c2417c86c309b603a44754021803a2234016801d1b9a0a240e4802305f23b940018fb701d20f948c485f5079e0082016c01d05f20a2401183090512008c0168f7303ba1a041d482b4803b00d400e8003007e03bc68e810700ca0c8c796831f037a1b844a8847f11ee0cbc089867f21a618443d582850ca20bdc0ed869f01f9044e2478020820f347424f8ebf122501966598d1d08fa0eac7f783ff03b2021c03240ef806a008c1fc8815006a0074077831b0d8503be01183f90f3900fe01a80030d2600fc191831f1f960bfc4a8847f076636ac757868101dd00fe001801d006a1a4c0838d1d007e32cc7e5847f07563fbc1ff81d9082100fe68e82e505ce47fc01f81d71fde11fc74d9034807f347418e803f12a21c72083c035003a000c011870507f60fe41ad81130f3a3f2c18d810703b21dd4242410786361c1408381270a5a2312089c0230e0a00740a7865102260c743ba82430841044e011874d0069041e18d8eb1018623aa07ec9af146e0fb4378818d0bc21c944b4837713f1028e208835a8093226c28e4035803a1b0c01186e3006900fe1918191112a0b9433c8078803b000c011801d007e012433f8d1d014607f4068c02300923474074871f01a20ffc00d8eb9010e073403240d1879e0a4c1fa847d0906018426540a380463bac18e895111ee0fd423e883906b62362024c3f900e223dc892403f803a000c01184db10d621d42918c9501d200fc0248f33063601ba024c31d0ea20bf433c820905ca01e201fc3f90091007600187eb0006007401f833d01d219fc051884710ea0cca064cee321061b9479983bb08f900fe011803f01921a0428d80712249032663f831b101500fe18e87510d02146a00ec00310d621d464a80e9003a00fc0eb86790856028e74d80fc807f21ac43a802309b60c743a886e105fa23dc3288679077a08243058332803b000c4358875192a03a401184db032601240388651077a112c2218387003a00fc1ad823d066500fe01f883911b100fe1138f7f073900763ec84268007008c00182891dca007444682f90e1201bc26d80e91e650076001802308ae130c001801d0512008c01f8ee50cfe032438484db1dc6008c38482f9014622641028399066d028e144867f00461c2417c80531e8e0e5c0fc40539ab20cda01fc0030046115c17c80711f6d00760018dcd005a002433c802308ae130c0018ee501921d7c03682f900463edc074803f1de62264363820d0046144434283e5073e259c69c8e751d020074673403f80060a2401f82351e4500fe00182f900461c2419b8397049d00b614487ef0045000e261803f00060b94016805301460344121856708161942068c31d00f2254466d8678814700fc00180530046028c0e487410756090c26184c48147008c26d8053063a2544292850680d71bc424587d50e49014e016803f00060b94261806b014601e40eb8052814701ac016803f0006008c1218679063a3ac401ac6dd006901ae016803f0006130c03580a3063e1944064c3330826211a051c003007e0b94016806b00f207243a0801703ae00247e2802309b60b9c10684c30dba0bec18d8f910ca20ccc7e6819d072e0e6c0518d5f081a042c08381ef1b1d028e6588ca9191a41546604079863a093417e820a80d7008c12186791dd60c8c18e886910961b841d188f7163a0e8420a402d800600fc2618023005a0fe4024806b0f3a075c1ef819e80d7008c121823d032a1e8c18e404980e2449417f82fd0fd100b6001803f098600b4024814f00a70f7c215404980461c14121831d0dc600d617f87dc805b000c01f802300e2449417f802d1f8a090c0fa402d8006008c038912505fe0bf43f487050f4214e40c9803f05ca0b9c26d8f910c360bb4035820d09860c2c1918505163a19441998661047a109c2bd86af09521bcc047845502c60e5c1cd80d100f201247f083270f0e199c3d8834b069a3a5c7508865103a00b424690ab006a028c647402d8e8a3d6c5a64003807e000c01680c906463cb418f86e105fe014c18f89510cfe130c077c4c50045014e6f28fcb037a435433f82d502260764208854d111641b416280530442149c46340538cfe130c029821f0466149c66f8cd919a231ec6738ca908ce18ac5f040538cfe130c05582071a66385473c80531d01032601f802d000603240778007106e005c20883fe82270f7c14e40c98986159c5eb809f067900b600180230e0a032418f86e305fe0bf401640c9804603242f18113063607441604113800632ca029c68900a5032600180078ace1c8c20e40038046048c18f811302463cb406483230cfe0c7c17f842d0ca20a1417e86e1007e37947e588670046136c261829d08523f341718c1d033a0e6c00382130a4e08cc0018cdf029626a463d4213815622fc66f81111b61048e064867f01d2084c3ab828106361e2c09142818cfe0c745a88eae8427032433f84c30046084c36e82fd063619441a8846307561302109c03f01d20324011831d04260a040e6801b0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x292a17ec2730d5a0cec52542fb96ce2dd45b78b7b1d122d7202ec05d0c96076a17cc9e50e9e09e2095c7290256084217bc6610e52135216cc54524410b5668c87bb04e202347f54285850a298a168c26902dd0b163ab84b6848f091c57942b98bd6443214eca8d155a3a24536429397861ab454142858d5a2d9a02acce300aa34da12ac25514610a065f186a918b909f65ba8b6716f20a545b4427394b61ab4597426d8c7a1a0212cc7950b3909563548a18849b27743568a18848f1ddc468854b1511090e121855d0a8622e2121ca230a9622f211fc207156908d65ec8bcf1d162f1a119c9cf0b2e3162113cc690d46318a112c9d10b2e316a110c97f0b2e2a920fcc4b50892161c2c087ff02aa34b4240414f83f2185a063c3e7029d02560638094843f019404682b2843b07cc0fb806484272fac60b8bb905b2316a01ac03517d503ae075801a8417151479d420995660fbc55542078d5a2faa102d09b178507f662786a917b107be0f7891483f31ef468541f58e22217441186070bc235546ea41dd86fe3d12075c4b501d5041e1f281070035076e1f286550035076633c85c883af175406841d3895e08520e8c8d10b2e22720e6d1e1219506ee2f281bb0dd507267e3844d042906d62cf86af0a65069e2cc91ce834734748308698833f192c34c401980322ad20cec0bd1d05065635689a6832724242e38910832314e412a843e831b021441040e581ca181a0c3d177090505fe75b848482eb0dfc622416b826a13a422a858682c7029c5a7414f8bae18bc41686008297305442c8b6a824f1b8c2f641238192318a089c8550366335c41384f0821b17c4083c16b009103f604280870d8d03be5c68ba1180103ae22a83bc81931aa45f540c7818e032460640e9a176124a072cdc50991034634f88f30d3103261e183c717bd031e1e283c7178902c628080531e52113c87740a38b26228a04cc91f0d52254a03dc6e922f1014e00b805280f3475413e407198b2169c618406f865e006a008c4390021019613888fa80a71154794404d85ca10f2024c44b0d3d011623d8582807f114c08640358792305a016c5b50cf60b1a011c39b02b9008621d8aa90d5a2f72003c00711ad00663558c62801b110c1de40078d56254a001c00300461444003832505120be43848ecd046e3b4c1ce837f07123ef402380431e0a3adc07c820d1b9a1d7c0e48087012209b48418f17097a1fbc7f1806f1fa617c4004800d003221ec7048de91c4211040d1401980320c6420387cd12ce2ed47c28e191bf638dc69c825906b900666f18e5d05723992006ce811bea39e415c8e6a800f000c00380470f7e005c00180231f7a3b4c021808501060bb41ce804d072605740e98013032604d414f83e511f5001e0018007008e3cfc0eb8c790dba1b8417e90db018e0f4c30b4007800e003479680031d9a3b4c0218f4f0739003600180071d9a3b4c032400780063bac769804500063b4c7758007001a092c7fb839c801b16ac0014007863a000c7698eeb004608fc12386790f460e74168817f0725000e00382f900461c240018e43051200340ec8775039a3b94072879b097a374400c400d8006001c77280e500460a24395800705f2008c38480031c861dd477280e50512008436a88eb1ee642e41c786df0a5a014c41e88fb0019008600382f900461c240018e430eea3b9407282890f7e1fbc2ba801980de17c4006c6bf0e46159c0298009080625aa003c0030046003400387f903b201ec8228eb1063a1e741d586dd0fb9001e00680030f36006400b802124c23cb45c580070f963a6c7b340218ca2003401680210d020a1401a8071000500d6001839d11b21e6c00c80171fb61f2c3d58212804300340168003073600d401080070f3a018c0e68b088043008c016868100323f24174801705c60a143288003006a1c8c2b380070042338c6fc8d65063a087401f403581d63f0c323402d8006008c3df81d317a20b9c327801709ca191c36e8034801b00340018187002e008c3fc802d05f63cfc3378048805b000c0168071832e1092024c567067a19fc441871f081500b6001800d030e005c016839d11b241340b0817502b60e4c54a8085101e01a2016c003001a061c00b80231d62012438f80171106000c3fc80230ace00b4205833d05ca075c03c4049800600340c385e700463ac43fc8567005a19fc1218f3f0dba1e844a88616805b005c38287ec801b0034001802d063e012403881510d6901c618f8065a09a0e72024c003005a0c7c075800d00ca159c328804908460892032c003005a0c7c072802300a71a0433c866f0f7d00b617e82ff0dba1b8c0018023005a014c39185670fba194404c89510836127c08384cb227e0fe40568b0880a71a0401682ff0dba1b8c00180230f7e1f741fc8678806b09243ee86450cf100b600180eb150e02c432d400d805a00d40018023001a014c45980a30d02106c19e405380060c7c0728023041a1efc17282430cde194401fcfc50e46159c04c803f04e6112c1b890a508fa4184423403f801237e470b8a97209a364482a8e54801b00b418d8035001a0bfc001802300421efa01ac003004603ac54392610f320c7c05883d9075a0b9417682ff0f9e0b1c2d4402d80060c7401186470f3a0c8c07280218dba1b8c32887230ace1f74349895107f2) (ReplayFast.packedGroup 6 0x1cd4082804d02921a7410e813b008a0e5c0998f98829317941e988e71f6e096c134813d8aca1cfa09dc00300ee0e8c2f2806d07a6239c03984dd0e6a041402686c10dde0bdc388885b1d2a218c3eb885d0f6a3edc1df86e70d3a08740228249023604cc01881bb04a63e641bf813b15260bea09dc7b5061604ec4208361103e3f04566413b8c3a0c6c218804e809b1b0426e8fb702762a9c173804d11f504ee09d915b2176060c1248331073904ee10e82491d5a038c0224105874601b41e9807711ce137439a83f2814b060485b406d8e460e8c0368f0b13e201dc6ec85e50e52029408282b3011604ec173823d1702087a09dc06d0bca01dc0528dd907460414159808b03463c2c09d915b1a120f5c3dd83af1f72159c7b480fe82770e8c0368dd900ee02942f281050566021c0a284c313e208341df800305ee087c03483890ace3a8418e834703de38b47278d31211e372a082c3a31e1627c46ec85e5020a456c68481db03a616c2082c2f103e102961d1806d1bb227c403b80a5020a0b9c2f28aa700ca0c041c48ab106d502966ec85e5074602948ad8067010e0aca052c3a31e1627c42f282b3043e022c0524105874601b478589f11bb20414183915a820b0e8c78589f100ee041437581db059609c41c48e10820b01b403b83a30bca000c1df82f70492268419683350dca1bc4267871110ba1fd427b8293020a1c9209ac3450d0d02ee752883e814b04f48cb406d8e4601b2039c3891ae609bc61b406d874617943948077000627c4785806d0cfe01cc1b680a5017605bc14c80d681e703c40b040d785ba008a05dc39b01e2286c0b0812f00b902965c183a3054e34243dd864b0137065c6ff4073800601b41d18f0b077e179417b80f3222201cc1758067013605041cd8567029222dc750885d063a1fd41a2830881370bac78583bf154e268407188b71d4221943fd84f7099e3ca42c184530302023a039c3a305ee0a9c0c18d09073a05d43dd406d87463c2c4f885e50e5201dc33f870700da104403980d71fd60e2486b863f0f7501ce09a8aa10c4101b603b8729000619fc38383a3077e179417b806d004a035c18086e5099e026a036c56700da01dc39485e5000619fc09a869d07463c2c4f882f7008e09cc0cc864b1a323a9410c86cb049a1b2415d406d87463c2c4f885e50e5201dc00182f701e601b41f984c3017604d40528aa705de0e5c55080831a3204ec357863f107e01cc2c140bb9e16035c8cb8179027902962b387290bca04d43418047017622641388d19050e18fc23582171aa235a46a18d4d014a3e8a05dcdff073a02ec78b864b1a3109ce1ce8f170dd504d638383010712465c86b86e50c7e15fc34c412b8e1223e205ac0b5117d035e2f2867f13e20b5435d86bd1fd609c434f407780ee000c17e800b05ce1de203bc07700060bdc0958273026a004c3e080d7069509ce03b812b00060bdc1a0833b067e1bdc388885d0f6a0cec00987708257000c199812b026b0d941a392290ab223ba095c333000601dc09a812b0f8209cc17b834b95820d1c15d92290b2a23c209ac33309da0bdc001833304e61ee437881350f820aea09ac2f7000601dc19982730f722b04388885d10b61fd474a82bb026a0c4c1bc846e867f4994472433380061d1a095c3a307a60db48b1812b04210c9e13c89f10359081619383d30666099c15083970ba105ce2ab820508e611d419f843702e630e219fd0e718ad0cce443801b0a0a1e4a191c3230b2a162c539429d8d5a0a7218ec85d0fea0c72108c3d3110e006c282813117dd07c66ec85e507463c2c4f88065011a0cca09ac13502d61ea41b7837f15f61e32095c5e5025608446ec81f0867b0c2c57f8bdb15c10cce7e683cc864f185c3f88c4286472a4453a8a6117b508161028bce863f16d45c1803f04462fb413282a0863b42cc575431b947e0dd4563431987062e22027c04f14890c2e52586ad15c10c264b0895f07860c7217fc00305fb1f4c2a94077800601dc17e82ff068a2b0217fc0770f1d0bf6001833b067e27aa074c1030d4101de03b915b04b6002c17380e8859f2bac8348afe811302244c44105820a0dec1bc8974820b29041be898480ef041403b4285a4ce2c0a10ac21506f60de444e421591860df444f408986fa022203bc077086a000c17b848b020314a415d408986f6291203bc00300ee19cc00183a300ee26841df82f70dce3a8442e87f50a522104149827306161ab43bf407781121ca433b83a3077e17943738101007e085421981f1050a0c6c18c866b00ee18a2142c5e507460f4c00182f71d42216c2458529057614a474a828522c6084400d8c370e06460a0f8c5e51d1a0b3c0f888fa82030404082c0030cd613aa080c00302020ec43978591063d040617b86f1000614a417f87250d2a0bf41a38ae081131ca433b83a30e1604140448f0b020102262f283d309ba1b04184832301123e4447d4323a25a0112082c7290cee17941d182b301160c8c7858104864719dc38585e507a60c8c184d16306110c8e159808d11f6022c3858f351f21013632180ed002a09c478b804c863f2b6c1a3891a860f019c07e81da82570c1c095431d92ca426c4b14285850a194c139431b970e15645ec431995461564536430b949609044be43098dca1b0474882b304de023447d42ffa45a)) (q (ReplayFast.packedGroup 6 0x974001804d04ce0b9c0dd837b1d4226ac42e8115136906ee026800304ce06ec0268d0f0d5207f48508ea1178626ac5b3885d01be1e9c3fa85770bfa083a133c9a10042040212ec00322da000c0c1423d800608f212cc1c516150936325869a8477255c11d88d6832718dc0c9424383f61e947634195832a25ea11ec5291bde0e0211ac0030f01087e284825d0a0d013e530804e80a7137402940cb8bde032a024c5f10091086626f85a2842f145434040f7860a03da0f1c0e703c5084633187b2840b000c83741f18eb614a20f3c6fb051d05ee14f817a83bb189c669418383062b820e2c6a915c1070e1df84be822b16643548823022906464118b130b422b520c1cb03052a2baa0c0ce950e2a07f41ee8b530ca62d4c18c8c4082e71aa420c85950ab2079c25d83c50b4216942d384711c1a10ba08ac3c9022905662ac81e6829f137469082b502b104f6254917482771abc65b412b87461cf403640d791c20d1412140a78692236a03bcb1306f62732036c3d31069013603680a7009a14e403b893d032223d41e9813a814f01b4026853900ee000c0a4893c80db155c026c18100da013403b812b014e0b9c102861907a6035c14c813d002a221c07c8564827b1d5c00d8613019619fa06bc2e705c60a94108867f167d029e0c0812b00da013403b800305ee1b9c21a80131576029c17682e501ae04f43ad8ea110ba217c41d88410d1a1e445728b590d62176c71d8322827b1c1c0e240d78642137406b856524960f4c39f88e70305035e0168834814f029c6bb801301ad029e208869d014e0f4c30c40a791ce1acc053412b830201b402682f7027a0b9c17582e30c320efc4f88f0b0ec604ac4f280511a120f5c1d7814f02e600b47638580829f01b409e82e7009a000c0a741739d4221743f187f502e5053e1c2834509f904ae0c08077009a01b409e82e70c323c2c26183010712465c09682f117da486c0ee85e30e0e324c0a790d7025618fc0e141dd85ce18644f883e10cfe003c30941c58cee07ec0e281f1061904f609e818180da013403b81dd03020bac033821704230a942f186170e0e0f4c10888e721f6221210bc18103ba178c30b806d05d6019c15282e300ee01344f8827906020e248cb853f1562450a0f8c7070cee07ec91d82e520860fec36241dd80da013403b818105ce0bac171867f00ce184c5a082a504f204743ab413586020e2490184650db23eda053c5bf08b21d0a036c04d00ee01b42f180a7026a0a8430b81dd040a0f4c87d88e70e0e43620eec70713e20f5c1d783ab22fe43ec7df865e826b01dc03681a10c3201dc036804d014e04d400981f0826b01b432e806d009a10d405380770bc6000c17b89f1002609dc0d081dd033201a42b38287026a0aec3648349068a230a09ac1350d9507763838dff073a07740348d9b07ae0ebc1d58fdc83bb3c2c4f8870702c2057424a83d702863f3425a832907561604817865e814f01dc03685e3009a029c15082a70c2e019c0ee83d311ce084487d8707010e366c32f912507f908461338a4683bb27c41eb82f9075e45fa053c07700da068430c807700da01342f180a704220772074c0e91979084603b81f18bc602a4065815883bb01dc0368003009a178c05381a3086a0bdc0ddc9a10575068e338836306f611e20d0c6771f5d032e181827e81531c1c78a827704ea3a9c324808d208214b40d040a78e0e0c046b9919709f63c5455890ea80db013403b806d0152029c1508205054e43ec0658e930cfd032e87d861316822a3c00740a7809a02a403b806d0196029c30b86df0bce1434925813b81ce20d2053c01307a6239c09d80a7008602140cc827502c2039c00d818383e63c4a09dc3d311ce092412881f30c12483c44340cb815201b433f86130eae039c0658bee8153013403b8181054e42ec150813b21f602a209dc13b054d060603b804d02f2000c17b8435091601ca0bcc38924061c24232416f93060d1412c414991ea03e4076406d809a01dc036814905421e0c153867f02de0e747de81530492465c87d416f871e0e24193414980da04f6026800305ee10d43738ea110ba1d6c3b18840820b0d1c4f1406d809a01dc03682a1054e42ec082824921f604ee1c481830739041633f8b4880ff0e24547406d80da2684026807700060bdc21a846500e501b6026807700da01fc15082a721f642ec054c2490cfe2d0417c407f80ee013417b800300da10d44d0807387020aea036c389232e4694153839d015201fa035d0fb151e0cda026c0770746179403683d311ce3edc49e804d00ee1ca41d1806d1bb217941e988e71f6e09b452390410d5e29240ff82f703ba20fa026c04d00ee179403683a307a6239c7db83bf05ee0fcc159813b011a021c04582e711f601a4039806b051a008a035c6f10e22218c3eb885d100e01ac08282350d5a0a74551413b80ee0fcc02685e500da0e8c1e988e71f6e04ec0a482d1027905262f283a30566023447d808702920874410414984de084209dc0770bca01b41d183d311ce3edc17b83f3009a0acc043800300ce456c08286f10e22216c74a813b030a0e741bf80bd0e41041621987bb0d5e041209dc48b0a521bc4388885d100e1c9405e8235099a1ab45514105817a3a5a039c38904de36fa026c0770bca01b41d183d311ce3edc00184dd00e6) (q (ReplayFast.packedGroup 6 0x3b4c05a81c50a0201240a8901c80b300bc067807303be071c02c8017022e04fc1ce8389013214c437e80fd00ed04fe04d81990b1a1c240678059002e071c748808f07ea04fc29084c305e60cb485185ad0d7e12c209fce910a0e0bcc19687bc822f033c01781df00b2005c04d80fe80ef05ec0ed8a8e80b3071c1dc888701ce092a017c09d05ce02740e385f700ee00bc02c80871bfe0e741c4838f022e1b1c04780611b322a3c85283b909ce1a5c7254117838a159c1fa844309ca1c247b484a106561ef423e4087838e3b5403080b7090a120407c8fcc80b303d403980cf0a76158c0708d6e805f01dc04e819300ee01cc04e81c7041a09ec0678e9104aa005c02c8dff073a0e2408b80870122366407e8027080a2a3c2998489027e36dc7438e731c6a364c24c82b1005e012c0b28f54822f01cc04ccf2305e501660e38e9104aa005c230827b019e226477984052072018405b80af127a15942848d3719c6045c02c4077813a033c0ef8099019e01dc38480c5104e218c7508539029103160de8601016617547cd4077838e3a440398099037a033c378819d1bfe24f4750885d10be208c05980ed018a01142f08076833b067437881bd019e43b449e81f4849714e48c680b2833b028406785f7127a15940e6819c83c707ec17485c9038b03e41dc41c383e6071c12540b583ee0b84127402d844600b4598405b85ae3e2c02d40b3837a071c0e1828080e701cc059409d816a0d241a389ea80e701cc00180cf0bee19e40fd91bb013a071431181c701f203ec1dc84e507f2461c2138fb901e212bc1978d65227e1f2a04ec0730bee19e40fd82e70162071c04e82171eb209cc29280f9084e225c01982df03c5085e33c80b10006064e07c83b9030703b4280409d8bee19e404e80b183f6188a04ec00300e6026426d85f70cf246ec1738709037a071c05880f9112e0ee41fc821700ea454429c809b0132033c6ad839d0332192c7df82a305060274286407581363f947dc91730a12161c6ad80748163071c0de84db0bee19e48dd87090006033c07c80fb112e0ee407683f90162085c7dc91510a7212fc04ec3bf231a181a039c073013a018c00185f70aca0b9c8ad8f59038e09cc13a867902eb46ec5478294813b000c067809d0aca24f40ba8347030505d626185f707be064c0f78e5e813b01cc173809b0aca17dc33c91bb0b12143a039c003019e17dc173809d0cf21c1c0fd91bb05260a5429d85f7014605d403983a5068e43020bac53b02ea0ae214ac1fb0e0e0e743d290f0852707ec311856504321c1c14681fb07723a443d285090722162211cc5eb148d027619280210472091414a861b2376027429d8003013200840de80cf01460a4a04ec00305ce083413d85f7127a15940e684890b6e37dc7188ce1055a027442182d6852b17dc33c429385263912024c049079e112c14d848283bf000c0e2c5571d4221740c1834703be247c14a892c81470b341a3859b0146229a04cc5f701320712149c00307010a3e17383e522b62e0c15083bd02ae11446ff8da707390a3600a830303e6299a03bc8230dd235543c8885300ee43b41c042818bee180c30385d705010a2609c83cf089611f2143c063166e35920b5c16b021909fe0d581e083a7074c34c427da36e29ac5734277871616c213ac06304ba2ce2139c219110d09b6429920700f509a604684470372111c251847c84cf459c0a1425f8b6a3f1c31d419f8286057478d82a9033d09760cc819705ce3d64132808f088e26ec4278bbb214a0f6a0efcbd904be301209cc1df163d02b65668173158d00f63668642807713743db88e9007604e476780ad0079096682f84f503d106d67a281b50a3d077e13785d08077137401d8f1083af137422681df1e520efc00a81d70bfd09562b280ed0a1109063558a4a847b3ce4266413b8f9204ec7b041fd83fa162c2c889c483fb30e42cb89be832b06542c5859112f10656548859712ed051e4d7898d15fe2bac581854f07d6169415b81470b99064683e81e082df0edc75040ef8bd62922028c345161500860778289004201441a480b480a303bc028802102de0dec4b6416f851227aa0a6c34511b90146010804d01de0a240a6816f030201441a280cf050a0aea028c0cf00a20aea0c0ca2d068a44620a6c259068a0952077c02105fd01462ac8a0c80430084067804d0ecd00860778003009a00840a68b0a804301340778bdd009a03bc4a3802105ce064402680ef17a6014415d8ea11a1e216c8ad90a1217606040fd824880431bc402680ef17a600844a38724832301340c8804d01de251c02680ef17a60aec75086ad032a219454e881d14d221e40c488d2832319e444440ef8006013407780510a7224f426d821e81df03bc0c8823d09a90646077819106f627144d5837b1d42219440e88630fae21743f1882302e626720c8c00315c23a8442e80ef000608f40c840ef8eaa03ba0ddc1bf1c8903be24580ef009a0aec04cc347013104561a3891c81df000c4c18003038a0aea028c04d022a1da408a804d01de045402681bb00a205361bd89c880a306ec08a89a1009a0aec0108d0f03fa456c17390a100a20a8413e82531d422174432876b0f6a1fd440e8a9306fe0e740c285d304822efc0a689a6848311b44e48241181506ee08a8003009a2c2a08ac7550aae) (ReplayFast.packedGroup 6 0x2c4a051c5d9037e1c4c26e90b5076a10cc17a825723ce444a04bc7b718ee00e4474802702fa4382039c3ef0bee01cc10440898bee002400a407d8dd221544138d55033a2c4200ac02f002a1ba442a8827005e355403e8a79078a29ba017c6e9005e389c557407d837e17e45718fab15ad01ee26e8044809f1edc22681d2805f1ba40b28e27162100565d983c517c9001e001802f002a090401780150bee0d1c0034015802a155c00a802f019e013c0518100809f013c5818015009e01ec017827d00fa033c750885d0fea219440e82bb01120dd404b91970236201c57582b715fd022652080891485025e5648acb011338ac0848cd480fb033c46f88e300fa3a8426985a502f501ee02782f100f6033c750885d002a00bc0448a411f1a28f2044cea110ba0aec1ba8183159101f646188db06ea0aea03dc04f1606013c00a86f4809f005401780cf068e013c03d8117119a233c15d831302dd01ee29b81bf0de23a842f0885d10b61f9c411880703d23a5482f860109ea1754368892302762492027c015005e033c178804f022e1f7c15d404f868e00bc02788cd0b262342027c347019e06fc02789251d4221744118258809f00bc06785930b2a22dc48c86f11d42178442e892b104606d422686011aaa0dfc2ea892901a21c1c0fd8303066d005604482850112013c00a802f068e085403e80a7068e0d1429c80cf037e05940ce807b077e035410885d50a16320436d86e30d1e025c4a481fb01ad025e2a1870f03f622e203ec07d10222712044c04f002a00bc0678097130e02b40448115148625c437885a503121332044c0890575045600a804f019e00bc04b89870c9a0aea056c2150575025e1a38215015a025c0ca82ba815b271449d85910575025e08b858b0b2e2292027c02f009e025c0b9802f068e029e46885591191025e0278015050a14e401780cf068e0de40df80970376059204bc539019e01f449d858f022a086449e88f501aa039c1f1894b026a1764118890080fb15642c5890c809f005401780cf009e01f4750885d012e02b4096813f0b160aec32b80a70d9104fe472834913d104b64f3834911c502b61a2834706f20aec45d858b1179025e18083891ae6465c009812d02623e6470f8707045a17ac2be404f802a00bc06780ad009e292c1a388cf11a2162c2d282bb0a3e3c3c3ef837f09660a24009404f815a005401780cf1d42219440e8097009e0e24009828909662bfc581858b1e85013e00a8097019e3a84432881d10b63a5442e802f064a04fc15d8657009e236c565888f11221f2466a85cb0b4a062c0b3851f057a069209fc015012e2c0c2c58afe816b04340774097819e3a8442d87fd10ba208c3788347037e025c09f8d5509121b6c36f86e321b207ec0bb8934815b00bc06780ad04963a8415d885d1046292c01780cf068e1f7c8dd823a815b00bc0568301232e004c0988a9f0e12136c2d640ad802a033c0568b5902d502b61a3837905762f9c08a858f1275005600a809c80fb01f4461834913a501f61a28347115d005600a853919a63bfc00a85391a420efc669802f019e17dc17880ad00fa091c1258281016a05ce461855d148902d61a387df07de2352056c4dd0a720864139893d158607cc15a81af03b101f617880150a72334c06a8d21077e033c1428347037e417c0b2882b0f5a083c480859511fd01ce0b28b12802b027401780cf0bee005403980ad03463a8415d885d1046075c03e81d1068e07d203ec0cf1d42217441d84dd027e2c4c03e90b50866189412b8ace815b00ec09a4073802a00bc06782f100e602d405688d7068e292a056cea110ba137409f8b1309ba04fc5678257104620ec6178625077e10cc6908cbd0e86039c7f24073802a033c750885d1046137406785f70aca492c13983bf03e60ad430381bd03b1005601780cf0bee01cc01081bd074e1bbc0f0801501da15c465e4073805e033c1788ea110ba218c43288230fc61f5c40e80730576013c05687df147e28ec0b985c0815b3a84432881d10c61f5c42e87e310460de41ba80ad0c3901ce0678ea110ba20ec3da88230de200bc17884dd0e2e092c09f821b047a09b414080731626095c312846915c10a06073870905e213741f183e504e31154289426d8bee1c241d3869d019e01f465e8b13077e2fbc01f85ff023618ec369835f06fe0e740cc91091da607dc124424b84960d1c5228595147d092e46885951195086e01782f1019e1a74378821a847b2b342ca8ac6843713742fb856524960f642ee83bf20fa16fc039808d095e09c423b41f592e2165c52241df847a147a0ddc675033b1ba413641839f1a18720bdc301100905ae3f282ba82cb1aac367413f904607a48ef905e822f1aac1bc81ba816b136c474816b02660f8a04bc82303d2417c06a83bf192101ce388885d1046445c82f8b1280b343dc589402f80060164017405b89b6139c0c18a48805f01cc017809d223a3ef40f1829507220e3c8dd87070546086c2be402f805e0166173809c805f027401782a700e61dca017c09d05ce00bc0a2807304f6033c2fb820d038e01642308063016a09d459c86bf00b61c341dc856709ca1f2c38483e9227d016e29d85631c663a1469b82b1012e016a05acf59038e09cc74885650e1201dc1ce8d6507120e3c0738f33009209e203bc1c70732)))) (q (q (ReplayFast.packedGroup 6 0x3c0c316850c80a710e4390403f800600fc10e883f0b12143201fc6e910a6209436f85d50b1214341df81250c0900de00a8037007e04dc8cb403f81f6014a01bc015006e00ac00386e9007e0e2402987090192214c412805f0107000c2fb80090cf20314444405f8192000c044403f8bee005401b8003000e017c01f863b073a066c0578077060235cc36b867904fe094203bc0030742052202fc5f7006e05da029c5f70aca073201bc4dd2376014c07740158056001c2fb803700be0e241c78391002a0e6403b80830e12136c0d281a3036e0ca46b280e70b59020e1c4838f07220e640c180778e0e07ec2f582c321b2050c371830311ce13640ad8107033e01241fb828e802b001c015805f006e01dc37480070192210443e837f000608342fb83250986034400486790a5e005413d82e7073238bc6d882b120ae1e7c3d7834f0212044403e8cdf037a140a040c303015901de38381fb0bd60cac86c406f8b6e155426180d1087e159473d405f8bee017c03780fb01360b9c0c181fb237620fc05a406f80be17dc03780810e12136c0d18679036e0b9c7ac8d1700ee0e72040c05f00de17dc0c1406f8e0e07ec2f5883f0f4a15f405283e280bf00dc02f86e90192214c41280030bee002433c801505ce0e740cc804304a206f405980d500f9017e38381fb23761e9416e805f0106065c04d815d05ce01a202fc5eb01fe01741ce81990c9616e202ec5eb05da18ec3258d3e806f137401b813501de0ad428080a503f100de01b838f09ba17dc02e81770e1200fc11181a31fc6017c298813303b5017e26e870903460bc4032808102c5017626e803d8bd6356a01bc4dd007a11343ff8037026900f601e809b05ce1a7201ec2f10dd203244298825000617dc01b8177007e130c06880090cf218ec00a8e51033a0e7418f871b030a06f405980d5020100de26e870703f6058415a87a5007e18ec0b9839d00ba066481c8265054500ae003803d00de00ac56c803705e2017c1738f591a2e026c0e380f304f212d4046817d01f2132c3e5405f806e00ac1788ad90006031c38484e31f8e097c2da818f03260e3c02f808e83270e7435f81990c920b4c047418f8b6a3f1c079808f071e063a079c00300bf3c6c0cc805f026603ca0c7c1fb04be3f1c1ce800f0332132c0c78fd502a612020c7c4491585031e01b802b05e21c4c0018193031e2cb45428aed18222fd421c81bf018e2e420c7c593160a31645bb8aa518460bd421c818e832705841c8818d02cb07ec0c9870702ca197a0c9c6df02fb2a7c022416582fa05920c6cf9d095e05961c580fe82c307ec3838243107e2a7c2c1406f800e01bc0c540b980fe07ec8dd800f1f7e14948ba403389b617dc05181650bee07ec26d8709000608140c68032814707ec26d800305ca0ad4139803389b60ad401981a9052e29241fc83bd227a45d2019c0f9006501be01e81bb0006001c2fb806b00f6028c1738003042e070c0f1870d00de0e248cb839d0172064c12840a38e12001c8ee82332356088405183a119a501ae26e82f103a21c2412f816100c60afc7ac8bcd038e239c035416184be1c24178814509ba000c1068649074e058435f822f001219e471b82511b9e38641558fbd097234e20b0c25f09ba07ec1248fbd1da605841ce82971ab5074626e8565087e09cc15a86bf045e072600486791d0906ee003817a82cf0a44690907d07562cc209ec70900060e9c19080d703f604f412480431b36109a09ec1fb0b6a0bb417283970c760b1c007813c807b001c01e816682d7002433c8d6e82cf17dc001802b15b200dc03ac27500e904d60b58167012d01d6178810d07b604d201ec00700ea000c2fb803d09b606ec4e089ad0f6e14840a441bb8e12136c0d1867902f606940db806305ce456c15180771e4506de07c83e5035f47bc08341a58e12136c0d1800303b2078402480f907c5068e18181f31dc606dc200419d8986034433c80091d0203f42c686c682c716d401f863b09b61c24102828102c6094201ec5f7033a27044d6844d007600f20cec0750bee060c0bb41959602311c5b98a9b0bae17120c5cc5b0b1631320c1c6790012159421f8273051a17cc36d80970b6e1554741417d895616fa0bdcc5b0b2a2faa0bbc6790012159421f84c302df034473e40758bee07ec38385eb21b20c0c37182c3237605bc0bd9209135a05dc2da803f0472177431d83f900ea109a0bdc0ef014b17ac1fc844b014905de0fd87070bd643641819209135a148413b41738bd646ec383851308aa03ba0b7c1fb0e0e17ac86c83030dc60b0c00185650a0e142411c80ed1f9a08641d592090bba197c3ff86bb0b7d05ae0e4816791d204cc1f240a5879e0ef203dca9f014a01ea075ccbd01ce0f940754165856a09ca063c665018d04fe1bd89d081bf2b5c5af8a6f133e06fc06f820e82771bec28b411589860f7c2b08114826b3dc413482c91e2104b62eb8007182e316c2c98b170dd217dc29d8c3309a21bfc82887f30ff60d9c5bf8301025a0064113884d0dae0c3c82d412d800e2c5c37481b3062a044a08bc6e910aa214c41387f7162e455c60b4115812a14ec0688e5e805f002401740a783f6000c88e80a70491040642985cf1e3e125a06bc6bf0986002433c822f1d02034662d85af177102b60e38416814f19840de8a1d033a) (ReplayFast.packedGroup 6 0x10c018804b80b6305a018c0130bee2e7437488531e3e21b43fd800300be00c46a5804a80bb000c06180f0809717dc391801909fe41a41e38b9f031e2e62021c5f7045e1afc020c7230ace072201ec20f120900c65768b6b0c822a12011c011000603d4002802b000e1ba42fb822701b6008c13d82e710da1d740218567014e00c439181fb0c3608341928d491aa20ab40f687871f5a1ec43cf834f20ae046201bc03d182d008e00280110056001c01191bb0006159c06d80f50e46012c0a580a91a99008e0038042800b004400385f7006e001400c800300e9001600880070bee001400cc7230ace02541ef80d10986397a002c03700560044011800700061ba42fb8275003221b440e80050082016c4978bff180e04240878cd480b7438c58b4005a37617ac086805b072203e40a18f1b0c9609340028da680b707ec38488e7066d01060158011006e001c2fb800304ea010408e8033000603c2020c5f70032305c0208445007b2c5c37488531e3e21b43fd81170bf6450201bc0230022001c01b800301b603d42fb803d237600ca01ec00301b6138c07a803d00b500de008800301ea008c015800701b600dc02dc7230ace015e06884c31ad100de00180db09f603d401b80430e46159c6a0803f00960b9c040839d06560e32025c6e90bee006442981b31e3e0f1c06f40438006036c07a85f70065010637488531e3e017c43687fb00fa065483490f3037e1ada01bc00301b603d42888683041a3bcc01b861b03f617ac3918567227e35a46a484e7008209ec31188491da60ee46a68c83073e0fe414d801f01263572020c4fb0bd6139c6be8d3d009607ec6a48ef3227e35a430d8899030a000c10686e90bee006408688531e3e017c797859f02da123402180411dae0d5c1274043864a0e441ca819b1aa2024484b40418e1220fc42285131f2242b46d140379de6226400180db09f61b1c01b80870fa240e201bc6e90bee006460b81b910da214c2198b17101a3c7c02f9129128a2a6c0df812880671c8c2b3816a8047001c00885f7022a00440198023000617dc03a4033800e00442b1800301b603d429d80331a8200fc430802b006e03242bc403f925e301c0c489b6806f004400385630006036c07a853b006635044308023005600dc01f8041212236141df812d18cd00fe29d85f7073a0b9c00c8579182d00de2268a9f0b0900ce77988990022001c01185f701420454299839b07320a5436340238022158c29d802b000e1ba42fb80230b6e15540198db300de015c0018275003221b43fd8803101a00dc09d8bf4806f09ac03c8109128900ce01185550dd217dc03781850a76097400c80988047158c29d800301ea036c00ac5b70aaa35b2008c02b000e00540088d732376094c117812118d1004600a802b000e008c0198011000600cc0a485390bee002411386e910da20743868077006e0fbc1df805a806f31644ad91211e76273a008c0070bee089c374822f10da210440e887d0022137432190b50866262c62c895b186201c410589ce806700cc01f8043006e00fa02dc0ed1921010e0fd8003001e016a01fc707051a159410c8e910036030c2844033807e17dc11380330086000c17380b1037a078c3308245143a029c589895b01b2273a021c03303f6010c26d80031dfe1432021c0030bee0efc0c880730cc21722019c06f000603a407188128047001c2fb8015044e00ac374832510a62104417887d004600cc03580110e12136c16e85f70cf2002435f822f1e363654021805d05ce1f0c7ac405d845e1afc001820d0bee1924102852f1c32373c1ac8789079605a45be4011845e0042019c5f700ba028c0198f591a2e071c05c827280bb1c1c146856504e5008e00a8007004600fe2fb80d6805f0a8c15381ab00fd008e003802301360b9c07d869d00dd008e00a8007005617dc11386e910a62094017806f01a2008c17380b103c606f41228661143a029c62c895b021e04246d44023804600de26d80f9065616ea011c4db03f61c1c00787a505ba2fbc52480d507f2109c6cd804300d2008c053402f8bee089c0178167027a078c0588661037a28740728be9078a2eda017c165031a058200ac02b000e005401b805d09f600bc07d802f00ba00fc2fb80538aaa16dc02940999e5e316a02fcb05154a06fc24b4053801219e42b2843f1d0500fe1c880030e0e07ec41f87a501f60952017c05d0bee00fc1bf8399072e017c01780530cf2026407e87d1214a0712029c0531102207462d895d18660b644e8402f80061ba42fb8019005e210443e80531922002433c80d500fa06f41288fbd02fd014e2aa805280bf1c1c0fd85eb058643643718303020e0a4c05283b9016100fe02f805d0bee00fc1738081073a2264779819b09de02bc05b85bd090a12047e68d1d001219e407c8555124e2ee201fc05f00060434017803f0e12136c0d1808381f2006a01fc5f7003200fa017c5f700320efc017405f80061c1c2f5805b0af901762fb803b09ba00f607188e8806f001c01b803d01f601ba01ec037002a00ac003805d007a017c06480030bee002433c8889037a033403e403d80de136c01e405d800e00ac00a803700de01743848082811310cc28940838192000c374885301122094041405d89b61c240fd822d00ba03241ce819b015e093c1248661037a)) (q (ReplayFast.packedGroup 6 0x540078001087e0b9c04d800900420a541bf8023019e3d1428f86af02ca1222011cbdf18a230a4068859503cd008634881768013003c173843f0aca00540a2820d04f6018c7ac8d17035609cc13a8b3902ea1afc76986790012010402a805f045d005600780150042158c07a853b0046075402680db00ad008e0008c2b0076048c6288c2913962c344aa85a70a8a008a010c015001e00840ea9133009a159403781dd004e019a010c015001e00cc0108565038e3a4410f403380f601ba00ac0430a76003c2b182e704f600cc0ea825b00161f4431181b103ee005401c84b51052012c03f827901a60e7409b819a807303d424485b701c235b200ac53b01ea158c06d8015007212d4025c5e5009d00ce29d80f50ac608340008325115200cc6a8861b03f60a546a48391055a07b47d6879f05ae415c0489046808701840008691001e0a4c03d8052807f0d0c5704039845e1afc6b840358ac614ec07a80db1ada352c050803f1a81006600c8a2e8063030449c402986920412009c14d1169003e0078ad50026003c31c401d922a0d1c56a40139772003e007801d24722c0a007c01d013a010c007803500520c040098d7304de179425e4029803a033c2ac8ea110ba00d40218029001e1b9c025803103e2014421a88410b2a00e2028c5b509c6033c750885d0f6a1c247e3825f03260dfc1c78f4509b2016408d8347193a240a018c4e3019e15647508865103a216c74a8c710061012e00e80cf0ab23a84432881d008600a4007804b00a200c602681cb0ab2179439e806500620e3c01c839d030a21e2025c01d019e156401a80430052003c025805183e23a8442d8e9500a2017415d405f868e0162028c58b10120d1c57f404b8e12179439e810d043a1d6407d812b0746050c01b8369066d00d62948043001e1c2400e8559019e0144271803509160aec21a85e50e7a16b4561830104e100d627180cf1d42216c74a86f100521c247e38c71006a46ac398832f07fe03ec8c3863b0095014600e80cf0ab23a8442f85290dce07f415d8051067a0d1c3534051801e13ec02180290a5200742ac80cf03fa0aec750885b1d2a014402ec765153219a41a387c90d622c4a028c01d019e3a84432881d10ba201c3fa805f0e7a159c0a380e101ea05041a38d3d128622ac08f89028097167c0ef40438076007201ec0511461003e00e809d003a003c38381fb007619dc2f1804a80770004348400f803a033c00785590de21c44432807b00760d1c575828b15e9003e00e800f019e1564378871110ca207405e815910ba1fd42b28039008629c4266803b068e0424167403b926e0a2c496403995c20d1c48f400f819e1564378871110ca207442d87fd1d2a218c418800118ba309c248828b222a3cdc26b83e702b207046058c5f06fe31045ee81e50076003c01c401d98b6007c00e8a370002062c2c98c63044a05ec60b83d500c220cc65e8ac3089208ac0aa8fd4803b2c5c51b801d00d2016c01e86ed156a0de455a87090052319c02e925118d246ac035405d89c61c242f2804f156208fc1808089042500f602d853b0dda2ad4619805d182e0de4145888110da0d5401e925080d3007402d86ed00d201cc0f8802900e101ce38484dd0bca04ac39e91ef0a2611543ac407198ce2ad49288c6902f201ae11785db0e922dfa034c54100b6018402ec6ed156a30cc1bc805c80c31594021405d81a208fc58a401d962e28dc02d801d0ab6257200ecab500ba31342d2895d0052081c9288c670df2017c60b85df01ba00743f984331d2a325c3dd405f8bca010c1ea8565035a1cf40d7405d956a0de4376805d189a00a42d288531082319c3c2880110fa1be48e384d707e2034440d8c6918660dfc3578d190e12429409c88e71d4a0cda02ec6ed189a210440c85a512ba3cec4e8405b8002318a01cc0cf036a025c01c837f017500d60a4853909b6033c1ea8c7f006a3f1c63880fb0c7605e4692839d0ada42da025c30d0c2100a638386770bc648ec0fd883d095a012c172863b0d8a03ec1868028809707ec2f187070cee0b0c41e876f0341010e10c840f0d4a426201ec6af0bca31da01bc3d111cd00d6779913f1efd00c655385488003000c000402b88aa074c13b4007918228bc4b782d9144900060008007003d00060008007146d008e1bd8202803f2c5c1a1895c80332c141a1894e802301840474005830e130a000c003000e2c5c00280110032001c1b9800107122dfa000c37b06260dcc18882e704f60834003839d16fe0c048cb91bb02e208bc35f813f026205440a98f991aa6355c6a28001055e08dc43b801f190900660018007162e00141b9801121da001c5bf4011800a000c0038b17000e46ca002c023000a004401580070dd217dc01882e70136089c4298825006a46ec00c81bd007a305c01b810f09e637144ad40378dd2214c41284f101aa000c08981a7077e00dc88080dd124100de03185c3137600dc0af808d04cd00f60de86e910a63c7c001849700ba010c0258551007a43ca025c6e910a63c7c43687fb000606cc8349141077e440401b8b0080872bb41078b6a80330b9c68b8018806b00140038023005617dc113803105ce004422280350006012a01bcf5900c6345c4dd81ab062e057a01ac003022e00dc03e81bd1a2e00d2018c023000a00440158003000e) (q (ReplayFast.packedGroup 5 0xe7200cc20121f61bf401640158e120cb407d865f028612a4298864b08b5004600c81ef01a20054014400580c631d44dd8005093a021417581990b86004459c80e700920f8a00bc0010012001c007867f0bc6002c307801709ce01b407889f10055005e13082870736345a00ac1ef097600fc055400d8046006c16283f7089e049a005c015000200342f18707000e003c00e800b0c2231ac186832d0e69002e00480470002003438385e300160e442be400b8012003c0008007002a003438385e3003a19840058017073a0bac010808b025e03dc50d40218e0e15f2005c4c30a76158400585b70042338473d811103dd005e0008007001a1c1c2f180168027004c48b4021803214ec005806f004a15a200ec0631672005e0cb857c802b00340008007001e00242b2814f002a02740374015a21e09ca006c001000e003c004800d0a76158433f8047002a130c2058797003a05ba00ac0631672018c0cb8a9f0b12057a006c67f16822d5c2b28886800f003c0008021001a00bc01080f5000200cc2f1800d000e1c24007856700562d9400b84e507f23da41de84a701f6356c8518bed0cbe0e7416f80148057159c3918709001e0024785802b0c1e0f0400d832d05d100ce00680210002003c0178007001200040068021006600c42a640338986011c1eb84e50bce0eac1d6867f0e46159c8c3840b03a6107a018c5e7010500360038021001e00040048031001e00042f18709001203d439185670032139c00681cf060607fc06582b50e4e102419b82630a5a14ac8f6837f0d5e1f147ce8ef321f23d1406d400d8bc6139c160801b0dc620a401b83f9001a454407d85bc806319fc00fcabf01f2007a017c9f1004500ae2618c93009a02fc0688d691b96337418a822913d9007e5a0801a800f0084004809d003200c42d380350fea206400f80068043003c00080090042009c2f184db1492040c57440278cfe2d045ab8082802337fc1ce802f071e0042006c3f70019008e2f481cf0c2d008603d800f000216dc00580210e0e159421f87191d06008c130804d00dd008e2f1860f039e291c0818ffe8043002400580010aca16dc33f843f0e5a3a0c067806e8033060400c40158ea61cda005c4890aa900060048001007a016a004c00f0042008c0ea804d0efa008400780090046075402681d50c46096c0f981f7002a002c13c875706022ac427d402380760086007800900b6075431181f301f21d5c19684bc802b17940f5849a8017096c08e82788013003c0048021002a0754026800b05ce096c311806f013607cc0fb82f1096a011413c81330bca00ac00d4021801e00243be80148013) (ReplayFast.packedGroup 3 0x895d000a0ce41a08003162d00060008234800b000c000878116b50006001800f000200145a0800b0e12001c2f18611003e139c03682db0055001e00280090002003c0238b410016009c01885670e46184407c8fcd0036139455f83ab098600448c3840b1cfa074c2b94005801e00240058001000e19fc2f180170046321c02380050986004400685670e46139c66e80f1003635a41fc810b013e004a006c00f000e00040058009002e321c00280230cfe178c38491ef097e039c00d83f9163a0b0400a85b501d600345f680190cbe0b7c7ce82a302ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h56 h63 h64 h66 h69 h75 h76 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5128 u100 100),Z961,Z961⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5768 u112 112),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2582,Z7654,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨(R (R Z1974 u110 110) u118 118),Z6742,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7848,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R Z4819 u76 76) u112 112),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u121 Z1274 121),(R Z5395 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z6898,Z2166,Z2166⟩,(R u57 Z3033 57)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4938,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1565,(R Z5653 u100 100),Z1565,Z1565⟩,⟨(R (R Z2342 u110 110) u125 125),Z7371,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5154 u56 56) u120 120),Z980,Z980⟩,⟨Z1832,(R (R (R Z5799 u56 56) u112 112) u120 120),Z1832,Z1832⟩,⟨Z2620,Z7716,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4739 u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z6811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2771 u125 125)⟩,⟨⟨Z611,(R (R Z4857 u76 76) u124 124),Z611,Z611⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5447 u100 100) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u75 Z2222 75),Z7003,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z817 1),Z5002,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5687 u100 100) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z7462,Z2402,Z2402⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z3818,(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨Z1008,Z5198,Z1008,Z1008⟩,⟨Z1897,(R (R Z5825 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2647,Z7777,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4766 u76 76) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1161 71),(R (R Z5324 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z6854,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z4879 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1404 28),Z5475,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2247,Z7078,Z2247,Z2247⟩,Z3359⟩,⟨⟨Z885,(R Z5034 u124 124),Z885,Z885⟩,⟨Z1717,Z5713,Z1717,Z1717⟩,⟨(R Z2453 u127 127),Z7516,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3611⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1049,(R Z5228 u112 112),Z1049,Z1049⟩,⟨Z1924,(R Z5858 u124 124),Z1924,Z1924⟩,⟨Z2666,Z7810,Z2666,Z2666⟩⟩,⟨⟨Z461,(R Z4790 u76 76),Z461,Z461⟩,⟨Z1209,(R (R Z5370 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u121 Z2119 121),Z6878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4910,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1471 u61 61),Z5533,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7158,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3443⟩,⟨⟨(R Z915 u66 66),Z5074,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u57 Z2525 57),Z7607,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u67 67),(R Z5132 u100 100),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨Z2589,Z7671,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z330 71),(R Z4143 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1084,(R Z5278 u112 112),Z1084,Z1084⟩,⟨(R u7 Z1981 7),Z6773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2735⟩,⟨⟨(R u28 Z558 28),(R (R Z4839 u76 76) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1280 121),Z5404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6926,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨Z771,(R Z4945 u112 112),Z771,Z771⟩,⟨(R u96 Z1580 96),(R (R Z5661 u100 100) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2347 u125 125),Z7385,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z984 28),(R (R Z5169 u56 56) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1836,(R Z5805 u124 124),Z1836,Z1836⟩,⟨Z2629,Z7721,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z362 71),(R Z4745 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5300 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6816,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2789 62)⟩,⟨⟨Z623,(R Z4863 u76 76),Z623,Z623⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨Z2226,Z7022,Z2226,Z2226⟩,Z3319⟩,⟨⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,(R Z5693 u100 100),Z1680,Z1680⟩,⟨Z2408,Z7475,Z2408,Z2408⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),Z5204,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1902,(R (R Z5832 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2652,Z7784,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4772 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5330,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6861,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R Z2877 u127 127)⟩,⟨⟨Z654,(R (R Z4884 u76 76) u112 112),Z654,Z654⟩,⟨(R u28 Z1414 28),(R (R Z5485 u56 56) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2251,Z7103,Z2251,Z2251⟩,Z3378⟩,⟨⟨Z892,(R (R Z5044 u56 56) u120 120),Z892,Z892⟩,⟨Z1729,(R Z5725 u112 112),Z1729,Z1729⟩,⟨Z2472,Z7546,Z2472,Z2472⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3868,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1056,(R Z5252 u100 100),Z1056,Z1056⟩,⟨Z1929,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1929,Z1929⟩,⟨Z2675,Z7823,Z2675,Z2675⟩⟩,⟨⟨Z476,(R Z4795 u76 76),Z476,Z476⟩,⟨Z1220,Z5376,Z1220,Z1220⟩,⟨(R u121 Z2126 121),Z6885,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z714 7),Z4915,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5548 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,Z7163,Z2295,Z2295⟩,Z3449⟩,⟨⟨Z940,(R Z5081 u112 112),Z940,Z940⟩,⟨Z1777,(R Z5748 u124 124),Z1777,Z1777⟩,⟨(R u121 Z2542 121),Z7616,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),Z5138,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1824,(R Z5781 u124 124),Z1824,Z1824⟩,⟨(R (R Z2607 u118 118) u122 122),Z7676,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4259,Z334,Z334⟩,⟨Z1100,(R Z5285 u112 112),Z1100,Z1100⟩,⟨(R u7 Z1990 7),Z6786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2757⟩,⟨⟨(R u28 Z563 28),(R (R Z4843 u76 76) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1299 28),(R Z5410 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2189,Z6953,Z2189,Z2189⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z782 u32 32),Z4955,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1585 96),(R (R Z5670 u100 100) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2358 62),Z7393,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3521⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z989,(R (R Z5180 u56 56) u120 120),Z989,Z989⟩,⟨Z1844,(R Z5812 u124 124),Z1844,Z1844⟩,⟨Z2635,Z7727,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z366 71),(R Z4752 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z6827,Z2024,Z2024⟩,(R u63 Z2836 63)⟩,⟨⟨Z631,(R Z4868 u76 76),Z631,Z631⟩,⟨Z1385,(R Z5462 u124 124),Z1385,Z1385⟩,⟨(R u75 Z2233 75),Z7027,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3326⟩,⟨⟨(R u65 Z849 65),(R Z5014 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z7481,Z2423,Z2423⟩,Z3585⟩⟩,⟨⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R Z1022 u92 92),Z5212,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1909,(R (R Z5841 u112 112) u124 124),Z1909,Z1909⟩,⟨Z2658,Z7789,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4777 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5353 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6867,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z679,(R Z4890 u76 76),Z679,Z679⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨Z2255,Z7124,Z2255,Z2255⟩,Z3386⟩,⟨⟨Z899,(R (R (R Z5054 u56 56) u120 120) u124 124),Z899,Z899⟩,⟨Z1744,(R Z5730 u124 124),Z1744,Z1744⟩,⟨(R Z2479 u64 64),Z7572,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3876,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),Z5258,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1945,Z6577,Z1945,Z1945⟩,⟨Z2686,Z7829,Z2686,Z2686⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z4802 u76 76),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1235,(R Z5383 u112 112),Z1235,Z1235⟩,⟨Z2145,Z6889,Z2145,Z2145⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z733 71),Z4921,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1499 u125 125),(R Z5559 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2316 u61 61),Z7169,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3471⟩,⟨⟨Z944,Z5092,Z944,Z944⟩,⟨Z1790,Z5755,Z1790,Z1790⟩,⟨(R u121 Z2550 121),Z7621,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5145 u56 56) u120 120),Z976,Z976⟩,⟨Z1828,Z5790,Z1828,Z1828⟩,⟨(R (R Z2612 u118 118) u122 122),Z7687,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4667 u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R (R Z5289 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z568 u11 11),(R Z4849 u76 76),(R Z568 u11 11),(R Z568 u11 11)⟩,⟨Z1313,Z5427,Z1313,Z1313⟩,⟨Z2217,Z6978,Z2217,Z2217⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u96 Z798 96),(R Z4977 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5678 u100 100) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u62 Z2365 62),Z7417,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3534⟩⟩,⟨⟨⟨Z163,Z3801,Z163,Z163⟩,⟨Z1000,Z5193,Z1000,Z1000⟩,⟨Z1885,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1885,Z1885⟩,⟨Z2643,Z7769,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z370 71),(R Z4759 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5315 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z6848,Z2035,Z2035⟩,(R Z2848 u56 56)⟩,⟨⟨Z644,(R (R Z4874 u76 76) u124 124),Z644,Z644⟩,⟨(R u28 Z1397 28),Z5469,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2242,Z7036,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u65 Z856 65),(R Z5027 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u112 112),Z7495,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3606⟩⟩,⟨⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1038,Z5218,Z1038,Z1038⟩,⟨(R Z1920 u69 69),(R (R Z5848 u112 112) u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2662,Z7799,Z2662,Z2662⟩⟩,⟨⟨Z452,(R (R Z4782 u76 76) u124 124),Z452,Z452⟩,⟨(R Z1205 u56 56),Z5363,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),Z6872,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1461,(R Z5504 u124 124),Z1461,Z1461⟩,⟨Z2259,Z7146,Z2259,Z2259⟩,Z3413⟩,⟨⟨Z908,(R Z5066 u112 112),Z908,Z908⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R (R Z5735 u56 56) u112 112) u120 120),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u57 Z2512 57),Z7586,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3880,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1075 u69 69),(R Z5266 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1957,Z6725,Z1957,Z1957⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7835,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4809 u76 76),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u121 Z1265 121),(R Z5390 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2159,Z6894,Z2159,Z2159⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4930 u112 112),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u62 Z1518 62),(R (R Z5574 u56 56) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2332,Z7326,Z2332,Z2332⟩,Z3489⟩,⟨⟨Z950,Z5109,Z950,Z950⟩,⟨Z1805,Z5763,Z1805,Z1805⟩,⟨Z2570,Z7628,Z2570,Z2570⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u67 67),(R Z5129 u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5770 u112 112),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2584,Z7661,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4021 u76 76) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1080,(R (R Z5274 u56 56) u120 120),Z1080,Z1080⟩,⟨(R (R Z1975 u110 110) u118 118),Z6744,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2719,Z7849,Z2719,Z2719⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6899,Z2171,Z2171⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z751 71),Z4941,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1566 63),(R (R Z5656 u100 100) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7377,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z981 28),(R Z5158 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1833,(R (R Z5800 u112 112) u124 124),Z1833,Z1833⟩,⟨Z2621,Z7718,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z343 7),(R Z4741 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z6812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z2777 62)⟩,⟨⟨Z615,(R Z4860 u76 76),Z615,Z615⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5450 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2223,Z7010,Z2223,Z2223⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z823 1),Z5004,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5689 u100 100) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z7468,Z2403,Z2403⟩,Z3551⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),Z3821,(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z1009,Z5200,Z1009,Z1009⟩,⟨Z1898,Z5828,Z1898,Z1898⟩,⟨Z2648,Z7780,Z2648,Z2648⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4768 u76 76),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u71 Z1163 71),(R Z5325 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6856,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z651 u69 69),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u28 Z1408 28),(R Z5479 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2248,Z7091,Z2248,Z2248⟩,Z3372⟩,⟨⟨Z887,(R Z5036 u112 112),Z887,Z887⟩,⟨Z1723,(R (R Z5714 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2459,Z7518,Z2459,Z2459⟩,Z3613⟩⟩,⟨⟨⟨Z293,Z3862,Z293,Z293⟩,⟨Z1050,(R (R Z5232 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1925,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1925,Z1925⟩,⟨Z2668,Z7813,Z2668,Z2668⟩⟩,⟨⟨Z462,(R Z4791 u76 76),Z462,Z462⟩,⟨(R u96 Z1210 96),(R Z5371 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),Z6879,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z705,Z4911,Z705,Z705⟩,⟨Z1484,Z5534,Z1484,Z1484⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7159,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3445⟩,⟨⟨(R Z916 u66 66),(R Z5076 u100 100),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1768,(R (R Z5744 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u121 Z2535 121),Z7610,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u67 67),(R Z5134 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1821,(R (R Z5776 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2590,Z7673,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4177 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1086,Z5279,Z1086,Z1086⟩,⟨(R u7 Z1984 7),Z6774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2740 u61 61)⟩,⟨⟨(R u28 Z560 28),(R (R Z4840 u76 76) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1288,(R (R Z5405 u56 56) u120 120),Z1288,Z1288⟩,⟨(R Z2186 u122 122),Z6928,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z776,Z4946,Z776,Z776⟩,⟨(R u96 Z1581 96),(R (R Z5665 u100 100) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2351 62),Z7386,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z5174 u112 112),Z986,Z986⟩,⟨Z1837,Z5807,Z1837,Z1837⟩,⟨Z2632,Z7722,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5301 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6817,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2790 62)⟩,⟨⟨Z625,(R Z4864 u76 76),Z625,Z625⟩,⟨(R u75 Z1379 75),(R Z5457 u112 112),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u75 Z2228 75),Z7023,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3321⟩,⟨⟨(R u65 Z843 65),(R (R Z5009 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2409 63),Z7476,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5205 u56 56) u120 120),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1903,(R Z5833 u124 124),Z1903,Z1903⟩,⟨Z2655,Z7785,Z2655,Z2655⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4773 u76 76),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1171 71),Z5332,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6863,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z2939 57)⟩,⟨⟨Z657,(R (R Z4885 u76 76) u112 112),Z657,Z657⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5486 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2252,Z7112,Z2252,Z2252⟩,Z3382⟩,⟨⟨Z894,(R Z5045 u124 124),Z894,Z894⟩,⟨Z1732,Z5727,Z1732,Z1732⟩,⟨(R Z2475 u64 64),Z7557,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1058,(R Z5254 u100 100),Z1058,Z1058⟩,⟨Z1931,Z6005,Z1931,Z1931⟩,⟨Z2680,Z7825,Z2680,Z2680⟩⟩,⟨⟨Z485,(R (R (R Z4796 u56 56) u76 76) u120 120),Z485,Z485⟩,⟨(R u96 Z1222 96),(R (R Z5379 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2128 121),Z6886,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z719 7),Z4917,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5549 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2304,Z7165,Z2304,Z2304⟩,Z3452⟩,⟨⟨Z941,(R (R Z5085 u56 56) u120 120),Z941,Z941⟩,⟨Z1787,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z7618,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5141 u112 112),Z973,Z973⟩,⟨Z1825,(R (R Z5783 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R Z2608 u118 118) u122 122),Z7677,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4487 u100 100) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1101,Z5286,Z1101,Z1101⟩,⟨(R u7 Z1992 7),Z6787,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2758⟩,⟨⟨Z564,(R (R Z4845 u76 76) u100 100),Z564,Z564⟩,⟨(R u28 Z1300 28),(R (R Z5412 u56 56) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2200,Z6955,Z2200,Z2200⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z783 u32 32),(R Z4959 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1605 u127 127),(R Z5672 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2360 62),Z7395,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3522⟩⟩,⟨⟨⟨Z158,Z3795,Z158,Z158⟩,⟨(R u28 Z990 28),(R (R Z5184 u56 56) u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1871,(R (R (R Z5814 u56 56) u120 120) u124 124),Z1871,Z1871⟩,⟨Z2637,Z7728,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z367 71),(R Z4753 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5308 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,(R u63 Z2839 63)⟩,⟨⟨Z632,(R (R Z4869 u76 76) u112 112),Z632,Z632⟩,⟨(R u75 Z1386 75),Z5465,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u75 Z2234 75),Z7029,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3328⟩,⟨⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5700 u100 100) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,Z7483,Z2438,Z2438⟩,Z3589⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z1911,(R (R (R Z5844 u56 56) u112 112) u120 120),Z1911,Z1911⟩,⟨Z2659,Z7791,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R Z4778 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R (R Z5356 u100 100) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z680,(R (R (R Z4891 u56 56) u76 76) u120 120),Z680,Z680⟩,⟨Z1450,(R (R Z5496 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2256,Z7127,Z2256,Z2256⟩,Z3388⟩,⟨⟨Z901,Z5057,Z901,Z901⟩,⟨Z1746,(R Z5732 u112 112),Z1746,Z1746⟩,⟨(R Z2480 u64 64),Z7576,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3877,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1072 u69 69),Z5260,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1949,Z6713,Z1949,Z1949⟩,⟨(R Z2689 u56 56),Z7830,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4803 u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u57 Z1239 57),Z5384,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6890,Z2151,Z2151⟩,(R u57 Z3020 57)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4923,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u62 Z1507 62),(R Z5564 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2318 u61 61),Z7301,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3472⟩,⟨⟨Z945,Z5098,Z945,Z945⟩,⟨Z1791,(R (R Z5758 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z7622,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3760,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z977,Z5149,Z977,Z977⟩,⟨Z1829,(R (R Z5793 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2613,Z7699,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4699 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5290 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z599,(R Z4851 u76 76),Z599,Z599⟩,⟨Z1322,(R Z5443 u100 100),Z1322,Z1322⟩,⟨(R u75 Z2219 75),Z6986,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4995 u100 100) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5680 u100 100) u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u62 Z2367 62),Z7428,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3545⟩⟩,⟨⟨⟨Z164,Z3803,Z164,Z164⟩,⟨Z1002,Z5194,Z1002,Z1002⟩,⟨Z1893,(R (R Z5821 u112 112) u124 124),Z1893,Z1893⟩,⟨Z2644,Z7770,Z2644,Z2644⟩⟩,⟨⟨Z386,(R Z4760 u76 76),Z386,Z386⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6849,Z2041,Z2041⟩,Z2863⟩,⟨⟨(R Z646 u69 69),(R (R Z4876 u76 76) u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1398 28),(R (R Z5470 u56 56) u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,Z7062,Z2243,Z2243⟩,Z3353⟩,⟨⟨Z859,(R Z5029 u112 112),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5709,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7497,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3608⟩⟩,⟨⟨⟨Z271,Z3858,Z271,Z271⟩,⟨Z1044,(R (R Z5219 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z1921 u69 69),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2663,Z7801,Z2663,Z2663⟩⟩,⟨⟨Z453,(R Z4785 u76 76),Z453,Z453⟩,⟨(R (R Z1206 u32 32) u56 56),Z5365,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2112 121),Z6873,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4899 u76 76) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1464,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1464,Z1464⟩,⟨Z2260,Z7152,Z2260,Z2260⟩,Z3415⟩,⟨⟨(R Z911 u66 66),Z5069,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5736 u112 112) u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u57 Z2518 57),Z7599,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5269,Z1076,Z1076⟩,⟨Z1963,Z6729,Z1963,Z1963⟩,⟨(R (R Z2715 u100 100) u120 120),Z7843,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u75 Z538 75),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u121 Z1268 121),Z5391,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2160,Z6895,Z2160,Z2160⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z745 71),Z4931,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),(R (R Z5578 u56 56) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z7337,Z2334,Z2334⟩,Z3491⟩,⟨⟨Z952,Z5111,Z952,Z952⟩,⟨Z1808,Z5764,Z1808,Z1808⟩,⟨Z2576,Z7632,Z2576,Z2576⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u67 67),(R Z5130 u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1817 u67 67),(R (R (R Z5771 u56 56) u112 112) u120 120),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2585,Z7665,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4023 u76 76) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1081,(R Z5275 u124 124),Z1081,Z1081⟩,⟨(R (R Z1976 u110 110) u118 118),Z6747,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2729,Z7851,Z2729,Z2729⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4824 u76 76) u124 124),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1277 121),(R (R Z5401 u112 112) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6900,Z2177,Z2177⟩,(R u121 Z3058 121)⟩,⟨⟨Z758,Z4942,Z758,Z758⟩,⟨(R u63 Z1569 63),(R Z5659 u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7383,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5163 u124 124),Z982,Z982⟩,⟨Z1834,Z5803,Z1834,Z1834⟩,⟨Z2622,Z7719,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z344 7),(R Z4743 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5296 u112 112) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6813,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z2780 62)⟩,⟨⟨Z620,(R (R Z4861 u76 76) u112 112),Z620,Z620⟩,⟨Z1341,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1341,Z1341⟩,⟨(R u75 Z2224 75),Z7016,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3317⟩,⟨⟨(R u1 Z825 1),(R Z5005 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2404 63),Z7472,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3823,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1012,(R Z5201 u112 112),Z1012,Z1012⟩,⟨Z1899,(R (R Z5829 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2649,Z7782,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),(R Z4769 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5328 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6858,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z652,(R (R Z4881 u76 76) u124 124),Z652,Z652⟩,⟨(R u28 Z1409 28),(R Z5481 u112 112),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2249,Z7094,Z2249,Z2249⟩,Z3373⟩,⟨⟨Z888,(R (R (R Z5039 u56 56) u112 112) u120 120),Z888,Z888⟩,⟨Z1724,(R Z5715 u124 124),Z1724,Z1724⟩,⟨Z2461,Z7533,Z2461,Z2461⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3863,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1053,(R Z5248 u100 100),Z1053,Z1053⟩,⟨Z1927,(R (R Z5863 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2669,Z7817,Z2669,Z2669⟩⟩,⟨⟨Z472,(R (R Z4792 u76 76) u112 112),Z472,Z472⟩,⟨(R u96 Z1213 96),Z5374,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),Z6881,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4913,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z5535 u112 112),Z1485,Z1485⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z7160,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3446⟩,⟨⟨Z917,Z5078,Z917,Z917⟩,⟨Z1771,(R Z5745 u124 124),Z1771,Z1771⟩,⟨(R u121 Z2538 121),Z7612,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5135 u56 56) u100 100) u120 120),Z970,Z970⟩,⟨Z1822,(R Z5777 u124 124),Z1822,Z1822⟩,⟨Z2596,Z7674,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4179 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R (R Z5282 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2741 u61 61)⟩,⟨⟨Z561,(R (R Z4841 u76 76) u100 100),Z561,Z561⟩,⟨(R u28 Z1289 28),(R Z5406 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6940,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z779 u32 32),(R (R Z4949 u56 56) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1582 96),(R Z5666 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2354 62),Z7387,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R (R (R Z5175 u56 56) u112 112) u120 120),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1838,(R (R Z5808 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2633,Z7723,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4749 u76 76) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z2792 62)⟩,⟨⟨Z628,(R (R (R Z4865 u56 56) u76 76) u120 120),Z628,Z628⟩,⟨(R u75 Z1381 75),Z5460,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u75 Z2230 75),Z7024,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3322⟩,⟨⟨(R u65 Z845 65),(R Z5010 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5696 u100 100) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2411 63),Z7477,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1020 u92 92),Z5208,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1905,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1905,Z1905⟩,⟨Z2656,Z7786,Z2656,Z2656⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4774 u76 76),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u71 Z1172 71),(R Z5333 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6864,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z2940 57)⟩,⟨⟨Z663,(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),Z663,Z663⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R (R Z5491 u56 56) u112 112) u120 120),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2253,Z7114,Z2253,Z2253⟩,Z3384⟩,⟨⟨Z895,(R (R Z5051 u56 56) u120 120),Z895,Z895⟩,⟨Z1735,Z5728,Z1735,Z1735⟩,⟨(R Z2477 u64 64),Z7561,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1060,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1060,Z1060⟩,⟨Z1936,Z6029,Z1936,Z1936⟩,⟨Z2681,Z7827,Z2681,Z2681⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4797 u76 76) u124 124),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u96 Z1225 96),(R Z5380 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2131,Z6887,Z2131,Z2131⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z720 7),(R (R Z4918 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5552 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z7167,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z942,(R Z5086 u124 124),Z942,Z942⟩,⟨Z1788,Z5753,Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z7619,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z5142,Z974,Z974⟩,⟨Z1826,(R Z5784 u124 124),Z1826,Z1826⟩,⟨(R Z2610 u122 122),Z7680,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4541 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1102,Z5287,Z1102,Z1102⟩,⟨(R u7 Z1993 7),Z6788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2761⟩,⟨⟨(R u28 Z565 28),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1302 28),(R Z5413 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z784 u32 32),(R (R Z4963 u56 56) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1640 96),(R (R Z5673 u100 100) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2362 62),Z7397,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3524⟩⟩,⟨⟨⟨Z159,Z3799,Z159,Z159⟩,⟨Z997,(R (R Z5187 u56 56) u120 120),Z997,Z997⟩,⟨Z1873,(R Z5818 u112 112),Z1873,Z1873⟩,⟨Z2640,Z7730,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4756 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,Z6835,Z2031,Z2031⟩,(R u63 Z2840 63)⟩,⟨⟨Z635,(R Z4871 u76 76),Z635,Z635⟩,⟨(R u75 Z1387 75),(R Z5466 u112 112),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u75 Z2235 75),Z7031,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3337⟩,⟨⟨(R u65 Z853 65),(R (R Z5018 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,Z7484,Z2440,Z2440⟩,Z3591⟩⟩,⟨⟨⟨Z268,Z3840,Z268,Z268⟩,⟨Z1025,(R Z5215 u112 112),Z1025,Z1025⟩,⟨Z1914,(R (R Z5845 u112 112) u124 124),Z1914,Z1914⟩,⟨Z2660,Z7792,Z2660,Z2660⟩⟩,⟨⟨Z440,(R Z4780 u76 76),Z440,Z440⟩,⟨Z1182,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z6870,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z683,(R (R Z4892 u76 76) u124 124),Z683,Z683⟩,⟨Z1455,(R (R Z5500 u56 56) u120 120),Z1455,Z1455⟩,⟨Z2257,Z7139,Z2257,Z2257⟩,Z3390⟩,⟨⟨Z903,Z5059,Z903,Z903⟩,⟨Z1755,(R Z5733 u112 112),Z1755,Z1755⟩,⟨Z2507,Z7582,Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1073 u69 69),(R Z5261 u112 112),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1950,Z6715,Z1950,Z1950⟩,⟨(R Z2691 u56 56),Z7832,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4806 u76 76) u112 112),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5387 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z6892,Z2154,Z2154⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1509 62),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u61 61),Z7303,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3473⟩,⟨⟨Z947,(R (R Z5099 u56 56) u120 120),Z947,Z947⟩,⟨Z1802,(R Z5759 u124 124),Z1802,Z1802⟩,⟨Z2556,Z7625,Z2556,Z2556⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R Z5150 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1830,(R Z5794 u124 124),Z1830,Z1830⟩,⟨Z2616,Z7706,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z340 7),(R Z4734 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5292 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6807,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z602,(R (R Z4852 u76 76) u112 112),Z602,Z602⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5444 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2220,Z6987,Z2220,Z2220⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z811,(R (R (R Z4999 u56 56) u100 100) u120 120),Z811,Z811⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u62 Z2368 62),Z7438,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3546⟩⟩,⟨⟨⟨Z165,Z3805,Z165,Z165⟩,⟨Z1003,(R Z5196 u100 100),Z1003,Z1003⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨Z2645,Z7771,Z2645,Z2645⟩⟩,⟨⟨Z387,(R (R Z4761 u76 76) u112 112),Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5320 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z6850,Z2052,Z2052⟩,Z2864⟩,⟨⟨(R Z647 u69 69),(R Z4877 u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1402 28),(R Z5471 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2244,Z7064,Z2244,Z2244⟩,Z3355⟩,⟨⟨Z864,Z5031,Z864,Z864⟩,⟨Z1706,(R Z5710 u112 112),Z1706,Z1706⟩,⟨(R (R Z2451 u112 112) u127 127),Z7506,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3609⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1046,(R Z5220 u124 124),Z1046,Z1046⟩,⟨(R Z1922 u69 69),(R (R Z5854 u56 56) u120 120),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2664,Z7806,Z2664,Z2664⟩⟩,⟨⟨Z456,(R (R Z4787 u76 76) u100 100),Z456,Z456⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5366 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2115 121),Z6874,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1469 u61 61),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2261,Z7154,Z2261,Z2261⟩,Z3437⟩,⟨⟨(R Z913 u66 66),(R (R Z5070 u56 56) u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1763 u66 66),(R (R Z5740 u56 56) u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 Z2521 57),Z7605,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5270 u112 112),Z1077,Z1077⟩,⟨(R (R Z1971 u110 110) u118 118),Z6732,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7844,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z4811 u76 76) u124 124),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u121 Z1270 121),Z5393,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,Z6896,Z2161,Z2161⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1520 62),(R Z5582 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z7347,Z2336,Z2336⟩,Z3493⟩,⟨⟨Z956,(R (R Z5112 u56 56) u120 120),Z956,Z956⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5765 u56 56) u120 120),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2579,Z7637,Z2579,Z2579⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u67 67),(R (R Z5131 u100 100) u112 112),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1819,(R (R Z5772 u112 112) u124 124),Z1819,Z1819⟩,⟨Z2586,Z7667,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z322 71),(R Z4033 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5277,Z1082,Z1082⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,⟨Z2731,Z7852,Z2731,Z2731⟩⟩,⟨⟨Z557,(R (R Z4838 u76 76) u100 100),Z557,Z557⟩,⟨(R u121 Z1279 121),Z5403,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6920,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z769,Z4944,Z769,Z769⟩,⟨(R Z1574 u32 32),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7384,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5168,Z983,Z983⟩,⟨Z1835,(R (R Z5804 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2623,Z7720,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4744 u76 76) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5299,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z6814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2781 62)⟩,⟨⟨Z621,(R Z4862 u76 76),Z621,Z621⟩,⟨(R u28 Z1346 28),(R (R Z5452 u100 100) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u75 Z2225 75),Z7020,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3318⟩,⟨⟨(R u1 Z827 1),Z5006,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2407 63),Z7474,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),Z3824,(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z1015,Z5202,Z1015,Z1015⟩,⟨Z1900,(R Z5830 u124 124),Z1900,Z1900⟩,⟨Z2651,Z7783,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),(R Z4770 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5329,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6859,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z653,(R (R Z4883 u76 76) u112 112),Z653,Z653⟩,⟨(R u28 Z1410 28),Z5482,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2250,Z7101,Z2250,Z2250⟩,Z3375⟩,⟨⟨Z891,(R (R Z5040 u112 112) u124 124),Z891,Z891⟩,⟨Z1726,(R (R Z5722 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2463,Z7540,Z2463,Z2463⟩,Z3627⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3866,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1054,(R Z5249 u100 100),Z1054,Z1054⟩,⟨Z1928,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1928,Z1928⟩,⟨Z2674,Z7821,Z2674,Z2674⟩⟩,⟨⟨Z473,(R Z4793 u76 76),Z473,Z473⟩,⟨(R u96 Z1219 96),(R Z5375 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z6883,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z713 7),(R Z4914 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,(R (R Z5539 u56 56) u120 120),Z1487,Z1487⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z7162,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3447⟩,⟨⟨Z938,Z5080,Z938,Z938⟩,⟨Z1773,(R (R Z5747 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z7613,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5136 u100 100) u124 124),Z971,Z971⟩,⟨Z1823,(R (R Z5780 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2602,Z7675,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4257,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1098,(R Z5283 u124 124),Z1098,Z1098⟩,⟨(R u7 Z1987 7),Z6785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1291 28),(R (R Z5409 u56 56) u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6942,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨Z780,(R Z4950 u124 124),Z780,Z780⟩,⟨(R u96 Z1584 96),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2356 62),Z7390,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),(R (R Z5176 u112 112) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1839,(R Z5809 u124 124),Z1839,Z1839⟩,⟨Z2634,Z7725,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z365 71),(R Z4751 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5305 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2825⟩,⟨⟨Z629,(R (R Z4866 u76 76) u124 124),Z629,Z629⟩,⟨(R u75 Z1384 75),(R (R Z5461 u56 56) u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2232,Z7025,Z2232,Z2232⟩,Z3323⟩,⟨⟨(R u65 Z847 65),Z5013,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5698 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2413 63),Z7478,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),Z5211,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1908,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1908,Z1908⟩,⟨Z2657,Z7787,Z2657,Z2657⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4776 u76 76),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u71 Z1174 71),(R (R Z5337 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,(R u57 Z2941 57)⟩,⟨⟨Z678,(R (R (R Z4887 u76 76) u112 112) u124 124),Z678,Z678⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5492 u112 112) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2254,Z7122,Z2254,Z2254⟩,Z3385⟩,⟨⟨Z897,(R Z5052 u124 124),Z897,Z897⟩,⟨Z1743,(R (R Z5729 u56 56) u120 120),Z1743,Z1743⟩,⟨(R Z2478 u64 64),Z7566,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3875,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R (R Z5256 u100 100) u124 124),Z1067,Z1067⟩,⟨Z1937,Z6469,Z1937,Z1937⟩,⟨Z2682,Z7828,Z2682,Z2682⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4801 u76 76) u100 100),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R Z1231 u120 120),Z5382,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2136,Z6888,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u7 Z725 7),(R Z4919 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5556 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2313,Z7168,Z2313,Z2313⟩,Z3470⟩,⟨⟨Z943,(R Z5090 u100 100),Z943,Z943⟩,⟨Z1789,(R Z5754 u112 112),Z1789,Z1789⟩,⟨(R u121 Z2548 121),Z7620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),Z5144,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1827,(R (R (R Z5786 u56 56) u120 120) u124 124),Z1827,Z1827⟩,⟨(R (R Z2611 u118 118) u122 122),Z7683,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4665 u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2764⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1305,(R (R (R Z5415 u56 56) u120 120) u124 124),Z1305,Z1305⟩,⟨(R Z2212 u11 11),Z6976,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u96 Z787 96),(R (R Z4976 u56 56) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u62 Z2364 62),Z7405,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3531⟩⟩,⟨⟨⟨Z162,Z3800,Z162,Z162⟩,⟨Z999,(R (R (R Z5190 u56 56) u120 120) u124 124),Z999,Z999⟩,⟨Z1879,(R Z5819 u112 112),Z1879,Z1879⟩,⟨Z2642,Z7732,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z369 71),(R Z4758 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5313,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z6837,Z2032,Z2032⟩,(R u63 Z2842 63)⟩,⟨⟨Z641,(R (R (R Z4873 u56 56) u76 76) u120 120),Z641,Z641⟩,⟨(R Z1389 u92 92),Z5467,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,Z7032,Z2236,Z2236⟩,Z3351⟩,⟨⟨(R u65 Z854 65),(R Z5019 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R (R Z5703 u100 100) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7486,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3595⟩⟩,⟨⟨⟨Z269,Z3841,Z269,Z269⟩,⟨Z1032,Z5216,Z1032,Z1032⟩,⟨(R Z1919 u69 69),(R (R (R Z5847 u56 56) u112 112) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2661,Z7798,Z2661,Z2661⟩⟩,⟨⟨Z450,(R (R (R Z4781 u56 56) u76 76) u120 120),Z450,Z450⟩,⟨(R Z1203 u32 32),(R (R Z5361 u100 100) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z689,(R (R (R Z4895 u56 56) u76 76) u120 120),Z689,Z689⟩,⟨Z1459,(R (R Z5503 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2258,Z7144,Z2258,Z2258⟩,Z3412⟩,⟨⟨Z905,(R Z5061 u100 100),Z905,Z905⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5734 u112 112),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u57 Z2509 57),Z7584,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1074 u69 69),(R (R Z5265 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1951,Z6716,Z1951,Z1951⟩,⟨Z2696,Z7834,Z2696,Z2696⟩⟩,⟨⟨(R u75 Z531 75),(R Z4807 u76 76),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u57 Z1248 57),(R Z5388 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6893,Z2157,Z2157⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z740 71),Z4929,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1510 62),(R (R Z5570 u112 112) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u61 61),Z7314,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3475⟩,⟨⟨Z948,(R Z5103 u100 100),Z948,Z948⟩,⟨Z1803,(R Z5761 u112 112),Z1803,Z1803⟩,⟨Z2560,Z7627,Z2560,Z2560⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z979 28),Z5151,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1831,(R Z5796 u112 112),Z1831,Z1831⟩,⟨Z2619,Z7712,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z341 7),(R Z4735 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R Z5293 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z6810,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z609,(R (R (R Z4856 u56 56) u76 76) u120 120),Z609,Z609⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5446 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2221,Z6988,Z2221,Z2221⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5000 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5685 u100 100) u124 124),Z1659,Z1659⟩,⟨Z2401,Z7455,Z2401,Z2401⟩,Z3547⟩⟩,⟨⟨⟨Z166,Z3806,Z166,Z166⟩,⟨Z1006,Z5197,Z1006,Z1006⟩,⟨Z1895,Z5824,Z1895,Z1895⟩,⟨Z2646,Z7776,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4765 u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5321,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u56 56),Z6851,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R Z649 u69 69),(R Z4878 u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1403 28),Z5473,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2245,Z7076,Z2245,Z2245⟩,Z3357⟩,⟨⟨Z882,(R (R Z5033 u56 56) u120 120),Z882,Z882⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R (R Z2452 u112 112) u127 127),Z7508,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1047,(R Z5223 u100 100),Z1047,Z1047⟩,⟨(R Z1923 u69 69),(R (R Z5857 u56 56) u120 120),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2665,Z7808,Z2665,Z2665⟩⟩,⟨⟨Z459,(R Z4789 u76 76),Z459,Z459⟩,⟨(R (R Z1208 u32 32) u56 56),Z5369,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2117 121),Z6876,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4909 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1470 u61 61),(R (R Z5530 u100 100) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2262,Z7156,Z2262,Z2262⟩,Z3441⟩,⟨⟨(R Z914 u66 66),Z5073,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5741 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u57 Z2524 57),Z7606,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1078,Z5271,Z1078,Z1078⟩,⟨(R Z1973 u118 118),Z6733,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7846,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z4815 u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5394 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z6897,Z2162,Z2162⟩,(R u57 Z3032 57)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4935 u124 124),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1553,(R (R (R Z5584 u56 56) u120 120) u124 124),Z1553,Z1553⟩,⟨Z2339,Z7364,Z2339,Z2339⟩,Z3495⟩,⟨⟨Z958,(R Z5127 u100 100),Z958,Z958⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5766 u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2581,Z7639,Z2581,Z2581⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
