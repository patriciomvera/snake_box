import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24103 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008922874964869204) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 9371999934020294885434) (lf 32438747504683) (lf 32438747504683)) (node (lf 117112082825364) (lf 7969903258232626429990) (lf 117112082825364) (lf 117112082825364)) (lf 3227925)) (node (node (lf 112710479093893) (lf 963864889532268588) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959840787) (lf 9371981933915436531796) (lf 3959840787) (lf 3959840787)) (lf 122610245099727) (lf 3375457)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 7969660049559096819724) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 837764098019508268)) (node (node (lf 2214846491) (lf 1035951071677956192) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082885) (lf 972888576092618774) (lf 114912724082885) (lf 114912724082885)) (lf 13651140118577370775602) (lf 1144034161448697946))) (node (node (node (lf 1597603) (lf 1035951069798908000) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 131955623329876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108004270019068102) (lf 8560262121186212380714) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3277089)) (node (node (lf 1302673) (lf 139650057699454) (lf 1302673) (lf 1302673)) (node (lf 135252212596902) (lf 9372026971011221946454) (lf 135252212596902) (lf 135252212596902)) (lf 53332689952801) (lf 3457387)) (node (node (lf 10256777031044682629126) (lf 112162401321036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 6494019602851450667020) (lf 125907840311491) (lf 125907840311491)) (lf 132506789404841) (lf 119858848161882)) (node (node (lf 10625756950164884652048) (lf 14362787926) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027448523) (lf 7453277323980437848090) (lf 14027448523) (lf 14027448523)) (lf 17114783927) (lf 1376408))) (node (node (node (lf 882786900221427845) (lf 12080873500) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 123159866671256) (lf 1044939574537420862) (lf 123159866671256) (lf 123159866671256)) (lf 3457325)) (node (node (lf 3288473613) (lf 14228455508) (lf 3288473613) (lf 3288473613)) (node (lf 855786745484361882) (lf 118755510910998) (lf 855786745484361882) (lf 855786745484361882)) (lf 7181492323) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 13691682892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 909808493555646484) (lf 127008023109831) (lf 127008023109831)) (lf 62129856929895) (lf 1080966174479351866)) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (node (lf 1080987069898670284) (lf 8560262112390119358490) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 14093884496544902529118) (lf 102266662223930))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 9372026965513663807564) (lf 7583703057) (lf 7583703057)) (lf 53332690034775) (lf 3490125)) (node (node (lf 14027202705) (lf 1144030864859971668) (lf 14027202705) (lf 14027202705)) (node (lf 140200551866527) (lf 909801896485765128) (lf 140200551866527) (lf 140200551866527)) (lf 128108474425541) (lf 12080840843)) (node (node (lf 18143888236557) (lf 1026937275353432148) (lf 18143888236557) (lf 18143888236557)) (node (lf 129207314800843) (lf 111055640756246) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792662138928) (lf 963882479772155980)) (node (node (lf 100617059360931) (lf 8855392020763685584954) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430134419) (lf 1044928579017981988) (lf 14430134419) (lf 14430134419)) (lf 3482023) (lf 963872585039921210)))) (node (node (node (node (lf 1138821) (lf 1080980469002928212) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 119860458373196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 7969930279830390702118) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 7527046280383705464964) (lf 1035922483570327596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 8486484176279750525014) (lf 12550856883) (lf 12550856883)) (lf 140202699612319) (lf 3514795)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 972854491231731724) (lf 13624729795) (lf 13624729795)) (lf 1108013067185963174) (lf 1008900883859898412)) (node (node (lf 6375596059) (lf 1144039661758300260) (lf 6375596059) (lf 6375596059)) (node (lf 936861435992506508) (lf 972891874627551254) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795) (lf 1144037459983581280))) (node (node (node (lf 1409359877) (lf 1144039659879252068) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 7969849220534656024624) (lf 53332287348821) (lf 53332287348821)) (lf 3162407)) (node (node (lf 1433739) (lf 117659959361622) (lf 1433739) (lf 1433739)) (node (lf 34638576115739) (lf 9371981937213971415130) (lf 34638576115739) (lf 34638576115739)) (lf 1585320401054597152) (lf 3375473)) (node (node (lf 119307817394313) (lf 125356540854372) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840311429) (lf 8560054939110678544396) (lf 125907840311429) (lf 125907840311429)) (lf 131957033582760) (lf 1491079)) (node (node (lf 123705863938193) (lf 15436529766) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972619) (lf 7453340374375221149722) (lf 14966972619) (lf 14966972619)) (lf 1144050110474928310) (lf 119858042962010))) (node (node (node (lf 581639) (lf 1035926880811532316) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (node (lf 12765696389844703002650) (lf 909835983762571334) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391803)) (node (node (lf 5435957257) (lf 15436415078) (lf 5435957257) (lf 5435957257)) (node (lf 1482925) (lf 972868787232243750) (lf 1482925) (lf 1482925)) (lf 15369789603) (lf 3219847)) (node (node (lf 120409073885339) (lf 15033860192) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035945575865442438) (lf 7969849205141493235732) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826572574823) (lf 13691347020)) (node (node (lf 1017911383730471075) (lf 128655343566906) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1080987069898653840) (lf 7453250305681208459296) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114775774) (lf 119858848268378))) (node (node (node (lf 614411) (lf 8412670146501176623132) (lf 614411) (lf 614411)) (node (lf 132503030849705) (lf 8855401042256591503444) (lf 132503030849705) (lf 132503030849705)) (lf 69825498701855) (lf 3539285)) (node (node (lf 1812127763) (lf 1035945573314510934) (lf 1812127763) (lf 1812127763)) (node (lf 1144019321196298414) (lf 7453205256490795139080) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15571132612) (lf 100066028249116)) (node (node (lf 1279039888305635340) (lf 981902378591273046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8634058124478226456714) (lf 972870983906312214) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175136944) (lf 1080976070084001868)) (node (node (lf 8486285992611741450374) (lf 8265123232001670463546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 972888576092618788) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 1080966175351767098)))) (node (node (node (node (lf 1204359) (lf 1026938372986011734) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 128656551526476) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311441748167) (lf 7969786166841337839658) (lf 119311441748167) (lf 119311441748167)) (lf 3162395)) (node (node (lf 253969) (lf 102266662355002) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 8855446079352376918102) (lf 12550824083) (lf 12550824083)) (lf 8265145767599913156766) (lf 3457381)) (node (node (lf 6641530511650192507012) (lf 126455380754476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15235375299) (lf 7969687071156861091852) (lf 15235375299) (lf 15235375299)) (lf 1108012517094375590) (lf 12215287815)) (node (node (lf 10805829787) (lf 954865387798429754) (lf 10805829787) (lf 10805829787)) (node (lf 1695823) (lf 7453205266386399789082) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 92369446961180))) (node (node (node (lf 4630618117) (lf 918826693429919772) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509781) (lf 8560262124484747264048) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 1695879) (lf 131953610522736) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909018) (lf 8486529217773582450784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 123709958062288) (lf 3482023)) (node (node (lf 118757524668552) (lf 12483723322) (lf 118757524668552) (lf 118757524668552)) (node (lf 1026932878448541828) (lf 8191327223218675843084) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13355992209000575549482) (lf 119858982379610)) (node (node (lf 1008894837821505680) (lf 981902378725490774) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62127843418129) (lf 8560172040397571784730) (lf 62127843418129) (lf 62127843418129)) (lf 206716105719896) (lf 128654135984234))) (node (node (node (lf 1188959098322862084) (lf 954863187030343708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 8560289168072744091736) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 10805715085) (lf 954875282463555660) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 972886379418288198) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3441021)) (node (node (lf 120409073868947) (lf 16107602032) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829979623499) (lf 8560262109091584475156) (lf 58829979623499) (lf 58829979623499)) (lf 69826438324303) (lf 14630871130)) (node (node (lf 1368103) (lf 8855355991966666555450) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 7969885240535582031904) (lf 6107619411) (lf 6107619411)) (lf 140204243140798) (lf 128654941290602))) (node (node (node (lf 1663115) (lf 8634040082585348653084) (lf 1663115) (lf 1663115)) (node (lf 132503030800529) (lf 8486511196778003169364) (lf 132503030800529) (lf 132503030800529)) (lf 123710025195735) (lf 3440987)) (node (node (lf 12013756563) (lf 1026943871617892448) (lf 12013756563) (lf 12013756563)) (node (lf 516145) (lf 7969849198544423469064) (lf 516145) (lf 516145)) (lf 57731273252903) (lf 963856091493089308)) (node (node (lf 88521223397517) (lf 1080981570393604182) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388921925) (lf 972881979022753814) (lf 44535388921925) (lf 44535388921925)) (lf 1007735) (lf 1008922874092453972)) (node (node (lf 128104447402121) (lf 8855446063959214129210) (lf 128104447402121) (lf 128104447402121)) (node (lf 1531272257522401300) (lf 7453250308979743342630) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453) (lf 14630977626)))) (node (node (node (node (lf 1335435) (lf 1144031963297857622) (lf 1335435) (lf 1335435)) (node (lf 129204361715875) (lf 123159530176596) (lf 129204361715875) (lf 129204361715875)) (node (lf 135804653068487) (lf 7969903260431649685546) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 647199) (lf 119858848399450) (lf 647199) (lf 647199)) (node (lf 135802505322663) (lf 9371972927815693402198) (lf 135802505322663) (lf 135802505322663)) (lf 9371950412022486253726) (lf 3457383)) (node (node (lf 7822230220957885309060) (lf 9371909854331165917228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55531042086981) (lf 972854491231846412) (lf 55531042086981) (lf 55531042086981)) (lf 7584161895) (lf 1474695)) (node (node (lf 14966579355) (lf 1035930181091246138) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 972862187813240858) (lf 6375989323) (lf 6375989323)) (lf 8523800679) (lf 954848893110747164))) (node (node (node (lf 13221568645) (lf 1026913084487008284) (lf 13221568645) (lf 13221568645)) (node (lf 96768634470540) (lf 128657491050586) (lf 96768634470540) (lf 96768634470540)) (node (lf 123159866687700) (lf 7969903271426765963326) (lf 123159866687700) (lf 123159866687700)) (lf 3244331)) (node (node (lf 7600842271574581133446) (lf 1008908582387449914) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819325083) (lf 972852294557827080) (lf 12819325083) (lf 12819325083)) (lf 123709555343520) (lf 3252619)) (node (node (lf 50031738724379) (lf 1035930180957028410) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687948871) (lf 972858889278242836) (lf 56630687948871) (lf 56630687948871)) (lf 15772434602) (lf 981886982677020730)) (node (node (lf 2617548835) (lf 1144040761404145766) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353741) (lf 909811794506760218) (lf 132506252353741) (lf 132506252353741)) (lf 1007675) (lf 954857689203769388))) (node (node (node (lf 92919001325701) (lf 112160655638556) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 122060489179290) (lf 3227975)) (node (node (lf 11879456905) (lf 981901278274338900) (lf 11879456905) (lf 11879456905)) (node (lf 105015911309487) (lf 118755511091288) (lf 105015911309487) (lf 105015911309487)) (lf 57731139018789) (lf 3359103)) (node (node (lf 8043618171440365453450) (lf 1144026467618766924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509478091) (lf 972862187813158934) (lf 129206509478091) (lf 129206509478091)) (lf 1974385) (lf 15704612970)) (node (node (lf 100616656707747) (lf 8265096210403906191418) (lf 100616656707747) (lf 100616656707747)) (node (lf 14295916739) (lf 8560289137286418513952) (lf 14295916739) (lf 14295916739)) (lf 3252619) (lf 123157517369440))) (node (node (node (lf 80999653353768227677749252) (lf 9372026939125384740892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026295952) (lf 8855464092651374805076) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 140202833862871) (lf 3211615)) (node (node (lf 1243008891726479364) (lf 12081004588) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 175926021586976) (lf 7674755336560062316552) (lf 175926021586976) (lf 175926021586976)) (lf 108203214755541699262988326) (lf 94569275416620)) (node (node (lf 10805813389) (lf 1035947773143072858) (lf 10805813389) (lf 10805813389)) (node (lf 1495239061920104516) (lf 936856480001851414) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1007715) (lf 1008923973604081750)) (node (node (lf 127554691580040) (lf 8634112156672061128762) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307415701) (lf 7453367402570055188518) (lf 119311307415701) (lf 119311307415701)) (lf 3260687) (lf 15704719466))))) (node (node (node (node (node (lf 286739) (lf 1026937273474383956) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 9372026955618059157562) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551593620) (lf 8191264187117543702566) (lf 118761551593620) (lf 118761551593620)) (lf 3293461)) (node (node (lf 112711552835717) (lf 981879288041783340) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 8855491114249139077204) (lf 12282405043) (lf 12282405043)) (lf 140202699612375) (lf 3408225)) (node (node (lf 117110136283283) (lf 7822257251347178405932) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624713411) (lf 882782497342144524) (lf 13624713411) (lf 13624713411)) (lf 127008828350631) (lf 11543863340)) (node (node (lf 2214846487) (lf 1080987067951743072) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 999910174259494934) (lf 112713566560397) (lf 112713566560397)) (lf 2023651) (lf 1026943869671735392))) (node (node (node (lf 7158066364012550996100) (lf 1080987066072694880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 139652204838996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1108007568621101254) (lf 972870985383084074) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3195173)) (node (node (lf 1433745) (lf 102266796572730) (lf 1433745) (lf 1433745)) (node (lf 135252682399910) (lf 8486511200076538052698) (lf 135252682399910) (lf 135252682399910)) (lf 1585320401457315920) (lf 3244399)) (node (node (lf 88520954912905) (lf 116560447832148) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182403) (lf 7010528436916257636364) (lf 125908377182403) (lf 125908377182403)) (lf 132506789388457) (lf 123157383045216)) (node (node (lf 123705863954589) (lf 14631223386) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448519) (lf 7969786158045244817434) (lf 14027448519) (lf 14027448519)) (lf 16577781975) (lf 112161461567564))) (node (node (node (lf 73735) (lf 918833290499686428) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 128657893703776) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 8560181070686570725444) (lf 1794139) (lf 1794139)) (lf 3522861)) (node (node (lf 5435957261) (lf 14362673238) (lf 5435957261) (lf 5435957261)) (node (lf 1532085) (lf 972862190162477082) (lf 1532085) (lf 1532085)) (lf 15504023779) (lf 3473785)) (node (node (lf 85232590957989897410068490) (lf 14228553812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 963883583311200390) (lf 7453232284685629177876) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826572574827) (lf 1144016569262653498)) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322190992) (lf 972862189290061850) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544902529086) (lf 1474712))) (node (node (node (lf 106507) (lf 125354795368476) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 8043744303011894837332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69825498701915) (lf 3391829)) (node (node (lf 7674638256168252833928) (lf 981902377785966678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 140200551833775) (lf 972852292208476168) (lf 140200551833775) (lf 140200551833775)) (lf 127558718603460) (lf 1245323)) (node (node (lf 15944730714125) (lf 1035944474608189524) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314768067) (lf 118753161674774) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792259289136) (lf 981896878281670732)) (node (node (lf 127005875298467) (lf 9371900854828492554298) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 972874282441244708) (lf 14698569923) (lf 14698569923)) (lf 3514795) (lf 981886983549435962)))) (node (node (node (node (lf 1204357) (lf 1144030863786229844) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 123158993305676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151174) (lf 8191327237512327004198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 7527046286980976582794) (lf 1080958479844114476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 9371927891819419615318) (lf 12282388643) (lf 12282388643)) (lf 140202699579599) (lf 3375461)) (node (node (lf 117110136316053) (lf 117659287601196) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161600707) (lf 5903651734897633214476) (lf 14161600707) (lf 14161600707)) (lf 1044962122311188646) (lf 1035922481624170540)) (node (node (lf 4228112407) (lf 1144040761269928038) (lf 4228112407) (lf 4228112407)) (node (lf 114362968260748) (lf 999917870841004054) (lf 114362968260748) (lf 114362968260748)) (lf 1859763) (lf 1053968765970890854))) (node (node (node (lf 2483101701) (lf 1144040759390879846) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 126458199326806) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401685) (lf 8560145030894435418160) (lf 5973401685) (lf 5973401685)) (lf 3211559)) (node (node (lf 1695883) (lf 123157517500512) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 8855491117547673960538) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179345) (lf 3408241)) (node (node (lf 87971199090824) (lf 126456052482150) (lf 87971199090824) (lf 87971199090824)) (node (lf 125908377182341) (lf 7969786150348663422988) (lf 125908377182341) (lf 125908377182341)) (lf 131957033566376) (lf 1491083)) (node (node (lf 123705863905425) (lf 15704965226) (lf 123705863905425) (lf 123705863905425)) (node (lf 14966972615) (lf 7969849208440028119066) (lf 14966972615) (lf 14966972615)) (lf 7986815065) (lf 123156577845344))) (node (node (node (lf 1122439) (lf 1053941279321047068) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844702937114) (lf 8191327257303536304202) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3506491)) (node (node (lf 5436088337) (lf 15704850538) (lf 5436088337) (lf 5436088337)) (node (lf 1482909) (lf 972874284790382640) (lf 1482909) (lf 1482909)) (lf 15772475619) (lf 3375485)) (node (node (lf 102815008776339) (lf 15302295652) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486466157489704943750) (lf 8560145015501272629268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856897103) (lf 14227767303)) (node (node (lf 1315075282931302404) (lf 131953878499386) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1728595) (lf 7969786161343779700768) (lf 1728595) (lf 1728595)) (lf 17114775742) (lf 123157383151712))) (node (node (node (lf 1155211) (lf 8486457122796149047324) (lf 1155211) (lf 1155211)) (node (lf 97318390276241) (lf 9371909876321398472788) (lf 97318390276241) (lf 97318390276241)) (lf 69825364451415) (lf 3424599)) (node (node (lf 10403094675) (lf 1053959971824025686) (lf 10403094675) (lf 10403094675)) (node (lf 1144019321196298398) (lf 909801896485879816) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1892455) (lf 837755301926486044)) (node (node (lf 1279038238836817932) (lf 1008923976355545174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8634058123378647646346) (lf 909823886718533654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132506722107568) (lf 1144026464867303500)) (node (node (lf 8486322024707295297670) (lf 8634058113476532584506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522516036) (lf 999917870841004068) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293449) (lf 1144016570135068730)))) (node (node (node (node (lf 1335431) (lf 1035945572240769110) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 131955086458956) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804653084887) (lf 8560081977201117233194) (lf 135804653084887) (lf 135804653084887)) (lf 3195163)) (node (node (lf 385041) (lf 1474728) (lf 385041) (lf 385041)) (node (lf 6863008549520194945170) (lf 9371954913417183887446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9371954918371161194654) (lf 3506533)) (node (node (lf 7822122132367603810436) (lf 131952938975276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1613893) (lf 8559982881516640485388) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 12215287943)) (node (node (lf 12819112095) (lf 981886985562701882) (lf 12819112095) (lf 12819112095)) (node (lf 6376005711) (lf 7969714100451206758426) (lf 6376005711) (lf 6376005711)) (lf 1040503) (lf 98966516727836))) (node (node (node (lf 2483200005) (lf 954855490448949276) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458380) (lf 123159932829786) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441764505) (lf 8560289146082511536176) (lf 119311441764505) (lf 119311441764505)) (lf 3326247)) (node (node (lf 1433759) (lf 12483625018) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957843482) (lf 9371981940512506298464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 123709958062240) (lf 3506545)) (node (node (lf 118757994471560) (lf 954865387664212026) (lf 118757994471560) (lf 118757994471560)) (node (lf 1026937276495052932) (lf 8560262104693537964044) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13355992207350703931434) (lf 128655075401834)) (node (node (lf 1008894837821472912) (lf 1035945574254035030) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 123709085573325) (lf 7969903251635556663322) (lf 123709085573325) (lf 123709085573325)) (lf 1040507) (lf 139649252262014))) (node (node (node (lf 1188959098322862084) (lf 102265050841116) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 999917871914795096) (lf 122610245001371) (lf 122610245001371)) (lf 3408193)) (node (node (lf 11879456909) (lf 963882481718313036) (lf 11879456909) (lf 11879456909)) (node (lf 8523341883) (lf 972891876976427088) (lf 8523341883) (lf 8523341883)) (lf 15772442787) (lf 3473789)) (node (node (lf 6862900449933387776138) (lf 17047126142) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 58829979639883) (lf 972858890755178516) (lf 58829979639883) (lf 58829979639883)) (lf 110621361578709332567638062) (lf 15033524320)) (node (node (lf 1324083581831888902) (lf 9371864826031473524794) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5839151123) (lf 7969903254934091546656) (lf 5839151123) (lf 5839151123)) (lf 3162371) (lf 139650057568382))) (node (node (node (lf 1155085) (lf 8486529180390187106332) (lf 1155085) (lf 1155085)) (node (lf 797232803100295312) (lf 8855446078252865290324) (lf 797232803100295312) (lf 797232803100295312)) (lf 123710025195727) (lf 3473755)) (node (node (lf 14161240211) (lf 1053965469382164576) (lf 14161240211) (lf 14161240211)) (node (lf 516129) (lf 8560145008904202862600) (lf 516129) (lf 516129)) (lf 61029808136231) (lf 981870490002604060)) (node (node (lf 10537361557) (lf 1144031965176905814) (lf 10537361557) (lf 10537361557)) (node (lf 44535388921869) (lf 999903577189629974) (lf 44535388921869) (lf 44535388921869)) (lf 974947) (lf 1035944471856726100)) (node (node (lf 128104984289417) (lf 8486529196882861523002) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311307530437) (lf 7453277330577507614758) (lf 119311307530437) (lf 119311307530437)) (lf 3162383) (lf 15033630816)))) (node (node (node (node (lf 1597579) (lf 1008926173499752538) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 125358553464916) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571270) (lf 909820590599782442) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522845)) (node (node (lf 81605370723245044590002182) (lf 123157383282784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465887019174) (lf 8855473100950141190230) (lf 104465887019174) (lf 104465887019174)) (lf 1843297) (lf 3359083)) (node (node (lf 1252017190627065862) (lf 8634112148975479734316) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55530505150469) (lf 1044912086343516172) (lf 55530505150469) (lf 55530505150469)) (lf 7584161893) (lf 1474571)) (node (node (lf 14966841503) (lf 1080966177365033018) (lf 14966841503) (lf 14966841503)) (node (lf 7449731147) (lf 7453232287984164061210) (lf 7449731147) (lf 7449731147)) (lf 8523800663) (lf 1008892088639291420))) (node (node (node (lf 10000375941) (lf 810742501396021276) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 1008925627905638552) (lf 8191327250706466537534) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260715)) (node (node (lf 1187857) (lf 1080966176425508922) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 720652914447876108) (lf 12550758555) (lf 12550758555)) (lf 1859683) (lf 3375481)) (node (node (lf 50031738740763) (lf 1053944579466543162) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512300269574) (lf 7453178241490100633620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772237994) (lf 1008908580441292858)) (node (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 123709085556881) (lf 7969930273233320935450) (lf 123709085556881) (lf 123709085556881)) (lf 3113082) (lf 963864888458526764))) (node (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 120410617757850) (lf 3260743)) (node (node (lf 14026940553) (lf 1008922876038611028) (lf 14026940553) (lf 14026940553)) (node (lf 105015911309471) (lf 7453115184498247565320) (lf 105015911309471) (lf 105015911309471)) (lf 1603338648727339076) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 963886880570130516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 120410282221763) (lf 999883785980035094) (lf 120410282221763) (lf 120410282221763)) (lf 62129856913489) (lf 16107266160)) (node (node (lf 127004935774371) (lf 8412670162993851039802) (lf 127004935774371) (lf 127004935774371)) (node (lf 14295916691) (lf 909818389160312868) (lf 14295916691) (lf 14295916691)) (lf 3260675) (lf 131953610391664))) (node (node (node (lf 81000834017446539126980612) (lf 837764099965665324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 9371972926716181774420) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123710025162911) (lf 3277151)) (node (node (lf 86321931657363) (lf 1008905284121002028) (lf 86321931657363) (lf 86321931657363)) (node (lf 1597507) (lf 909801898902110216) (lf 1597507) (lf 1597507)) (lf 128108608643271) (lf 12080971915)) (node (node (lf 10537312397) (lf 1053962171652587610) (lf 10537312397) (lf 10537312397)) (node (lf 1495239061920104460) (lf 1044942872669356054) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1007699) (lf 1035945571368353878)) (node (node (lf 1044931881915957384) (lf 8855473085556978401338) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 118761551708356) (lf 8560172046994641551398) (lf 118761551708356) (lf 118761551708356)) (lf 3293455) (lf 16107372656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035944472729141332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 116561923440716) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 8560199068592405823526) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 6346382602072256233604) (lf 1008900885806055468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 9371999948313946046548) (lf 12148170915) (lf 12148170915)) (lf 122610245099679) (lf 3440993)) (node (node (lf 117108525703317) (lf 8412553061706957799468) (lf 117108525703317) (lf 117108525703317)) (node (lf 14161584323) (lf 909804095509020684) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 954857688331354156)) (node (node (lf 2080595991) (lf 1144037462735044704) (lf 2080595991) (lf 2080595991)) (node (lf 114912724033677) (lf 1044946171204288534) (lf 114912724033677) (lf 114912724033677)) (lf 2023635) (lf 1035951068926492768))) (node (node (node (lf 1089541) (lf 1144037460855996512) (lf 1089541) (lf 1089541)) (node (lf 8633913990596238000266) (lf 119861129461846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1108007568553951430) (lf 1044928579421143082) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227941)) (node (node (lf 1695889) (lf 1491112) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161190) (lf 9371954915616207143002) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401457315872) (lf 3285391)) (node (node (lf 119307817394325) (lf 119858982715482) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 7453250294686092181516) (lf 125908377247941) (lf 125908377247941)) (lf 131957033582820) (lf 139650057461886)) (node (node (lf 123705863954585) (lf 15033876576) (lf 123705863954585) (lf 123705863954585)) (node (lf 14966989007) (lf 8560081968405024210970) (lf 14966989007) (lf 14966989007)) (lf 16577781943) (lf 116559508078676))) (node (node (node (lf 188423) (lf 1008905283047260188) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 8560226106682844512324) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 2214731785) (lf 15033761888) (lf 2214731785) (lf 2214731785)) (node (lf 1532077) (lf 972865488697360416) (lf 1532077) (lf 1532077)) (lf 15772459235) (lf 3506553)) (node (node (lf 87421711769747) (lf 14362771542) (lf 87421711769747) (lf 87421711769747)) (node (lf 1035941177349128326) (lf 7453250299084138692628) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856929871) (lf 13690830855)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (node (lf 1080978823360118928) (lf 7453232291282698944544) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 14093884496544902398014) (lf 112162266873932))) (node (node (node (lf 221195) (lf 126454307012636) (lf 221195) (lf 221195)) (node (lf 97318524526761) (lf 8412679184486756958292) (lf 97318524526761) (lf 97318524526761)) (lf 53332690001999) (lf 3424597)) (node (node (lf 1543675923) (lf 1008923975550238806) (lf 1543675923) (lf 1543675923)) (node (lf 140200551833759) (lf 7453178234893030866952) (lf 140200551833759) (lf 140200551833759)) (lf 15571132642) (lf 774704907143184412)) (node (node (lf 18143888187405) (lf 1053958873117704276) (lf 18143888187405) (lf 18143888187405)) (node (lf 8043708269824413548682) (lf 909818389160312854) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506789224625) (lf 1008918476045942860)) (node (node (lf 127005875364007) (lf 8265105217603160948794) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569875) (lf 1044931877552914468) (lf 14698569875) (lf 14698569875)) (lf 3178761) (lf 1008908581313708090)))) (node (node (node (node (lf 1335429) (lf 981902376712224854) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 125358016593996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038939215151126) (lf 972868786359828518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 7527046286980775231620) (lf 1144008874627416108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 8412724221582542372950) (lf 12282388627) (lf 12282388627)) (lf 140202699579551) (lf 3391845)) (node (node (lf 117108525670533) (lf 119858310889516) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 6272586616372495335436) (lf 15235342531) (lf 15235342531)) (lf 9076843046387410583718) (lf 1080958477897957420)) (node (node (lf 6375596055) (lf 1144042960293183594) (lf 6375596055) (lf 6375596055)) (node (lf 112713499443340) (lf 1044953867785797654) (lf 112713499443340) (lf 112713499443340)) (lf 1728691) (lf 1080992562758418538))) (node (node (node (lf 1409392645) (lf 774711505353801756) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 128657222615126) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288983) (lf 7969903263730184568880) (lf 6510288983) (lf 6510288983)) (lf 3227943)) (node (node (lf 1302663) (lf 125356540756068) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 9371999951612480929882) (lf 32439015923739) (lf 32439015923739)) (lf 123710025179297) (lf 3441009)) (node (node (lf 972865490711117960) (lf 128655075737706) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276964839618) (lf 8560081960708442816524) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61030076604459) (lf 112162400985164)) (node (node (lf 725166411895472272) (lf 16107618416) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1712209) (lf 8191210137324945391642) (lf 1712209) (lf 1712209)) (lf 974937) (lf 125355601100900))) (node (node (node (lf 1368199) (lf 1144013271868620828) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388194831515674) (lf 8560262138778398425162) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522875)) (node (node (lf 5436219409) (lf 16107503728) (lf 5436219409) (lf 5436219409)) (node (lf 1417373) (lf 972881981371777086) (lf 1417373) (lf 1417373)) (lf 15504007363) (lf 3391869)) (node (node (lf 120407194820755) (lf 15436513382) (lf 120407194820755) (lf 120407194820755)) (node (lf 1663051) (lf 7969930269934786052116) (lf 1663051) (lf 1663051)) (lf 62129856897071) (lf 14227767307)) (node (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839167571) (lf 7231979448788838760480) (lf 5839167571) (lf 5839167571)) (lf 140204243140798) (lf 125356406407268))) (node (node (node (lf 1269899) (lf 8634031075386093895708) (lf 1269899) (lf 1269899)) (node (lf 132503030833321) (lf 8486484175180238897236) (lf 132503030833321) (lf 132503030833321)) (lf 105784551419033653416149022) (lf 3359067)) (node (node (lf 12013707411) (lf 1144031964371599446) (lf 12013707411) (lf 12013707411)) (node (lf 1144019321196232862) (lf 7453232278088559411208) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 61029942616135) (lf 10470121500)) (node (node (lf 1279039888305586188) (lf 1026938374865059926) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8634058124478159274122) (lf 972874282441244694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16174940336) (lf 963886877818667092)) (node (node (lf 97318121824393) (lf 9371927876426256826426) (lf 97318121824393) (lf 97318121824393)) (node (lf 1531272257522515988) (lf 1044953867785797668) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149) (lf 14228324436)))) (node (node (node (node (lf 1597575) (lf 1053959970750283862) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (node (lf 135804250415303) (lf 7453340383171314171946) (lf 135804250415303) (lf 135804250415303)) (lf 3244315)) (node (node (lf 647185) (lf 116560313516116) (lf 647185) (lf 647185)) (node (lf 12148162708) (lf 8486529212276024311894) (lf 12148162708) (lf 12148162708)) (lf 9371954918371161129118) (lf 3359079)) (node (node (lf 7822230220957885309074) (lf 8486457131592242069548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 55530505150531) (lf 6272613637970259607564) (lf 55530505150531) (lf 55530505150531)) (lf 62129454243941) (lf 102266662117434)) (node (node (lf 14966595743) (lf 1008908583326974010) (lf 14966595743) (lf 14966595743)) (node (lf 7449747535) (lf 8560009910810986151962) (lf 7449747535) (lf 7449747535)) (lf 974951) (lf 100066028355612))) (node (node (node (lf 9463472261) (lf 963862689703706652) (lf 9463472261) (lf 9463472261)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (node (lf 123709622509721) (lf 7969876249829001691198) (lf 123709622509721) (lf 123709622509721)) (lf 3162411)) (node (node (lf 1695903) (lf 954865386858905658) (lf 1695903) (lf 1695903)) (node (lf 11585104749883086422042) (lf 9371981942711529554020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123709957996704) (lf 3359091)) (node (node (lf 972865490711117960) (lf 981886985428484154) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276964839556) (lf 1044912086746726412) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 129207851638955) (lf 12483387450)) (node (node (lf 1008894837687255184) (lf 1144034164334379098) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 132505178595533) (lf 8191264180520473935898) (lf 132505178595533) (lf 132505178595533)) (lf 1007723) (lf 100067102097452))) (node (node (node (lf 145136138895364) (lf 7822257242551085383708) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 122060489244874) (lf 3522881)) (node (node (lf 14026940557) (lf 1008918477992099916) (lf 14026940557) (lf 14026940557)) (node (lf 8523341855) (lf 999917872787210328) (lf 8523341855) (lf 8523341855)) (lf 8634112179769926238370) (lf 3506557)) (node (node (lf 8043492070650799079562) (lf 1008918478797406284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113813212455107) (lf 855768595756695574) (lf 113813212455107) (lf 113813212455107)) (lf 110621361578709332299202606) (lf 15301959780)) (node (node (lf 10847144907794593103878) (lf 7896161328929044070458) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 8191327234213792120864) (lf 14430150867) (lf 14430150867)) (lf 3187075) (lf 1491096))) (node (node (node (lf 42333143932933) (lf 8855464061865049227292) (lf 42333143932933) (lf 42333143932933)) (node (lf 1080961229026328744) (lf 9371954912317672259668) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202833862875) (lf 3490139)) (node (node (lf 945853788618653843) (lf 1144039660952993892) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4228259873) (lf 7453367386077380771848) (lf 4228259873) (lf 4228259873)) (lf 108203214782563847118798918) (lf 1080949681804935196)) (node (node (lf 88521223348365) (lf 1008926175378800730) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336231399437) (lf 1044939574134423574) (lf 42336231399437) (lf 42336231399437)) (lf 974931) (lf 981902375571374166)) (node (node (lf 96768366002312) (lf 8855464078357723643962) (lf 96768366002312) (lf 96768366002312)) (node (lf 119311307530389) (lf 7969786164642314584102) (lf 119311307530389) (lf 119311307530389)) (lf 3211535) (lf 15302066276)))) (node (node (node (node (lf 1335443) (lf 1144034162321113178) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 126458065109076) (lf 129205167022243) (lf 129205167022243)) (node (lf 999917878962176198) (lf 7969930282029413957674) (lf 999917878962176198) (lf 999917878962176198)) (lf 3211553)) (node (node (lf 1187979) (lf 125356406538340) (lf 1187979) (lf 1187979)) (node (lf 1107989974220161190) (lf 9371981935014948159574) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690018385) (lf 3391851)) (node (node (lf 10256777031044682629126) (lf 102266796671034) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042021381) (lf 7453232280287582666764) (lf 55531042021381) (lf 55531042021381)) (lf 132506789404901) (lf 1474699)) (node (node (lf 1318945) (lf 13691699276) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 7969741122048971030554) (lf 7449731143) (lf 7449731143)) (lf 17114783975) (lf 94569275523116))) (node (node (node (lf 13221601413) (lf 100067639001116) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (node (lf 119311374647448) (lf 8560262132181328658494) (lf 119311374647448) (lf 119311374647448)) (lf 3309867)) (node (node (lf 1140957193) (lf 1144016571208810554) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276699) (lf 972854493581082636) (lf 105015911276699) (lf 105015911276699)) (lf 6913040483) (lf 3408249)) (node (node (lf 50031738707987) (lf 1080966177230815290) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736546106338197510) (lf 7969687075554907602964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207784521898) (lf 1035930178205564986)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (node (lf 132505178579089) (lf 8560226083593100328986) (lf 132505178579089) (lf 132505178579089)) (lf 2089087) (lf 1008900884732313644))) (node (node (node (lf 684626317392527492) (lf 117658213859356) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 8634112166567665778764) (lf 1450033) (lf 1450033)) (lf 999919527894007962) (lf 3342663)) (node (node (lf 11879587985) (lf 1026937274548125780) (lf 11879587985) (lf 11879587985)) (node (lf 140200551866551) (lf 7453151213295266594824) (lf 140200551866551) (lf 140200551866551)) (lf 1603338648727339044) (lf 3408255)) (node (node (lf 1286173) (lf 981901279079645268) (lf 1286173) (lf 1286173)) (node (lf 129206375243971) (lf 909815090625380374) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849) (lf 17046790270)) (node (node (lf 100617059377319) (lf 8486457139288823463994) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698602707) (lf 909820588183601188) (lf 14698602707) (lf 14698602707)) (lf 3293443) (lf 12483493946))) (node (node (node (lf 112710479126669) (lf 11544100908) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 8634112170965712289876) (lf 1466419) (lf 1466419)) (lf 140202833862863) (lf 3318163)) (node (node (lf 99516071190675) (lf 1026919682630516780) (lf 99516071190675) (lf 99516071190675)) (node (lf 4765294659) (lf 8191327221019652587528) (lf 4765294659) (lf 4765294659)) (lf 128108608643239) (lf 1376395)) (node (node (lf 720662262378037388) (lf 1144034164200161370) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 909835981346619414) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 811091) (lf 1008926172627337306)) (node (node (lf 127555161366664) (lf 9371981919621785370682) (lf 127555161366664) (lf 127555161366664)) (node (lf 118761551708308) (lf 7453376409769309945894) (lf 118761551708308) (lf 118761551708308)) (lf 3178773) (lf 17046896766))))) (node (node (node (node (node (lf 1106053) (lf 1053958871238656084) (lf 1106053) (lf 1106053)) (node (lf 58827831861283) (lf 117661435084876) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232775721031) (lf 909818391576526886) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 7526974222789667537028) (lf 1026915284315570220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 9372026969911710318676) (lf 12148170899) (lf 12148170899)) (lf 140202699612367) (lf 3490145)) (node (node (lf 99516071190661) (lf 112161729380396) (lf 99516071190661) (lf 99516071190661)) (node (lf 15235326147) (lf 936825693675896844) (lf 15235326147) (lf 15235326147)) (lf 1108013067185963206) (lf 981879286095626284)) (node (node (lf 4228112411) (lf 1035953270701211748) (lf 4228112411) (lf 4228112411)) (node (lf 114362968260804) (lf 111058056986646) (lf 114362968260804) (lf 114362968260804)) (lf 2023603) (lf 1053965467436007520))) (node (node (node (lf 872488965) (lf 1035953268822163556) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 123159664394326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777753) (lf 7453340386469849055280) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 1302667) (lf 116560447733844) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (lf 1585320401457250336) (lf 3342703)) (node (node (lf 119307280490633) (lf 123157517598816) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289221) (lf 7969759128750899150860) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542568) (lf 102266796335162)) (node (node (lf 123705863938201) (lf 15302312036) (lf 123705863938201) (lf 123705863938201)) (node (lf 13893198023) (lf 7231979445490303877146) (lf 13893198023) (lf 13893198023)) (lf 16577650871) (lf 117659019706454))) (node (node (node (lf 319495) (lf 1026919681556774940) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844703002698) (lf 1044942873072304196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3359035)) (node (node (lf 3288473609) (lf 15302197348) (lf 3288473609) (lf 3288473609)) (node (lf 1532061) (lf 909818392448942118) (lf 1532061) (lf 1532061)) (lf 15369789635) (lf 3187075)) (node (node (lf 120407060603027) (lf 14631207002) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035945575395639430) (lf 7969786154746709934100) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856929839) (lf 13690830859)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (node (lf 1080987069898670224) (lf 7969741125347505913888) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 14093884496544365527102) (lf 116560313385044))) (node (node (node (lf 352267) (lf 131951865233436) (lf 352267) (lf 352267)) (node (lf 132503030849709) (lf 8486466160781729382484) (lf 132503030849709) (lf 132503030849709)) (lf 69825498701911) (lf 3490133)) (node (node (lf 1812111379) (lf 1026938374059753558) (lf 1812111379) (lf 1812111379)) (node (lf 860289795624386718) (lf 7969687068957837836296) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369781444) (lf 98966516621340)) (node (node (lf 1279039888305635348) (lf 1144030865665278036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8634004080183119200394) (lf 909820588183601174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175136976) (lf 1035940073810214988)) (node (node (lf 6715398561535624495238) (lf 8855401027962940342330) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043744303020015894674) (lf 972881979022753828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529) (lf 1035930179077980218)))) (node (node (node (node (lf 1597573) (lf 1008923974476496982) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 126457528238156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610110882003) (lf 7453277332776530870314) (lf 122610110882003) (lf 122610110882003)) (lf 3326231)) (node (node (lf 139275) (lf 12215287976) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 8486511197877514797142) (lf 12550824099) (lf 12550824099)) (lf 9371954918371161194702) (lf 3424613)) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 7453178237092054122508) (lf 14161633475) (lf 14161633475)) (lf 1108013067185733798) (lf 1144008872681259052)) (node (node (lf 6375858207) (lf 12483739706) (lf 6375858207) (lf 6375858207)) (node (lf 114362968211596) (lf 118754638495766) (lf 114362968211596) (lf 114362968211596)) (lf 135255098540210) (lf 1144042957541720170))) (node (node (node (lf 2483134469) (lf 11275567132) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 131955757547606) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288981) (lf 8191327243009885143088) (lf 6510288981) (lf 6510288981)) (lf 3260711)) (node (node (lf 1433735) (lf 126456052383846) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909034) (lf 9372026973210245202010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123710025113761) (lf 3457393)) (node (node (lf 118757994471572) (lf 139650192015486) (lf 118757994471572) (lf 118757994471572)) (node (lf 954875284410613892) (lf 7969849200743446724620) (lf 954875284410613892) (lf 954875284410613892)) (lf 13355992209000575549514) (lf 117659959124054)) (node (node (lf 1008894837821505688) (lf 17047142526) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 62128917192781) (lf 8560145018799807512602) (lf 62128917192781) (lf 62128917192781)) (lf 860249) (lf 126455112728678))) (node (node (node (lf 1630343) (lf 12215091228) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 972888577569128522) (lf 122610245066955) (lf 122610245066955)) (lf 3277119)) (node (node (lf 9731940489) (lf 17047027838) (lf 9731940489) (lf 9731940489)) (node (lf 102266662387868) (lf 936856482887630916) (lf 102266662387868) (lf 102266662387868)) (lf 15504007331) (lf 3416479)) (node (node (lf 120409073901723) (lf 15704948842) (lf 120409073901723) (lf 120409073901723)) (node (lf 50033081294923) (lf 8191327227616722354196) (lf 50033081294923) (lf 50033081294923)) (lf 69826438324327) (lf 14228217940)) (node (node (lf 1315106069256880132) (lf 7822338323837052616762) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107603027) (lf 7969849211738563002400) (lf 6107603027) (lf 6107603027)) (lf 17114579134) (lf 126455918035046))) (node (node (node (lf 1400971) (lf 8043744272225569259548) (lf 1400971) (lf 1400971)) (node (lf 132503030833297) (lf 9371927890719907987540) (lf 132503030833297) (lf 132503030833297)) (lf 105785658228184424395685918) (lf 3391835)) (node (node (lf 14161191059) (lf 1008926174573494362) (lf 14161191059) (lf 14161191059)) (node (lf 9371806279240076607646) (lf 7453250292487068925960) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 61029942616103) (lf 954848892238331932)) (node (node (lf 88521223397525) (lf 1035945574119817302) (lf 88521223397525) (lf 88521223397525)) (node (lf 1679437) (lf 909831583300042774) (lf 1679437) (lf 1679437)) (lf 132506722107568) (lf 981901276328181844)) (node (node (lf 128104984289447) (lf 8412724206189379584058) (lf 128104984289447) (lf 128104984289447)) (node (lf 1531270608053633044) (lf 127550731649060) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301) (lf 14362542166)))) (node (node (node (node (lf 1204363) (lf 1080981568514555990) (lf 1204363) (lf 1204363)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (node (lf 122609976631495) (lf 8560172049193664806954) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 385055) (lf 117659825143894) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 8855464093750886432854) (lf 105015642841255) (lf 105015642841255)) (lf 9371954918370892693662) (lf 3408231)) (node (node (lf 7822230220957683957892) (lf 9371900847131911159852) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55531042021443) (lf 7969714092754625363980) (lf 55531042021443) (lf 55531042021443)) (lf 7047274597) (lf 1474567)) (node (node (lf 12819095707) (lf 1026922981836488762) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 909811792090529818) (lf 5302214727) (lf 5302214727)) (lf 974935) (lf 10470227996))) (node (node (node (lf 10000343173) (lf 1008898685977493532) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 126458467762266) (lf 11879686285) (lf 11879686285)) (node (lf 123709622493337) (lf 8560172060188781084734) (lf 123709622493337) (lf 123709622493337)) (lf 3195179)) (node (node (lf 1695919) (lf 963872586113663034) (lf 1695919) (lf 1695919)) (node (lf 12819325099) (lf 9372026982006338224234) (lf 12819325099) (lf 12819325099)) (lf 1013431976446263456) (lf 3473779)) (node (node (lf 1269787) (lf 1008908583192756282) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 909808493555531796) (lf 1630279) (lf 1630279)) (lf 15772434634) (lf 918836587893719098)) (node (node (lf 1335331) (lf 1144039661892517988) (lf 1335331) (lf 1335331)) (node (lf 132506252353743) (lf 8560199061995336056858) (lf 132506252353743) (lf 132506252353743)) (lf 1007707) (lf 11543969836))) (node (node (node (lf 145136608681990) (lf 8412553052910864777244) (lf 145136608681990) (lf 145136608681990)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 122060489244826) (lf 3547567)) (node (node (lf 10805715081) (lf 963886879764824148) (lf 10805715081) (lf 10805715081)) (node (lf 11732696719070832476190) (lf 1044953869060997208) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1876069) (lf 3539325)) (node (node (lf 8043618172539944263818) (lf 1026932877306921036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 120410416455883) (lf 909811792090447894) (lf 120410416455883) (lf 120410416455883)) (lf 110621361574202983892762670) (lf 15436177510)) (node (node (lf 1324114368627269638) (lf 8043735281518988918842) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14698586323) (lf 8560262115688654241824) (lf 14698586323) (lf 14698586323)) (lf 3195139) (lf 112162401091660))) (node (node (node (lf 42334217805837) (lf 9371981903129110954012) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026328720) (lf 8486529211176512684116) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123710025162959) (lf 3539291)) (node (node (lf 1220629) (lf 1144042959487877226) (lf 1220629) (lf 1220629)) (node (lf 401441) (lf 7453376393276635529224) (lf 401441) (lf 401441)) (lf 108203214782563847118798886) (lf 1144000076588236828)) (node (node (lf 10805813397) (lf 1026940573888315482) (lf 10805813397) (lf 10805813397)) (node (lf 44535388872717) (lf 909834881834975254) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 981902375839809622)) (node (node (lf 127555161366694) (lf 9371972912422530613306) (lf 127555161366694) (lf 127555161366694)) (node (lf 117112149942421) (lf 7453340380972290916390) (lf 117112149942421) (lf 117112149942421)) (lf 3244303) (lf 15436284006)))) (node (node (node (node (lf 1597587) (lf 1026943870544150624) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 128657088397396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1108007568621101266) (lf 8191327239711350259754) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244321)) (node (node (lf 1187975) (lf 128654941421674) (lf 1187975) (lf 1187975)) (node (lf 135252682399922) (lf 8855491115348650704982) (lf 135252682399922) (lf 135252682399922)) (lf 53332690018337) (lf 3441003)) (node (node (lf 1252047977422446598) (lf 1491124) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 117111747289283) (lf 7969741114352389636108) (lf 117111747289283) (lf 117111747289283)) (lf 128108608659625) (lf 117659824906326)) (node (node (lf 6509830173) (lf 14228570196) (lf 6509830173) (lf 6509830173)) (node (lf 7449862223) (lf 7453250302382673575962) (lf 7449862223) (lf 7449862223)) (lf 17114783959) (lf 102265856917562))) (node (node (node (lf 13221666949) (lf 837768497206870044) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (node (lf 123159866687640) (lf 8560289153779092930622) (lf 123159866687640) (lf 123159866687640)) (lf 3326251)) (node (node (lf 2214731789) (lf 13691584588) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 972858891627593748) (lf 105015911211163) (lf 105015911211163)) (lf 7181475939) (lf 3424633)) (node (node (lf 85231410240267290920763402) (lf 1144016572014116922) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 7969714097152671875092) (lf 127008023044291) (lf 127008023044291)) (lf 129207784521898) (lf 1053944576715079738)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353681) (lf 8191327230915257237530) (lf 132506252353681) (lf 132506252353681)) (lf 69826438225983) (lf 12215287960))) (node (node (node (lf 756683911430455428) (lf 119857237147676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703085) (lf 8855473095452583051340) (lf 7583703085) (lf 7583703085)) (lf 1826911) (lf 3457357)) (node (node (lf 14027071633) (lf 1053958872312397908) (lf 14027071633) (lf 14027071633)) (node (lf 140200551866543) (lf 7969660047360073564168) (lf 140200551866543) (lf 140200551866543)) (lf 1603336999258325028) (lf 3506559)) (node (node (lf 18143888236565) (lf 1008922876843917396) (lf 18143888236565) (lf 18143888236565)) (node (lf 129207314784459) (lf 972865486348091414) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792662138960) (lf 954875280517398604)) (node (node (lf 127005875314855) (lf 8634031091878768312378) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134467) (lf 972870983906312228) (lf 14430134467) (lf 14430134467)) (lf 3318163) (lf 954865385785163834))) (node (node (node (lf 112711552868493) (lf 954857690277511212) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 8855473099850629562452) (lf 3959840803) (lf 3959840803)) (lf 140202833862815) (lf 3342687)) (node (node (lf 117108257235091) (lf 12215222316) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 8560262102494514708488) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 131952670761072)) (node (node (lf 1302559) (lf 1026943872423198816) (lf 1302559) (lf 1302559)) (node (lf 1495239061920055308) (lf 936859778536783894) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 679987) (lf 1053962168901124186)) (node (node (lf 1400875) (lf 8855491099955487916090) (lf 1400875) (lf 1400875)) (node (lf 972894631594852500) (lf 7674755353052736733222) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157) (lf 1144026465739718732))))))
set_option maxRecDepth 524288 in
private def p24103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47e022811e8237011408d468f875e0de2107c067041d17062d985c0855f16e4157444d8b6e1132224c5b708910ad62dc82b4856716e415942b18b720ac22e1c5b30b85171e2d985c68cd71b0433546898d821a3a32bc6cf0d99189635c86248c031ae430045f38d8e17ca2e9c6c70ba5195632b86548c9b195c32646438cae190a30dc6570c351a1e34486868ceb1a2433a46678d12199a330c6890cc1186634486188d371ac435046998d621a6232fc6b10cbd1a4635886908d2b1b6c34d467f8db61a52328c6510d4d19f6328867e8c4f19f4313467b8d4a19ea310c6a50c41188e36486228b771b5c2dd46d18daa16ea366c6cd0b751b2e36585ba8d6f1b4c2dd45dd8da216ea2c0c6b70b0100162ee80048bb7176c00245d38ba6001267ec0471a09335e074804519ad33ae0268cea99f716dc67d45c58b661712110c06f044132860378ca098e7013c6394c7f81b631fa1b2c07106c90236035808c811301ac04441e7809a079a1b3c07106cd0dae038836a83d701340f541e9809a07a2113c06f044d087e037821e844701bc1114c6980de31a2112c06f04490d160278344810f01ac043408580d60212045c06b01150556036815482a701b40a9415980da05621a3c04f068d0d2602783488687013c1a14c918612324262dc04d18b533660ba8123184d033e01a80cf00b9331626880228c831ac43204c2781a206b230bc067030e0aac30b813e982b33f45fb8c27175230545b780e9030a08fc0238cc519b218ba67ec2f117422fcc6078b6b00ca0aac12581bd041e18e4304c6b90c1233f2689c051168533f60c3804719f9193e033820f03762f6a16bc64f05ad0d2e027834a8c2f185c1074ced892a125c31dc3dd08b5185e31d86168c231b1c3084631800a33b43184d1181ca046a687c06d0332343202fc04b00bd31de07580228bf300e463b409b8bf2026a30ac0470c2934360708d0b874a02e2661c0431985342643d82d31119341e25684209a0b09146624d0380de094405c436980e20da2137c26f01710db6038836c9a0303a40904cff8a8229622f9c5f30135193e327809a99ab159413c464f8bf21a94327461581d2061403382ab027e33f466e86148baf001404d8cd50bad18f633e863c8cbb194432e45f58bea026a67ec0e902350826155820899f70f44230844899f309541764cf780ce082267ac25304e533ce36e86498d9e1922678ccdd0c3d18ee352863a99df18f433e85f099db19f42ee4ceb84a6079a66dc5bb0d7a1b3c36645e38bc6199a337c6cf0cdd1afe36086be8bf717ec04d46638d9e198a660c1dd053931ae0ef829c8b8b166c23385c48db3034466046478db61b6465a45f7819e17da31bc20b0136335431b46358d8e18d2316c6b90c5917a635c85e88243011404d8cdb0241191636d86468bdb1b242f642638c8a098a35ac5810b7631ac35a4ce999ca1712673ccb519cb16ec63586d899a31604668868a83ab019c02381bd03aa082c3158c978d9218da32cc04703a917de0358035010917662fb809a8bab1ae432c41d5837a0752028c037192d000602280c7013617cc2fb85d50bb2179430480510002046a671c07119c30e8405c4cdf99b6026a66ec6b90c11336e30486b90bed336627f811a998301ac0ba8cc08c0b1b1c3024cc380a2026c66185e499af061408d405d80960172314c6c70c51184e364861299ab1b242fa415780da055a305c60b0d4a18ba669c6050d8e17922ffc6c90bfd334636d86b4998f01bc6634ccf82c21b92647c071191d33360dd80330395177e2ef86309997096c1504cc98dba1a76367869c998f09641114cc5837a074a322c09b0c8a330e36385f2998300ec04246af8ac217862f086ae997f164c2e18a91952216c263ec03918f932f61d6838682b701b40ad4cbb87561262175c3ab09610ba617580b305d107060e081c30b1d178e2f186c4997301f41c74cb78272059a65ac593195132ce0cd82ed016e125a657c5bb094e32bc3664cb18946198c657c6cf0d0532b61ea8433195704141fe4ca98b661712332c6c10cc919b636d866c994f19b436d86ba994b03741394ca3803a007c26a4ca184b2087a110c2570441327e1af8386993b16cc2e0855f0d531b6436d86a887931afc360868487830f0405283c89937002c00f832e990b0c246424c9980e20e9c184836c992f012c06b812300b9196e32d84ff8d4a182a27dc04f074e0d1427d84ff0b1d32260ca8c890b3e125264ac0ab0162008a649c5bb0d1e1b04368441d8b46107402783a70689324602783a70685323e1d4836c991b03bc1f34c8b8b06162420f4c89832a12420dac463094d027e04f80ad036106be0da80a1035d321e06e8276990b01c41d383648847108c2c2841c9907107c20e85a3190131d6038830318e932061d18493809e0c041a2448f892602d42474c7f87460f1a63ec04b01b6017a63dc195095e0e9424a4c7980960e8c1a24c778096036c02e4c7587020e841b24c7387460d0a638c5b706a231be2238c6d8b7619b4635c6db0d9531a60df821e98cf1af4346c6cf0d1931962c6858518c7077c1504c618b6e0d442264a918d7629ce36d86d894d329a4539842b152129a6216842f14d1317e1ec83db0045317612f856298b706fc12b81ea98b316dc23083d1088d315e4d0842d13493156455842d1151) (q (ReplayFast.packedGroup 6 0x95412281ad024604fc5828b370bee2d8411486d6827f09140de8047030a34c4025806700d617dc05c8229072218da04bc003012a2ea4572809705e62e4207cc0470d4a00cc07286070bfe03e204bc079012e2d5c0ba8b3b02ba062c072811b0c0e17fc65f8b9680f301e404bcb0f048a06f467e8b970c5608bc64b820a812b000c04a8245037a0aac1a5820e812b34a45b74079848a06f42fb82291a45000e0028b9b17e20254576820d163a000c0a180bd004e0a8c04b80530bca179c30885ed00f2080409f80e916c90a8e0028bf1012a083458e800317362bb40a180bd1a2d050e05e8027008601940ae816102c62f145a180dd032606c40d6812518022d940c280e900a617942f48605023a102460184af180e2ffc1ca82490bb1000e04a8aed041a2c7405e802717e22e6c5fb800305461794029400397362fc404a8aed041a2c7405e802700a605845e28bf7030e0aac12380bd008601942f286110c6a17cc10780030286110c26c4603895e06c226cc391180e0e541cf8bff180612bc63d8c890b95127e0cd82e685470aac12386110c6a127c001820e841b0014069809515da2fc45cd820d17ee09545ed802b0546024c0648bff0daa08a413982770aca07e224fc2ab030e04fa151c02b1a0a2d92106caed17b600ac12382ab0c9e18e42f48054812b2e6c5f882a3178a025458e8bdb017e05840dd802f045e01e468c85ee812b00145cd8bf105462f141798bf70302012c035861717b606ec24f8093012a032c5ff85f51806083426c812716ca30040748409023a181c64b820b045205ee0bd85f689b32f6c0dd803504aa03645cd8b4301ce00cc65f86d50c0608a43138089039e0e145fc84d904ee1594602420d82ba057c2fb8b430452049c5b2820d180117d612a819b1a19127e5ed8c0f093e01ac12a818101b2012c2fa8b43024e2d9460080e90c7a2bdc1c88ba08beb060456380e7197e17f42ff86050c2218740a081a10d9619b462c811d16c9127e035825503020364025806502ba057c2fb8b4304522f6c09381bb16ca30040748c0f0be9083607481810812127c08e86070c1e325c33e820d027211b22fac045041618e464b8cdd0bea04741c8840917432e8405c4d13899614f231ec18100ca011404d84ff19ad180606c805c854700145f88b9b054618f458e8d1302462d945a1860101262f6c016c02d1a6918060b180e917b600b411786009a2f33bc5ed4d13832603640d68bdb02ba00bc1178d1301261b52689c22f005e01e42f78cdd1a2d18f612a80d90c2e048c5a1863d01262f6c688c0331a5a1b5231ec63d181f0924603463d97362d940c280450096064c03580b90722019468885fb05ce18f4153864e8c2f036469342a397e22e6c5fb8617163a2f6c0dd82a31a25185e5f88b9b17ee00145ed861716862fce11b86d88c2f06ec12380e70066185c68d86d49743066c6014b6b80520152002c005181e2fcc5d08d2916d534d611786d4997f00cc07c46db9a2a0cca11fcd35055d001665f8005173e08fc5b38cd70c1a177c36d4ce9898a14f2300c07901f218042f74cd999ae305630581d68db7074c0dc8bdc800b32fc0de823f000a08b4691400585ee00145878b91182a1b6c5728ce9172d1b6e0c98cd916761b6c5cb4d3b87560d0a69ccc4f073e312a677c22f19dd32fe65f8bf09a6f19d42234d358c8a1b2a678c02106612bde24f8409034233c408e400585ee001257ac1bd15b52b7615686b495b718a40e94005800a32fc67485f19a522d821a5c6c10c710ce601882e8800b32fc0028add018234c20eacd2916fd00c62cf85c8800b32fc56e8aeb037a011c11e80670be22b6c11681d5041613ac31c863d19ba2b840c280e9023a17ec202833907222bdc1a582fb060200140188af49a6719542dd45f180a234c411685f09a6334a458245f1837a08f4105863d0be234a459b8b05005a058c03c4add997e305456e8aeb032603440ba81ad024634966948ae095bb32fc56e8aeb9a522d7256ecd2515ba1b6c5754d2f82f20212692cd251a5b08a40bc85f696fb31e45be4d2b966e34a667e860b19ad34966928cbe9a4f00d402e4d25837a08f4691c20b0c7218b631681d29a4319b42234d1f86020cc268ec301066532fe65f8d1c99df00bc0dd807919de082a68ec2f71789346e114815d0bed32fe65f8b1d17b608b411e802f0da9346631281ca9a2f335c5b24d15860e0c142c74d118326012c5b28045030a335c27f809b072202e41718c07073e0e546018bff095e33b2682c05319a6335a65fccbf15da2f6c674c0c7047a00ac11581bb041618e42f4805299cf167c23c85c8997f30540c98cd916862f6c36dc23d04561b5e01986d58376082c369c1cb0c4a18e2367cce50b810a8e0b182a28d9b1b4434384a28d930de4363c6610da11b063168cfc8547039c30b429b8536161c15146b98b6633a2358c03700b9107620e841e89f70c2427d4617848e185a104c06704111a9e2d98ce68d4b060c68841d5848a0752350c5b3197d0156021805480a7010c02940578086015a299c5b50a6514c62da85308a5f16d4297444b8b6e112a223c5b7088d04fe032813e83a7011c0e9407b80c601ea106c0670419082e033820a828301940a0414380ca050a19ec049067901e603180788677012419d41d7808e075a08ec0450239) (ReplayFast.packedGroup 6 0x1b1c3474c7b8a8213042974c1b807a0232607c07100de344a356c6890d592de62da8b6f0e7d2c1e038806f0a9e14ec39f4b038b3a172a3c4c4bd0d691e06038806d08b10dd61ba8b0706e22c0a1bac37306ea2de23bec7890efa119c3c0478988c211ac3c44c0595da1292601c3d508f22ffe2cf841e97bb01c40378ce900d6006c0048bdc97f3199c1f54bf788be1a9a5f9c2d10b952fc609c82b097bb0ccc1c64bdb886218725e2c07100d60ee41c54bb980e201b423a8458973f04e45cf4bb5879e0fb25d4c07100da2ea25d6c4bf04060d442994ba987ae116a5cfc20306a22e7a5d0c3d508660ff25cdc45f0b992e5e1d68b878d6e17842af46af8d5e1ada5c2c6b70d22136a5c1c69b0a612df667285c296e710d45b04b6f80e201bc29d423f8b7208fa5b5c3c707151dbe3b7842f0ef9178e2f183ec96cf01c4035838a96cb17ec1f54b6188f212ca5aec163162d2d6e12b81bf03d12d5e1ea83fb083e10841d58492847f080c11f41c5838a071c2c74b5598b210b42308b458cde1a0c252408981120b340434b43895a125a24ec49d08dd2d062cc85c281bb03740c980b89677037459bc19501712bbe0c98aee963b007c56d8c5f02252bee28d8a5295f3146428b8a4c8c8f191c35d4af787be1064186858e89bf12fc26f4651809e108a31fc6510c7d2bd61a88b0e95df09541734aed8d0e1b42575c06f04b202e2574c0f102b506f60de8cf695cb06ec1178cf695c311e41744adb899a2b1e2d2858e8dbf0e74276833c8daf02dc05281e9001a017a36ac3ab069118de1d386368d83060c66f811e84f7065c15f825905cd09d613d80a304e91a9623385c50d3f129434386de8c9f0f7422b411981d6054a08ac1190016045231ec5430b8518e61eb83fa8c6f0c241a2433589b61a2434f432d865a003c19a45638d6e17842b1408981aa022231ac3d707f918ce331868d09b615f41f5462f87ae1002316c5a7084918ae14185fe87ff0f541ff46298d6e1a6c29946218b12139230ec3d507f9185e14182948c230d7c22d4605864a139a301c3b9097117fe2d3829e8bfb0fb42fdc6670da117ce26285368be30d7c22a45ed8c321b422f4c6830945179e2d38433083d179626480228ba70964176410d821a100226cc4c9098e008a240c3d708a909be2c284548353099c13741a38352068c05c4465886e00a2221c19d09690c2e2c281970b990bee29182a3898a1392107ccdb0b61083635f869e841701940318201833e05a20eac4bf0a65074e1e7844c839701ac06880b8837300f4043417f86d20db4181838e82f305fc0c2817882ff05fc5aa818d175905fe0c58187031e2d6a0bdc0df0c0505e60c4818716e505de0ca80df1a1505d6265853682df12041ee84548287167c2e540f981b200e40bb40cb87ba11c422a409581d606440b781528127054c0ab80f308a901e62698cc480af095413b404785ce00ce2d085c8805b11e4258402981ba06b2002c30d0616163a001c0050006015c049802d00662bbc06280bd17922c945f98bdd03722d1401480cb03a500ce01680570126000c0028033179201e405f8047164901e65e48b9f168a057c03c403380a2000c02b802d00662c945cf8093168a058c03ccbdd037201e456d85fc80670144001802d173e2d145ee803302f206e42fb8b670452335c0e586270c1900b602b8003000a00b406280bd012a2e4458780f917e62cea07cc02919fa032e2ef85eb00a9025602b802d017a000c6988057005a03140018005012a2fcc575409580ae00b4001809315ea17945b58b4100560152048cd15065d023e1d18344805b015c0488003000a00b45728095161e02fc5c8808f00a22cea04ac04701262cec04a8b91172e2cec01980930daa08a42fb815d01f22d5a04acd11172d023e67e862f09fe2d5c072811a805b015c0018005012a00b40658d25011e02ec0c9812302e904fe1ea83fa819700b46928047846e05ea016c0470059023e69880bf15d500b60498d311a522cdc0168b60808f34940a18035037a023c04980bb008e2bac06581d50be204fc02f81f31a522cdc5c2807901ce00cc2fe86290ba6196417d84eb09e22df209fcd29027d050e0bc814282ef07cc02f413f96ba057c59b405780ae000c09f8b9e828708dc2fb413f97ba06e45b38cd70c1a177c0e9824d183501e60738cbe80af000c02b80788133038466a405780ae17943148cfc812f167c23c85cc80f3000c0028097027e2b945ab80d9048a06f403c817f013233f412a862b0c66325c328820f04160a9c11482ed04ee16f42ac8553177101e606c804b04aa09140de8067008e01e40a18b9119fa18ac31785df192e13fc31085fb0416047c0d08465176a066c5cb8201045e01ac587414381b2012c12a82450326050c1c880b900d62c3c6778b9680f3057403c413f827e036406e80e115d22be45708181048a019c0238cd709fe026c1ca8afa827f04fc692417582ee06b209fc13f02ea0914151820c8697131427142a382c22baa0bac193048a05d4106ccef0be105d60ae8163035a048c695413f827e34c40358175009609541228067008e34a4100820d0d821762106c19b17060e7c5c3420181720e440a14175830206145ae4143848a06f403380470c5a176209fc245027e05746948b0502ea2cdc5b080e7197e2bd42fe413f8326))) (q (ReplayFast.packedGroup 6 0xdac709894a99d700346754e3588ce1702719c5850b9905a60b48e318b9e17242c282b908ad381e138856e925716d432b86bd124e24a4495842f1c15179627484e5065217920b4c169128516fe2d986d10d0e16ec32a84a91b2230141d685130b7e381c2b54e2f8a4615ba716c2891c5716941504cbf87ba32fa702c0b3035905a60b482c7108105a670281689c530f74713c5a7083d38961dc84b49c470ee42584e218772159a70fc27104d202e2702c49d06f70dec4a483b90962159c21385131b22254a1bdc37b12a526064c2854f13010dee217819f1b2238145764169858a05a46cd837b1087373c491437b90860b1c1bd4843908605a270ec3ad0acd210e4a78dcf054e0d344908075125105a64a182c702d20d3424e884d10960dec6ff8e1b10910dee4258843069a0dec4234b5d9086211c18c86d10bba2634330868906fa08bc5ae416982d2253a696c30f1a59386e35b869b08852a36215842f15190dee18c837a82d30b140b48d9b9c260d9c369c0b7014a0e846fe85670a4609ca221c4c10a9e14ba1bdc4bf0b6a1b442ee86610d120de470284da80eb01d44c64169858a0d346cd85b5054e05a44a08075863216d436885dd1bde1984344824906fa2d7403b807503761b4c5724169869a26244ab88fd00ee16ec368861b0cc20dec1d68169026e193c4b6842b1c2d05a61008169088625fa6cdc5b5131a16ec368895711fa190c330807704660dec12e8d9a9c330eb42b74d818b4a360270bc5670a26364270ac0770da219841be4e138622384618184e69c1f0cbc2734e0d875a0dea705c5171a19382606a80869c0f097417c4e05875a380e28985669c030eb42584dff898614742724dfd874215b26fdc3e502a2115a6fcc42b145917ee2fd83f09bef0c646a24df585122b6a6f9c309074e0d9a6f8c137089513762da84bf192613726f7c5b5097e348a6f6c38107420fec1ec83d706d937ae2cf858e9bd315b413685269bcf0e842584de58a4a07da106cc7b041a37126f1c51b12a137862cd846b0d71377e1b683a1071d36160388023022236126eec0ff01e90f2625283c90b6131de03883fb07fa0c0c63b4ddb82aa02d41b6410d864e04326ecc0950965375e0cb82ec8bd319bc2f440b1802a02c26eac3df0045374e0ef850a816302c41b64dd186220db26e7c2dd0b4217426e6c3ef1b97199c3494dc98b3a14426e3c42f1485371628c8d0c9b8710bc52246a18a9214643504dc18a3615826dfc427083534c6698836c9b7b17b40b64dbb897a14545c24c6d98da36ba34ec69d0d56157a6dcc4c10c512a0e2cc85490b8129f653e8a829b6f0b6c14f4a7d8a9229f26dac5430a9e294a6d9c5430a9e29fa6d8c42d142936be1e786c6994f0f3c363842f194e33526d6cc8d0b1d36ae1f0858e951f11ac5474b5592fa21345aa89729b53329c2d84da78cda1a025aac19f16a9369621783f09a6734cc17c4da38a822a024f3c2d313cd368666a85b10b2e25ca6cfc6670d8a33526bacd7514ad36761a185109b370eb42b64d998652139a6cbc54916813656194838e8d83011436046298b6a18a26c9c19f15d936462d98d8f8cae1af466a4d8d841a34326c5c5710cad362628d886696af1af42d84167833e059a113c1bf04ae089a4c6c5b5097e18a249dc5b90b6a24ea24ec5b30b6a26321c9c39309392d0e2198b568d63036c358407b805e01ea57dc51715f5037612a80dc848f06545a14209848e0822044c0d5011105ee0ca817a88a306642284b798b722de2634c25718d1361e1b4836707ae361618184009b070cc41fd4149829235a26c0c289053935fe2cb85b09afb0b4469e4d2f81a234ba6bdc58d0541022e06a808a9af3167c1ee8483083535de241864e96bb0c6426f415f82be2d745c94cff9aea33fc52a4d758a92150c5284d738a3223226b8c5190fed35be2d382a09adb0c6445f4d6b95f2292265dc4171975114607984508c17182c08f4d6987ae115a6b3c199023135962c78d151ac7133c0114a918b262a442e04221837e0882062c0c500a5011e02382ec8c4b13441ae85368bdf00f404241cd8bde18940e64d61879e0faa576caed0951357e1f3858e82bf05940af8b109abb10dc0d64d5b8b4e0a926acc4e31aaf1624200407b846201ea6aac46d0cfa183a32cc19f09510916122865896af169c5ab4d53898613926a8c5890b0610826a7c52b0a52353626184e68a1f12f426d450b8a1e160c2854d4b8b2617026a4c35f0a6d35062ce8d409a8f0b4c65a4d01830a34026a2c3cd07d5350e02783d508413506027804d0a1d32c665883ea99a7334c08f4d3f992a0d12689c07100de14b4583873f1a261cf20b1c30306c905060738163028134f62d085ca88a311440ad4d378382079a69ac2c7010903a60c280e9023934c61ef8d2d8622163a695c03f066105be1ab816e82e705cc08c4c038862300a693c4750b9134960ff834d0a7d192e26585770aea192a691c6b70d3614ba325c1750a720d340ff82af1a6e192a339c69b0ce5346e0bf838a9a3301340f480190171345e35e868d09b534462ce85c89a1b16542d84d0b87aa33de2d3858e99df12fc26d4cdf8b4e335e1ee84550c6e1092575c19315d533562c985b0998b0d7c1c6437f80ee1adc32f837e997f169c20d4c898a860cd625f83350a5d1b1e23184468d1f) (q (ReplayFast.packedGroup 6 0xc7c2004e3f8afe112271ec45f0b9138ee22f8c049c730f7c56d45619a2215a42fa85668a63122c2e444dd8cae1b2c26e86ab0d2a1584115853084c703342ae824304c538c618c8a129c5b0c645054d219a421a2a70ec09b0cf611b2664cc651c4d1a7e34f8ca88b8f14c466485c69c2f118c233880c8a6312fc298437b8b6a0dea5c1c6b7097e2e0a1abc48706ae1162709c6730a5d37c601083e69b37366c6ae4ded88be322a653c319194d377e20f8421075612526edc3df1bd532f61a68cbc86d30ea41b44dd387be163a6dfc593180a0bcc35c4db184be1aba6d7c66d0891366e33886651ac11ace34386b298f70d4463d45998b3228aa6cac25f0ac136362178c049b0f0ea41b34d858b6a195a6c0c2f31809359622f8d109abb0f3c2244d2b879e318264ec00d00420cba649c57516c92b1e2618ac68d8f16d43634c77885e1fca636c4c909cd02060408d9498d72524217894298cf0ea424b4c5984be158a5b5c06b00e202740558b6a96ab2d542178db096bb26245aaca190856289a4dcc5930b2a26e25a0c42d12892b9626085410a6125ee2db85b512f50b861fd82e108012ab6548897d08c225ca548c46708c625a24c4c42d0fdd26061ea8dea85230a3c148802292ef377c1c6496d8d9619b4630496586060d9a4aec28f0992163a2f4c4610bd231624abc3af147525562c985490a323272494c5a511fb077c261851f0a1123ee2d28c6a909713242618d3e9077119c2168a908da7150c29785730b851b1e2d985b7155919662db8c6c8b7f16746b244df94ae146c52544658076021220dc19f0949005600a894e87b7078416c829a86f7324c677436b88ce2a52170c105087d034e2d280b1899e163a03ac03b01a6021200ac01500ea0b8405885c90b220dac181830f06d20e842da85be81630054170836900ea1194162801505c20dac181830f001e007c0108369016201d41a68e1306f60b1c1d080a5016e0d342b38dfd1b0a0fec1398433084e148420d895d12990dee4bb898912fe24a4231828915b620ec4c342e1802a16d403a837b07b6373c17085c9076a16442cf85670a26315c10743db858a0b1c00a83db00420db41da80a5001a01d41bd8c990b6a0d3436980850bba0e3c3638689062612fc26f43db858a0b1c1ed891e88372d544c243db869a01d400a837b0b6a326436986c7131a07fc6f784bf0da21a1c2ee86bf016201c432c841b07b20f541ed8c5f06da0b6419380a50ace0e3c6fe8513007609cc2018521084e260466a8b5488371774344834d0836109c1fd831309bf380c26d441b8bba1afc705841b1082137c4a4441b930a262c5aa85a50fa610cc20d4659875a0e846f6836d084e0c3c6fa8e0b1302196442446c78d9619b44bb8989108e25fc23186c718b224a40cf83cb12da169c6df8c0488cb0b1c23247cd98ce16c21bdc2c706f518fe0828d588b7f159c1fd85130aab109c107437b858a0dea1edc58d07b20f6c6ed82c089bf067c2df437b8f9a12d41bd8465816a23ea100c3d704010e462f68166854f148c27441498992139200ac0150b6a0a9c03a832507ae100407b814908ae04dc16283910da218644a4816710810e461dc84b50db20e3a1bec4c30a3a138a153c84b002909262d1858e84030fec31a83031a5505a60ef8e2c802b01d40a48841058a01d40a483d708ae053c6fd82a7002a0f5c22b814f029205a44a483b90ada12d423284b082d316d4368861907ae115c09b834d033e059c07b83fd084e252c6f785bf1c62254a00ac1370b6a15641a680150bba1b4435f86890c3219841be819f0402059c0b480f71bde26341fe84011b0e092421383130722382c2df84df0aaa18fc572401591f60d9c0108015001e361421b8c7691f702941d084b51aba12c21bec8fb12aa01dc1be816b062603dc200416992ae01dc47e407580ea05a44b2492d8a9e110c6648b4090870a24160416982d201d4421416980ea05a44968d8112c124b603a896702d224b43e6834d0962109c4ae896300ea159c290889492bb110c28b8d8c925b01d4421816900ea25744af896708c624b41a68dff1076258a496c07512be05a44ae896708c6164c2da834d12c21ae44c689230da20b440ff82890cea37c4160483b888633242e0407580ea373c496816910761f3403a82c5096a2d741bd4ca799de2fe65fc869296bb16d42e782d11bfa09742dd8655096a24ae0ce82f8907720ec0b48d8090970b146cd42e186da0c0c05880710b9e0b7c17080b9077a15b4069838e907701d46e78d11125501d603a883b16ba05a43e6884b096a069c3e84b5d907605a41a68a5912f6290c6d78463085e329c33785130d063874251484586322d9241dc1691b0220ea3e6c3a10f9920ee422807510760ee425a84b1084e385c5ae437b86da0dec0bf4b5d909a069c3e9483b858a01d41a682c70b6a2d7441d484582d221146c0c2c50da517062a785990b8131b61e78b6492f30c64319497583be3602422c07502d232641a68e3912ea16d463682c7108925d64bb8975085e3644289851712f222646e989249c730b1c4264e37885e28ca3e6c3b906d101d603a894e86f7003c69740758b6a1f341bd82a7069a01d44a047cd8b6a05a41a68e37058a1b2c33686d312ee26241e78daf088e25fc23583b912da12c421a87cc8da7384c369836c9c6f) (ReplayFast.packedGroup 6 0x1422682c51f09c934061b184548d3b1a742974ce1832201b406f8ce08df301bc03582390df10e5e280849286770634204811c85ff01bc12b80b884470e5c17f833a838f088c10f81c70a6d2e6e262853887a70b445cd4027817a009c68240e581ca0f4c2064cfb827233ea2f1c117026102b605780ad009a0a0c161829b0542168417640c18bc616c203dc0c100f527b62d989ec940316cc5004b1d80422c72676c0651a01325601f8c9b02252cae2858509099a0d0a54ecd11160614742fa8568952300fc197492d80b602e2425c43707f91f462dc86568f03146410746478c8e33520a2c53918d21442080c2cb059a3a3c29181011c4205123bec5230acd1cbe035807107191c4e036807108b518fe6eb829e8c2b01740fe437d88423a2420f41b38b4a318a0a3ce6f1ce505163e181011d1e148c0a283250c7d051616387131d1e04040d185230292185427185890b16131c0a28147004632540b8c06d00e2029c6768780828b3a3c291861509c6131c2c58589029206cc08081a312ee01ac01180fb01ea03ec747852309c6131c4bb814502e20df421c812e86fb131c2c1858906fa2a741c383b5011e125459546159d1e04040d1852302920c843e885890b1618540a38be31c1d051e07d81468c2b1f4426185830b16040419082c71d1e148c0a481b3034605744968017014e02a4055884b05da1254595843916aa0a7c05380ab092a02a4036822503d618543be872e925b1f442c5858902020c8418982c71d1e148c2f280fb152203d42c1858b125a04dc4978923124e366c4924a9d9932323c2124a9181f6160c2c58589084e2d546ef814501e924b6150829f03ba375a3e8ce8f0f8b148c27244ab9c4e16342ff41a386520a9a080ce8f0a4605240d18ec318522a4416387130f8a2ea40118101153a12ac2b347c59d1e2a44291814903463b0c61482c70e2639fc3df87d30f8a1f3e2618eb08f8b0b1c29182a30f820b4c3e887cf0f9224b43e24e7f9d5a10dc035810095233a3c29181a318523b0c0a481b3058e1c4c5488ba91cfd3ac62d281df0a111c4e72d871295233a3c29182c7152215a41388ec11d6130a6263832309c52a460d187bf195a0b1c493892f1522255a0a3c14701e9068e6ff81a297972f2c61482f7179d3ade0ee829a83473a3c29181a318ef3ae427449579d8a1a9a0d9c2fb1d1d068e74785230c42002400382a7007a00e401f84e503f207f42c1825304e206cc75b81a3087a159c1db8c8112ae02e20d9ce8f0a460524153803903fa07e412981eb04e213942c5803f007a002c31082c718ee04c40d94ec585a624c263bc44118ee10e2761c32b054d3b0674782690a4602d417684e51d7f162c2c1829e9d7b07640e44ebb83ba0bb2687c45f0965068e13485231a1e13942c585830122002475a81a29d730cbc26384e49d6f069c01c803f02553ad61db85669a1f12e42598d0f02f93ace0cd82ec98ef17fc730812a83673ac463b81b29d630f0c2b34c7798ee159c22a83a10785397e2c58583054106ce05a81b31cbd39fe73f802298ef31dc2b34e9389923a4a757c2891add374e2d38dd2902b165c40a4ead820a069c21b84b302fa11441fe4eab85062b6a754ce9f0ad93a5e238864e925b0d444964dfd981637f2500c5b90b6a28024f6c5b70b7227b2708c32307b210026d5c5a31b55383e22d806d00452f7e273803f17bd2f8e0388e9697bf38447074b2b8b12160c2124b1996323044595822f17c52c6658c822b04622c9a58ccb19045a2f7a753c2d305613a967378cf6892f0e9424b4ea3813a02a41394ea18b0a142254ec14715390946128822299ef0f7467b4c0b816e302a74fc2510a713a76128821e9d3739d412a827298170294139461598762e2c6058bbf0c2a307a74cc3c30ad9056e0cb815a9d2f0c0c0114e95938610bc4de4e93801a0084707411d81ca0472748c30f06c9391e0508e469d1f0b2c4494e8d9ade17fc745c25b03d1319e633845a9d130eac1a24e87884e108c5aa4e85850633da741c35b070d39fe1f281471cfe3a066c3845a9cff115422b8367028e325273ec99f085e269273dc5a51cde163a73cc2d3131d39de1808d3e931326243f94e75814602841764e738b4e36aa738c285050e008a737c28b1cdd396e02680af1cb539be146802298ef0e941e14c3f98ee1fb2556caad129130f66108c3d05562f02619c5a707c20a342c74bd9986630fc17a8bd88203317c011810107f939b6713842307be0d126cdc4631b3539ae16989369cd3163414e4e678c5a10e24c8c42f1321385e0d384b6937326e42d84bcb85e20bcc5e5480f9c2e206c235880e9ccb207423088189cc703b4077858e8367029405a81b29cc3064c1764e5f82b605f272ec2d31b2d396e05682ed05352a761f2845692af11ec21248158b2a2a72403c95714110d56403842b102905fe1c5817f06aa323a3ddc7b908561eea72cc9090856242a6fccdf9143d395e50b842b144939561e78dae9ca7168c284434786020d1a728c4bf0a5d393e28d88cc9c07164c35e8e030b61393616e8b029c97165c1074e4988f234425b0c435034e2d826d7cdaf0d95391e05284989c8b1b742e14c618632282216fc2df0b950ece1dd83b3017119ce3398c60951b2a342168a6492db16d44b64e438b46163c6b1c4cd1ac52a4e2158a929c83)))) (q (q (ReplayFast.packedGroup 6 0xec08b46f1807e045a377c03900bd1bae18183328dd3069425946e585a6265224ac7ab033e1e420b8c49502e202e22ccc0f102a513b62d983738b722732139c59b0b3106d60da86fc839b067c65b41b584e606d41b98efd039a02ac04e85130e0613b43a986e50e9e3bfc1e1877c8dcb16dc1e7842f16ca141e18984e889db073413983731de21d6405480710036005c00480190a262f143a483510a0e34fc3ab8db904061cd42768efb03d5141e261859d1722141a0dac37304e604040e685b70dc60024289871d09d21394189875d0b16159c14a83ad01ee042c63b86570da22f1434186670ea606d46d2819f0ddd09261ea8248894f00242f143738dfa1c74709872b03670a0c0d9427384e62c0217ac5af0cb109ce289875b0a32354c3ab41cd9e061c74164871d05862de40e680a7013a0b2c17a825d04e61c1448387010dca1bfc32b81b10e12194c217819f1b260be43c78373161509ce04e80a90e3a073416582f504e6097425382c316f21bcc37480770dd51ba6038806d0dde1ba430b80f70c762f2437846f380e201b43af872d0c2e03dc31d8bc90ec11bae1618b790cae1b745b786b70c8202a4053807100da144c11986f317720bb43a1845908b6117c2c2858d0dd61a9c6a5829d05a6077c583873d1c251bce35b864104661b4430c85dd0cca0b0c038806d0dd6185c07b863b08b605b43b683cb033e0fb43b846eb8e66080c39344a78e3a07341618b7905960bd412e87630de601dc35b864116de1dfc11942f58e3a0b0c038806d094e1bfc17a86f30dd62ee437a86f68dff01c403687070e022ee438786f588b20b4c5fb42f58dea129c0e6871d05862de405480a700e201b428986570d6e1b7432f8b6f0dfe2ee4176845908be1c3403b82f50e861a9c6a582d31a2638342b542f580d601bc5918b2105ea1c2a386c7371dc61daa385c06b00de2c540bd856e8dff1c741618b790da218640e6876300ee1bfc0b680f70c2e1cc237fc71d058601ac0378b6f0efe0bdc59044a78dda073438e82c3014e02740d8806b00de1c0c25387650f061cec03b820316420bdc58a44a78e3a1bd41618513033e2de470c86570d0601c403684a715da117c3b6845d0edd1bd60e6871d1602027405482c904ee3bc416186e300d601bc28982cb0e161da437a87410e1a01dc59085af05ee2c9c37f8b150ecf04a40fe470b859601ac03785130a321e2c385825f0e7a080c3b38b2100ee1bb23b3cd530ecd1cf61618d530e791c2e1648d530e151e2e7788d530f152f261e6842b0bf907365e4875116d601b4038845908be01ac1c583ad03992f265e48750839b01b4038845b0b12161431d80ab0036144c5dc83430a0e0732709ce130ea93c0e5d487508ef3029c04e81b08e7f16e42da873e8edb1db4215842f0ef11db63b6842d0ee12f26036807108b2117c22d83dd07962ea45e28b550e9e2f243a94f01875e12a277ec26d1df92c9677c85890e252c361e6842b07d92c063aa851b0eb51e1e10186288f0b080c038806b00de01b403b8b25161a0d4409c873e82bf057c580478380de1e1c7788bfd0f06145c3c24eff864a1cba39cc5b70b721ce2709c5170ead32c61a88e13088d05c60558170979301c4035838b0e5e0eb41898cb0972302ac00d8ce706852c2e038806f00da2f241558b908f1f01ac037806d16160aac58a41fb83be07ea3a1c74304061e3a3bfc73904061dfa77ec06b00de08e277dc06f00da0b744214ef980e201bc29e478d87aa10c421041a182c206823a0c70d0f1a080c3a04ef78b3a132c283445d87ba117277ac4c30a0e144428f82569aaf0c946ab8604816316740584ef3803e0f8c763c45b1d8e11523e6c7cd19dd32261c7838b06260d346444ef180de01c46744eef890600c2776c5190d5d3bae2888c910a6d3ba618c8cee9dcf064c2ff4cd199a2136a0dcc38503713b960f581f4970b12f45c24ee385a61a9a770c1a508f612ca76fc1f3026139961df8e64904310bc4104823885e208a76ec26903ba07ea732c1ab0971203e4078e6510493b6e2958e529a6f144469b82970b1d34de12d8d369db30b744ba4ed787ae0ff476ac45b1da7359c22a46338c662d5a678c00d19e13b4601d808c953b0c941fd4147828e008a28ec51d153a159a734c59f091a173211ec59d0a11031e1ee8e908137010c063823d013537761eb828902a23772690c3d519cb169c21045e787aa179a624c3cf097e0c6426d83511a41301e5ed8431007e0fea5fec4cb0a712cfe1dc838683af092c0eb4aa18b0a39a2369c5b50d6e1a6c67286d293cf12c406f84b289e3146c1bd44ef93ce2a82276c4ef17fa13b460344ef89e213bc6244b0196022cf40b08b3e839b1d6c3ab89550eb901ee0178231039a01ea0f3c0b90032079a767c1c5043d0afe0cb82bf01253b361d481629d9707146504ec98b2e26824b2c3a112c93b1e0cc815284af06fc12b81e682cb05943c94ec5956210bc53b4ec181c207b402f4d058986341227cc51709f1379e23a845688e711cc6f384548a1b14347378d6e9d7303dc14a450d899a0cfc2864e8f879a10ac6cf83ec9cff052427484e5052a0c1c01f80fd00450c462c4845708b60c446c34e738b3e17242418e0f87520d923dec58d0b0e107a3dcc7bd085e1ee2356c55f0d5a136a6efc6ad1b81366e0ef85a50996) (q (ReplayFast.packedGroup 6 0x117c6b38cf30b66195c34186dd0da624dc41f841b084e10bc31a893299e70b1477782c9127e0b141668eef0b72195c34181c51ace117c1648985109a106c213842f0c6a259a4dbccf31d4d1b4e16985b30d961ae432285771d4d13ee2e98238838b0f740e28cd7084a05c416682c50b32065c14d81df0592224a208c9b7053507161ee8455058a109420f82c909f605343698df319ae132c2088293038a2ff2369c3dd083e109c36985131dde0b246c8892e8da7335c16486d3111e09b42b446d387ba17c4164894f08aa0d341628eef059224bc44789511a0a150c6f787090da513ee1ee8455059a0b1421283a7009e0d347778713059216642c784bb1c7e17c4500894f09f638c449789510a86348a305c18b0c1538fe6f984cb0c6d004e16489230f7e004c4474e35833e3012718c1a90ad138a627385050621384e2c58e1892ff25fc0cf8846925b0ee42b7441d88e2388a108c19f079105c616082a082df174c113829a802705bc16682c509f20f7438982c908662e8470983fb1b12004c1c1841d090612140b88239037e084449681f49c330a8414f8ebb0ce505c6132826b02e1384e1ee871317421c640c0441d87ba1072706cc5b173526de0cb8598926f24dc6a389848e131c244db4d899d2e11c46ec48759b1221d2704c58b0b0e142414b85ca81e303c40ac418181fe042401140bf830202fa2cdc59b1c6913e61ad8ef28137165427c406780ce026a702c5891d4115862b08b02826b126c09a423d899608f2690c4331a4136fe12a8e6085ff013417f4c078b3e14c20dcc3d5180d035606a81b8963b006c58e4d418b6636fa51ec28d054113762da84dc84c70e5413145619a82158240ac5931029034e14580d28343289451e8467146504766aa811c817f02fc0d04b3b84a62cea6bdc5851af532de25e8517085632da6fbc5b91a6518ce18c842f0c651b3621786cc9bab042c5d04dcb8a2e2942366c3cf0da2196433a86cd088d36f62bf82b09b6f324c4f54da5894632f422347818b2a1e026cdc517041d35b624385c8996f32dc6a24d6b841e16c42bc8d169a97078c0e44cab886e32aa69ac1391b5d305621b8c149a27069c25a4c1587aa30541fd4d079c4a0ee40d285c90b9e15b42d0825505ce38941dc82c5002a2cfc1c5803d01a234d2675c435084532de6e584da90f3279c1e284b08e670cb437fc333007a0e2a36bcaaf027221e20bbc3a301b6012c12981ed1d821bfc36b87330012168c06e81770f32107a29fc0b9090e116422a80930b0a16246e785d104f614fa65ac35f1daa0f94089803f00763312356c5490d59320e3f6842b0fdd305664184b08eaf07443ab46fd843a0722339c29f0542096c37e452f86a219cc2974c1385a217425fbc4831c512f9629c877585a21dd24cdc48319bd1a9624183dd0be110a621486a49177144c2b489ff133622ec28b8d9b13f52f862148df6979338c451046f78b3a1bda324ccb50dba19243378e3f05612e460a98159033211525bbc37516ed2d160028342966f003400e8112965b096c24f4b2981463812593c01d004232742f283329647252c4a0831912852c6e58d88c6964300fc36d4b1b9ada230258ac03d0db51d062ce85cc87430e841b246cd86e21b32125c24b0e812c2e2ee857909b52c1e0778dd4896f11dc25b83a308452c0608583fd15f7163414a4aed9cde10cc69083d5058235ba55dced30c7517b62f68cb682ab03ac0aa4aa980763822552c5a303be0a8414d8eaf0b1a162c20f84211cea0eac0cd833f017239ec12a805903e92a8e2318b4508912a2601086250449298e2ce852693d710bc10749b1824e1ac22afc3af0abd25a61448db6903b0c6426d480d864e10023bbc283020e0a522dfc3d50c3a34841fd810901fe0cfc73785be8eeb07fc1574135903a339c2cb89b10b22172c2e4847f0eee1dd423e82e30172238c4b4880d0356016c2d6813514c626d64da89db81ee185a09ac437021604d24dac5750ae217f240ec593154a25f42c98595155226d42cb8a8b103a26540f28999850617fc21a82c31dc20bb24cbc2c305d926561418d6e93230b0c73a49658506318a410c01f001e04423d5c821100908b603883a9166d08ae1168b2d163608ac594479b9512119c55147998b0a163414f478f89961314292478b957636f2356c515097a1ab23c1c6f71cca02e23bfc5231cfd1dbe1ea8a9c8ed710ac6fb476986be14f23b2c02318be39023b1c387071a1d8606a80848ebf16dc72a42318b16160c14e422d845a304c1178be4845b08c41168be08c4f2bec6b544a1894211ba2f5c6270bd51d7602780b900360d1237ec1c103d11b5e02f86d70df9141626284e68a07095465242c18a0614142c74221858a0884160475b8b92160c29b45d9872a093c2ec433d89e60cf2305c60b03ad1d5e12e81f6878f02d405083c68e8714040f447418192330a39dc1f10e751cf660a811e8e77140436b834481b3012c06c80b88e6f16f4237473383da33ac02f473187022592396c2cd1d9d1c9e68384248e1f09c42b780db03f91c062da87008e1b1e64217879a8e170b4c4ed470985a6265a20ac2d31331104620a84110b1d1b9616989910dc913e625e84f88e0f39bc2ff47018b6e16e44f546df85fa1b7a37fcc73001e3b0237ec00f06891bde23e85c88deb181c64b82088de7) (ReplayFast.packedGroup 6 0xc34043c537070e017c0b7808704ca08e201ac2c500a600d474481e5053636fc27d40998b4e06ac21a82ed01721e6414d806f003606d4393873b1879019e2d381ab086a06e409f8d431a420c0402982ed01720a6c03781b5072e30f2021c171005e10d400184b9035612c423b802d002e0b2416280431cb601140dc813f1a420c0402987150171014e0548e6f044501161628e5b059a0b240228dbf05da174c12d8d6f051a1bcc11c4045859a0b2475f829b18660bfc08b86f300122cec11c404382e200bc00982c5086a000c01684b9035612c423b82cd002e055c20282c90452010c02287151122396c14d81dd017101166df82ed0ba608ec12d856d127a01145dd8ba30aba2f0a022c0e7008a2e2460e8d29181101160228b6d0aba2e3a022c065030a03a43038c97008a0e5409080cd17ea06f46084045984606f46064043880a2cf459c8b4d00ca06140748cdd008636fc1768b4704760334676839516a5010e59c80451692010c56f829b05e22d1c0f68890808703242ec8b52805f004c16682c9058a2494017891d027220f2017c171086a0b1400982cd002e055c0338bab005e2c4411b8468805f05c421a82c5002e019c00982cd02ae2eac5cc82c900062eec49284b108be12e420280c3005e1d7c4918bdb02462b9c5ac80530316334a001c2c500260b340b8801702ae0b2405f8003008610d406a817b01320ce404b8bab125e0b4c48e40d5886a2dcc5c98cf901a902660bd865108461ef464584ab074635bc61980dd02ee129a021c003058a004c1668171002e055c21a849b080a2e8c0218b5905e20bdc5d58b93035605ec3288bbf08461ef4645818d1ade084c08f825b1766183c17683990cfa1cda021c171086a005c00182c500260b340ab80431745019e570833880870bc417b8bab172605ec19c4017886a3b82001c141000605c421a80ed0dd219444f38137017e126c0098405059a0b241148423191605e41d1821300ce08d411b84ab002e08ec13282670132010c63e838d10f102662368c38808704dc0bc860b0b4606ec04c80e917162c2457180bd00850266303860f192e19f410482c11875005e21a84230746322c328849b080a02e40048017036a045c04c8edf023902661d180b90036005c004801903ce02647298d3e823b31445a88b8d189a11141cc811c8283000c0b8843501da1ba432884b313ce126c0098405058a108c645821300ce339c6df4067985e30b42758b6c800705c421a80ed0dd2194425989e7026e126c0098405058a10642118c8b00ce0e8c1098c4b17022bac0c480e91832183430785df0cfa339c176825b1802000c69c8c4f048a153c23740678ca2004c20282c90f7a108c1d18aeb0c160e6c5c58189088a0e6416086790cf6184c0338ae302462ce414981411ade2c2412d81ca87371014328842307462bac3058229030a03a4303860f09fe188c33e82c10736019c57e8123169e33342d1439b8736314a305cc1f16d213ae0c484ea8b472fac5b184eb888a0e646aa80e888db30645f48b8103761bd4074441982e210d407686e90ca2279c24d8013080a0bc461d818916e2108c64580e90426183c61c867d058311141cc846c85272e2c22289248427338c64c82130a71010e032844507323874676804315c503b6257847708f211ec05f8171086a03b20c1cc9b0de103b616682c9025e04cc025803701b6045c00b801f01da02e411182c505d20b240c1888e8447169c6658706830709945e540bf82e2004c16682c9058a10d409f8c15095e2f6c6b3847b01fe300c1ea8405026631f405f8b591726060c1118419190213ac1498b9d0c162eac160873c8447348417480d585e62eaa05fc435027e2f6c60a8c03095e04cc63e80d508f603fc1ea80bf162e2c241118d2105d20bcc5974223880a106464084eb05262c7c3058cd905822cba05fc435027e31f45ed804b18ea3054257847b01fe300c1ea849b080a088c20c8c8109d60a4c05f85a305362a940ebc0a905d902fe074860d19ba177c30f80bf178e075c66c8bcf058308ec176429383820b040ef8292844710d460a84af1806126c2028d210b4603a43078cdd0cba187c05f8bd304462f422d1c2e916e20bcc5af446985e22e8a20ac4790fa510464f381ad0965098e0ce8d0e82e30b243e14013859a0b140098e9708e20f741648263086a1efc44985a70c5a335c0b881df0821098e1628013059a082e74b847101960f7420f8d89096212cc32884230b4633841848b2918f204c20e2c4311b122f6a009c20b07d20b141668eef038a169c2c183dd059224bc49387bf0b6610cc5d083fb15760424181834d00260b244908313111e1a3c4a887c50661082e0e285a70b4616442c18eef059208a449785b30c76248c32b86d10ca61b7430c84150d72170c23486d3085e067c1058d9305f21c4413146d38592248c49785b305920b344f5851309ca211c28b8848882b0b24162892f0b66195c35e86e5082a27ac705851309ca1c2231dc2c9038a169c49341c5858a0b341ee82c9038a115c22f86d30c763bbc4c2884d127e259c0cf85b91b1918ee3698eef05921f4c16282c9038a18ec1ee84570da63bbc2198719125e18d41ee83fb007e0c0c3898e6f1d4a121477780ff1ac63862369c3dd038a115c22f82c50592255a0e2c2c5059a3bbc1648137038a))) (q (q (ReplayFast.packedGroup 6 0x6020b7c5170b2a1f32027c04f191503ee07d817c82cf0f7420f4141915610bc45341218b0e162c284411f871617bc1c3411d842e134c75e41118b4211d42e640ed88be38041bc40e7842e072206eca9d0b12181204fc28d01e9026610b84d30391013613685230ad1012e039816a806b16dc2dc89348027167c1808531068900461ea8ba1086634840c0830107f5001e22f841a800302640008013059200d416280070f821f243e585b90021001e04c800100260b241668035058a001c02687390e461c543908011833e17b2003c0070022012c04f812b026610cc08b404d85920b1449882c9123e013400982c9128e00041648c6b013200d409c80dd176a250a06ec2c90cd2186c0b3894881330b241668840809b0f545d081091a42179c21983ab07f60c045768344806b000416682c9009a31ac4208001059200d40cf8948806b004c1648035013204e44a3409980260b244a3804d0592250c00082c912920f3c06a8aa308be0b244a980990b4e172206acd5d1b4e106a057c1d900450266164891e810f15844a640619cde008c2698d0a809b03dc1648ba10f85010e69e877517f900d616482c51261000e231802e80030b2448f82c5006a392472d8003084e000401a8043076e01840268067010e389c257812e810f0b240438e310a42224a033c47b1c4d013600080351c92010c1df83b70006109c2d38013059a019c043809908f6013425940998b12104405c8cbb03ca1442043c2c90dc1019e16280170b1a019a030c061000200d47248043077e0ee41db85a7059a0b2408a8aa9002e021c2c683e1022e002408e80b903ca0a92043c04305920b340308115002e000c21382c5015e389a030c001006a010c1dc85a70006109c0dc813f0f1a37fc68f404d81ba06b2021c003084e000401a82c5096200b423d80870536039c2808566806b169c01a80610f1900d600982c9059a013401a804301da1e5a026c0010006109c16682c9058a005c0268099076e39b4057c17b015d026600b80010006109c25884b908ee06ac06a856c809b005c00085a70006109c16682c5023e0264026847902f603a6043829a813300042d38003084e0b34211842108f205ec04c40358006109c1628035084611ec23c80e78b4e10843cc80bf05d9035613682531a3102661628799010f0bb412a856c80c3000c2138045092604fa01ac061006a000c21385a7000201342b68003084e12e416284791b7e0a6a030c2c5059a000c21385a7009a11ec22f82c9095e320409f808f15ee09f4057804301d226dc6a34035859200d40ee8892806b000c21385a70002013423c847b008a0b141768061006a12e2030c3bf0eb90136258841f07be023a022c3a305d500d600184270002169c16687991c4e07040bd81e904da15b2000c003084e035401a813f182a34841808477068a035401a8c151a42000c213813f06022f6c07f85a71a86300c0dc83d5058a005c02180d300462f8c030806b013a02a40da8c0f05da011400084af0536077c63e813280030c0416484b90716048c198829b1a0a1d0c13c88a1113e0b4c6208b7515e630ac1218551030a0002022c03507aa03542d38d21002e300c1628bdb01fe000c213813f0602350c0dc80d3004602a41768be3182a06d404e806b00260b340ab804507160cc414d8d050e8609e45d782f1174901166908477027e12bc0228397053501165ca82f3175d00d6673804505920b340098043006a117c42082d3005e251a022c2c501aa000c21380171c4e030c17684aa806b0b1406a8003084e005c026803501ee0b2416685a7025e0264098872500ce16342c587bd084211dc0bd8086806b0b1406a8003084e005c16682c9008a02bc01a80e708f20b2439280d503560b140018427002e11e423b811100cd0116073847708f2035400b812103560112090c0d5023f005c16482cd058a000c21380ae806b0b1406a8003084e005c16682c9006a02ba08ec2c519f213ea057c0af051a019a01ac04305a60b1406a8003084e005c073847908ee06ac0228131006a019c09885a7058a16342108111003602a4176829b0e762d2a088c5a70b1a10842c58131059a05ec162804d010f021c05c403581aa06ac1628003084e005c23c804d08ee144c0da80b900ce02fc2c5803506020cfc271862681cf0b1406a80170006109c3de806681ab000c21382cd0592035420a80e681d30b2420a80e881db04e43e440e9859a000c21380e681ab010c16482cd0026000c21380d508be039e259841101bb064c25540d585a61e4c01787c88193007c0078116817f169c06440438006109c16682c9058a1c543e08017008602fc00380110096178a05fc003084e0b1416487c101320b3438a80170086169c033858d0b160a343de842108f211dc05c80af02f601140988087806a003c1848301010d02be0978133006e045a04cc1ab0972036c09940678bfe35bc12d8ce705d9010e2d383d503722f6c601813f1a8603fc0218d631c25010e6198d0b0222010c737404f9d123542021c3011a4100be09c864880070b140b88435002e000c016802f008601362d3804d009e02bc21082ed0b1a356a021c04302e2005c21a8003096212e40168477035600bc1628013059a055c03380450b4e04c404c80bf01931084061c79904b635ea05fc2c5059a00d400783090602) (ReplayFast.packedGroup 6 0x37242e881df05dd093e32c8241937a3a542158ce7137d088e77b8c8502e903b631380ed02d728145078595043503b631380ed0446285c01286d10c32267c4a18617059603dc164885b121204e403b816a8453161419c85c88447022c313852501da0f2c196818f06322ec40128223170a294a111c0251b762d9451b842b085e04e451587f714822d8443240ed938a26f44e383190b2a32dc31989bf19ce270a045c08b190a03b45098a05141a146c10d8595141e26742658dc91dee077c295421b804a27ac1078a0b0856339c50340ed8116321407684cb1b923bdc29581df0b3a344459685ca81db022c6428025048201c410d80ed1286267c3f686170eee14e407e807881db086c2928627065a00941e780ed1396294c5268bc90b2a12f45d88c17055a3342076c3cf069a00940c783190d1e025c52086d10cb211b4330842701d9086e2928627004a07fc29a821b1442286c50e85bb1b76190c0ae8c69121223040fb825d0ac60ddc119421b8c4e00941e7821b14a629345e48cb7097a16545178cd104fa37aa10dc5250c4e0cb40c783191762310c623821b18d22fec27989c702720afa10dc2230272086a111c3190451022e045853a831f189c0128a1b149a29242ca822313d6061e5148ce7147d05761648942812f00946dd408b831e05d40128627011628145068a0f0b2a366c4f5842b1416025c503408b831e061c0ba8025048205d42928627065a0aa4127815d05fa26f4484813900ee2ec45db8b1306e2022c5de42fd86322ec409c822885530cb43138525049e0aa442d82d78596250a154c3cf063230dc5d882bf004a272c52982a90b2a12f466842bf804a36ec43282b785962532114c229138d093e3138025143629345248595044627ac5148097147d0936164894084970b244a54241946a285c51d8a3718c236ea10dc02500020b3442e885b10ce088c432418f830e09640e3418780020b240ba817192862534591894b196e251205ecc1b0a09009601285b309fe254a031c35f0ed20afc22c40258aa205c425783a30aa61314012840100933bbc5aa4025815a154c77884c502e212bc2da85710b661664012851d0a723bbc2f984391922139456c8ad10a26148c1ce8b5b1592093427985571456287435185b10baa1af419e866305fa3512012c553098a12bc1d180250b3a17cc5cd85ef0906113c648858f05123bd2012c0ad0ab20e8c2578553004a018c56684830daa2b440248489090e3bc42dc85b30be62e6c56c84530436093c1ce8ac3017201940c380bb05ad018e15b8b9a804b156427d8acd15aa154c26284af15b235241cf84af0aa60e8c6fd85050ab22b540c785991de213140b883c1193a2b4c2ec8025007a00e42728abd157214a403180bd1986092c1208ac903de2b2a2acc59902e212bc21c859f0906177a2a9c60702e21664257857909062d5421c83a30b6a16cc36a85e315a2156456c839d09f6172c5668d3d0b06093c29c855315820aec62d86a31586182456446078b3a13ec2e545ef8b3a177a2f1c6270a4a2b5a2efc4fb0b99176605682bd1a02008a2d1c5831a4d166625784750af313ec2e7440188ea173c15b8538830b0b0c3e1417187460b0c0c2894b074612bc161855107ae05c420083130c6a109c2bc894d099616622bcc5791c16145c68b4599874612bc16183d70b3a163c144891e830b02b42578ba907ae05c4200832b0746384414885510b3208740c280228b332e6c2a8c3a30b6a0b0c4a7417182e213fc3e14079815a01e20b8c0ad095e2ea4085853102e20f5c1d1855108b60aec29e4551815a0e8c2578ba9021614c40b88363030214fe10e85388a6316d44a74515886618d227fc2c3074513ee1d182dd09db0b0c48f44eb86c214fa257c5b707460b0c4a344ab8b3e335a254cd11138d129e23a84b2874716e43ee85b912620e8c4de83e98216185c4c743a38b7213b41d185a1131d0e8e2dc85b7138213b41d18d2713850e8e21785b9126222cc4c782cb0592214c480819f07d2272c1d18d05138e185c28c80f701810e8e2dc89cb138a146c1d143e9815a16e44c78283116616d42db89c109da1cd42b885590b9635b43bf85c905ca271422f8e1f11760f221d1c5b910a6067c1f485b5139216dc4e089cb07460d7c27c84a7075a1bfc64f44a789521acc62e43a38b72271424d83e913760e8c1e0832d06322b3a236c5b718dd11a618f83fa818315c42bd80c088430f342fe44198a8236520bec47119ad0226044817c815b1c640568728882b067c21443e59a9216242f843e3885635121d3c4bd0a2a136a1d1c9bb075e272a1cdc3251ab10e661728e68844f0adc113439798e6159a1cace4f118d031e1d380c719210bbe2e482ee86eb0f4469a406980c601a45874339889e0ea47484309814e265a17fc5a7084235442c681479ba6051a17bc5a505d70a0c14f42c18b1e0af61f283e300450a4e1878eaa84f30dd45bb8b0506ee2dfa133c42b085e23920c9c1930361091625c81950961090e1fb8c8c847713042a08cb0846b1bc427342298b6e2e12111c42b0f01084e05a836481c7016c0d580e284130efc2b641e790ce067c52241e589a6085c29c41cb98b614e20decc69198e0a720c5c42b101106262b3856901c233d20c2c15107ca03d20bcc197057a16620bbc46308c228c20b8c4d109a6)) (q (ReplayFast.packedGroup 6 0x61c09d8a35147628e428d80250d6e0dec4a386410bc20c4c164890d04be080c62e8233131a0eb4039834d071104ee0c380430276056c26f80250b761934313859d072a146c4d681df1bc60a0c164829d12260b4410182b302720b2c43a415b830e0f3c0ad89ad12a2168401282cb10ce07560ff85c882b7061c021813b03aa00942d086b70d361a641e78207129e1c5c38d837b062e0c740ad894d041a083c1118577112623e40ef823f04530b4414d420d879e10ac1068c6a84470094107859700022512103c5a1079e00941418223085e10ac1068b55059618ac43082e305ca34d422f804683ab07544d4891f079e00941658d11109e07fe22f8d3482770f3c01289a7027604f62fe80f70c2e252a057c0250cae1af405789a70a8204f452485971452252c46381df132902be0128db10496243a021c043030e02bc51d89a3045228dc265853903fe168428d80250b76081c326857717e60aba114c51b0b2a081e01289eb041e28cc6738e56815f010c0578513072a189c11e81df02d7146c4d640af8116010c0c38207015e0f3c10d816b18d600942dd864d041e15dc449894d03be132c5f2829a82d700941418223085e2904165816b02722182111c3cf1d7217f210dc0ad0c4a16845ee8d3d0b920b8c172845f076611b41a68733070d02be0c38207004a12f432b86bd1c1602b41e780250b2a1ad413e842b13d61684312820d0ea631ac61f8b55118a185c3bb8d6f01fa02ba106c02519ce17244a2845f059634d442e4207879e07544d48175040b0d346b2846c83ab00942ca89eb041e26942158ce71341061e01289c1079e09044c785fd01ee185c4984043946a27144d38187149204ec0218513072a077c11e404382ea0d341e78d1108be111c33886770d7e19342d885770085061e0128af90b2a04ec10740cd805a28a204bc2cb10c5022e0458a0514120f3c4dd8025019a344422f8d35012e2162066ca0d141e165428b821a8117022c01280cd0ea228d450b8c610bba1afc332876b144a061c51c837b0a26145c0c6c561146d061e630802519ce28cc2178e0b1b6e28dc2898222819b03340458187031a07543a781d3143a158429088c083ab075418c80250476344422f80250d9a19645218e491bf107560ea80250476372a0eac3cf063200940ea8351097e3124677845f0d161a442e4866d0d2a16446958533055a16020eac025170a29420c6c187019a022c0128b6f031a16ec32681d3143a34440ba8b0317fa117c1a682d103fe11b42bf82ae83a702b401285dd0d7e145c686899f084e168469e82e505c6250c3f68617059603dc42d878302720e4450c418d811606342ce84cb02ea2c0c1118c850452148469b418d830e0c640458025031a144c2b383ad03a60d3436441d3815a159c2b48b6f0eb614dc2fa85830b95063618c80250bba1964344881d0a1e15cc319842b1482339c5154187819a022c0128a1b079e061c525835112da31c422f8d11149216542608add1b71061e1e7813b030e292468881751606088c22f834d05a2144c223864b1b51061e2ca8186827710bc09d41878eaa009432b86bd027a144c2b48567134e05be05685a11a7a17d42e4413d804a16c44f5813b8856061a066c9c5138226f418c824e812f0b2c4a0408b8116025c50489bb142628445028a0d004a1b2c322851b02de033409d852d043615dc15a413b8a3613741268906819b05bc1a980250d961914278831d062e146c3a38745027604f4222821b0aee165c50380cd0a5a339c1578e2d085e3602066c6b70bc2146c5c18b871b82081c10280cd0bad05be01283cf0d9619b435b869b09e20c7418b851b0e8e1d142de8e5103aa074c22385450a8e081c09d813d0556086c0c685db0b2e098433d8563094237da0adc4bf0a3615042ca878909ee2b94140827f0c6233f204bc08b004a025c50b89bd0e9a287c510874b14360d440ad8a1d0b3a146c1a886cb09e226346f7866d0c8a0c5418d8207040a15140b7818d12da112c2bf845f031f304c158418d827604f42eb416f876209842b1415b944215046f740978116009404b859d02b605bc0c68a3b14ae083425f8351079e0c640c78b64847712fc1a883cf06322d941bd818f92da26342d58adc831b022c04b816f0632063c0458097031a05ba106ce3d189106361e78319004a1b2c35b8b650d2a1a4432f818d09be0d44728855b06f10636213831919de371c6fc847913563324465416f946a292c1e78d6518e1056e4e489c51382272c1e7851b0482329a04bc62702b6063418c809714ae294c65b816f145e339c6e1418f89e228e204bc319012e13c4528418d8c4e28d45258a4d14920f3c1a88541041a130411d852f0d3a109c217845f02720eb451f87f51c2e218a0adc9c9138a27044e589c706a20c642a083348117022c0ad84cb0b3a17242e5819b08a22ba42c7416b9aca39520adc62702d6022c0ad899f12861fb414182cb052a03f40ac415b811614943138137065a16f40c7831916f6056c18c8a3b14a60634287415b863204dc154858508a203cc0ad85cc831b1a4c333868b0cda0f3c0e98d6108920fbc1a78409031a0cec307867d08de0e4c24d83c118890aa60128097146e0f3c5b28e55084e10ac22f8bff145503b600e8df08117022c07682230a5605d42c485851d22321419c80b7016a) (ReplayFast.packedGroup 6 0x6360568d02830f02b458e4171815a06a205cc0ad0171008e0568022811702b462f4007809600b4003894b058e00942ee86570d7e1a0c705808b08be05c420d884f1c9a21920b8c9a51c9a2902045cd111b9e26a2021c5a105ba172a016c1710116001c021804b030e0ee401680250cae1af44a2818d112500b621a802c831b10ac705891f1db225320c3c0250bba19944a0876b128a301c23c84351c9239b448f417180961f0a045c00701160b0c4a141458aba174416882f88117010c0b8808b000e061c01285dd0d7e382c1618144830f31ac73e82dd0c5505c6673808a82d30a2416e85fe828b247c44981691299022e003804305862514161808a812f11d42f8408b8b2e10ac0128de3041d012e16180068087001c019c2c31295001e0038a1b0086025c01982d710b60514025400780863bbc02180970066022c0a28b55030e00942ee86570d7e1a0c705818d000e165c0b881d2800f217400381e683a700942ee86bf1c16165c4f582050a26117c2b08c05033e21920c6c7531482158429088c4830f010c04b8033028a2d540128a290436252a0a2c475077234447118e25095610f40d285cf0ace15b402382690a4d022e0218033012e0b2c045894b1dde2d5401285dd0d7e382c4a489450b2e05140b8c1b513d50516012859713d6021e2898086815f09642e5408b859611d40c780af1c46341c21e4033808600cc50d82d710b6074c025ca19033e012404540338096010c0198171031a0514777818683cf382c1024187804a195c34185dd0cca1afc5aa820d1c1608cc6888b0308be0b440c381e716ca3514164857f047e242a0c3c3191c5a106c42c4145808600cc0b8818d16de3bbc5aa818703fe3bbc01282c9028a17720c3c0ad016e029405a84ea828b199435f8e0b044616840c381450467283c5208be11455088e4ce89a517c226820c6c18d04463bbc51442239296009410dc3cd0bfa276c4d341718096010c23a818f1a2212ac0b882c90436088a0b8c04308ea344425581708437033410d422388ea292c524890f0982080c314834d04de349a019c04300660b2c7778b5503fd00ce021847502b602bc019821b804a1774332899d0ed62682106ca110ed628b20ffcb2303cf00945b283cd1289063e23a8d270b46173c2c285a10a7209ec6f340938126116204bc1ff1442010c012809708be11d45228dc3180a254416581e6812f012c0ff8043004a26b42d080970aee165c5178d77026e1b2c322818e812f07fc0258097008626b41068513072a189c0ef823d1c0a295c22a834d131a254410182c9122508360ff8a21008608346e18206841b03344d641ff83fe025c28d8043004a012410684830436392c50a421b8906146c012820f0aea165c2fe89a101ee185c4a2420d83fe010c04b8049041a16442e4420d8a36081e012820e83ff010c0e9804303fe10ac69385a10b3e26820ffc043012e009428d820f0b22349a0eac4751a4e21e42c2847283a703344cf40af8b3e349a04bc94b0086025c50d81d3147e063452689a70506168401285dd0d7e371452480af18c60e52057c02513d602bc2cb8a4b0d4a28a20e9c1d30085025e50d8043141a252c526802503a628fc0c683af1b26025a0e9c0cd134d012e4e28043131e0334025418785062d1209dc3190c6615cc2ba8bf909b503564bc8b56819b168469340738b0e162c14285cb194214e2021c043004a01cc50b89bd0e9e286c4a182cb10b603340e98a1c819b1b2c32281391a222c0c22f82d11b7a36ba045c0250bba301435f845f1c16344450e4073811601cc066818701aa38dc1e78b550b3e009421781d510c1035601280d5146a28cc42f8657033e1af409d8c0481ab03541e780250cb2177436883130d7e1a1c70581ff040a117c2368cbd0945081668885c90b4226a20ffc02510c229046b28d3481ab28fc431813901aa117c23080311451061e165894701160b2c0668c6b030d06362178a3e830f056c1e780250cb21b2c2ee86d1062619b435f86871c160b2c4a4894d1aca36920adc2cb129504ee22f8e0b1a2228da066c0730086022c09d80cd059e056c4a3415d823e0574042415b8772056c21384b9005a069c641415b804a0f3c1dc8b6506260e1c1a6846d08be388c6898ce7087903360c38bc5004a0b2c06680d1084e056c09a820f1b36144c0c640d18772388c25c817f01a234bc08f815d801e323a0adc2cb004a057409c815a830f02b45e283b90c4a339c2b3856d030e11fc23e83431c3e149c5318145899605120c3c4b50b9e17242d08aee82bb0f3c012865716ca1af41898e0b167e081443240cd877228d4431813902ba109c21580cc82bb00940adc3cf0d962d943368313089a0d3459f413b8116010c03982c904960b340ad813b128d056e0568bc50772109c711824508fa06a42b6413b879e009442086571a6a1af422f8e0b1a222532039c9c500e6012e74a89c312620b2c429819f009501ce4e2808b008627041e783b900e6056c09d893082b7109c215802d137d04ee4e080250cae1af41e78b651c16263c18989c7070e34441498c8e80e72704045821b131d012e01285dd180a1afc22f8e0b0951010e0458043142e28844de80251436146c4cf85a10da2186435b85e102ba242462e83ad12860a0c165861710b603dc590813900960e3a021c08b0086))))) (q (q (q (ReplayFast.packedGroup 6 0xb6416d80b8863b16342124187801e061a120c10f063906261ba8379049a09042d285130712144c0c443b1873e0e8e1fe83fb063e06021cfc3d9011606041938402873b133c2c484cd03020ff21cbc387162a0e2a1c9ca290856286a1c8c8c3085623021c4c50b0a1213341cb43798a260dd4120824d06f20626164818886f326541bac241112506e60dc83788567144c7104241856609041ba4379866204fa120c1df0b4a06d4289824100b207e21bac1b30f850d4e2d28334856709341a982b30a263ad40ef85a516550dc640c842b10150d4e0ef85a50a2634441a7c5090a16133469d42b383be169415983350f850ace1a782b305a2254c4a2894908ce1a9a086c10502190d3e0ef829a8567077c2d28a3d036a144c159424d8c4e0e541a7824d0a361fea1a7c24d03be169451e81b50a26378c159c777056505660758158867b11ac6a3433b88e232fa18ec10300450c5e21588028567093c758424d872a189c2d281df066a252a105c3df04990616075811282d713b4017c02f000e26bc3ea89a7123e061409b82e9131e213c4d28003114a268c0b5810b0a2a315c4d084671a8105ae4d280031346067c2c9899f1cfa10a434f89a108be082c196899d02d60c6461a420b87ba17c422a834d059226ac25f878711fd05ae4cf8025065a267409d83190a2634cc5e6825d0ecd00be3ea891f05fe0614427898f000e26bc3ea89a7123e04dc174816b133e0acc213842b0416268c09c802f08be388c196899d06322e9c0ac80f1062b03f414a42b3933e009432b85dd0cca0acc196899d06321dac61a843513410ace1dc8e02856310c409f42638342118c2358a268443109c68741858596247a0b5c91f0596263c1108007134e05ac09b8263084e061413ec10b0fa906164d7884f0c6a268c0178463030a2f6c4d242218442247a0b3c47102cd0886110899f04fa0b2c158842b0417109c73e820b13410ac615882b319aa0b7e3e886bc8567001c4d742b1800e36444e6427d84420b2c003827d0b5a04dc01289af133e26b44c789a3109e0ac41e781390dba1b2c6cb863d0cda19144d489ab089a0acc2658d2485631f444c7427d800e098e6c889ae844305ac4d34185935e268c6f089a0826f39e44d7408984420a92043c0770f15001e0438025000e022448f82dd0512373c2ff894908be0b1c1568e35062d02261618086800f021c0448007030a10dc09b82c3123e16840a2cefb028906160c28086828b0b7c11f413788fe1ba2043c263028a04dc003808704fa247c44982cf195a251415685970b4200946cd820f129a144c0ef8e09054109f60a28137000e300c01e827c810f098c09b8089004a0c5438e86570d7a000415682b11c16021a18ac007059a051409b8c0304fb10dc17e8841067a24c2131c137129505163e18137826e0514131827d000e37540858617004a195c35e89a518ae067c7058c051aca26a213ec31d000d04de0a28263000e1f543f98025033e1f7430b80f70bda0e443f881371dde35a44c48e3a828b001c0a282cb069d098e131800704fa0bfe0858afb109509f60038c030fba1fbc3ea85a1004a349c2e487f108be0dd2131c007028a00f421b82fe828b0b2c3cb4089828a0224021891e828b0b0c044c00701120514131834f06760d4c48f871d04fa001c044814504c60cec156831486a70fa40858635004a1b4433a831b134a268c67d861d13410d3e427831b10810cee17e833b05fe300c580833d804a247c4a389450b4204e41e88e3d1b5d0cee580893085ff2c044204263800e051404487fb0f861f543ee879705921edc13187f3033e0bfa131c7d505921edc3ee802518060bf43f787f107a234d413182fe863b1fd44a5831b134d09f613e8b4285fb0f5c31a8de708ea37620a2c2fd028a109c003818508660b0c48f89510a360c7218bc2c310810bf60198145800e051421982fd084e0c560038315062e168418e83950c4e25946f1433585060a8218ec025041e165c4a2831b8216185a18bc0251d9205ac1074315811200944e28a4d10c628fc4d3894b033e1684164890f04be30141e98df6828b0bf4213843f062a1f0c2cf87fb0fea009428d87dd0fe6067c6c982c9180a1f443db845f0ca605146d8431581121e5a17ec427000e10dc3fa80070ff6146c60182fc85ff097c6be8df685fb009472587ee85df203401142d784ca09ac05c42c1814a02d40d642bf891602e215ec47f0b990226163808884770b8c581410d821a08ea044c2cb1296254428d8088856b079c15040898596001c3e18cad011200944a282ad1c950ac66bf8944855f392c4a242ad96822522155c20109010aa60fc860103ed0a4e0fc81f700721802044c007007a0b2c3e1404b8b123ac201ecead1956041421b81a7080612e4259803d070a1144044402d8a2e2322003c0070096250a003c02d009631ac00340ad815a0bfa148c0ad05810a0605682bc828f02b40a34011815a0042030c0ad00c10606056818080a702b4029427f815a387a13ec0ad0b7d09ee056877e845b02b4116426f815a2c9a130c0ad160d093e0568d62849b02b4721424b815a2a92120c0ad0a1908fe0568782847b02b4671423b815a1d92119c0ad1cf5088e05684d8843702b473f420d815a2f8a102c0ad1ce107fe05683b283cf02b473741d3815a0a420d4c0ad0bc9) (q (ReplayFast.packedGroup 6 0x25da08cc3cf06ce02d408c83a888bb09940fb41798b1a05e46f343b38b3a0eca0d9cd050365114e2c78d1507ee2a42198c33108050ece12783b288a313346ed430981520c22225ca310856288a0d9c1b302d51126500820e85fb280417e8700842b27ec28b89f483b7076c10a44478b3a0a42222c3d108d634d210ac2150391062e0c58816885310bc215896a832716cc0c94415833e3c02204ca7908562a5a200cbb5161a2a2a018c48d006108e611c842f1525053e0a7845a87d301dc09c8af4877f16541df43e18f36118c547421b950210bc55941b59ac23514545416f82de0f8400581b50a2613942c5821b0fa90f860b7800b01110f362dc85b513f10efe2cb89b282f311d40bc43418dae280a0bcc1790b990ade21983d508d206045d042b38af60faa0b7c00b123d0226161802e80670d04285400b80660acc15b800b02de02246b887fa8567002c044816f05650ede172829e86ff398c089416f836a144c2b3816f0ad10de61f082d485c30b8c69e429381160fea0b0ccab05c1002e0198161001614643fb82b71299002e019800b036a144c4a882930ff505860b080330a261f3a17ac82310110b6618080ac8567254428c894c84d3022c0754267824a12c20b0c00b01120582113c4c7099209020c9c5b511ed05866b988cc8297099c1bc40898066144c6a9400b80660224026803302c2089c0058513185206d40a4808b0f4203ae0c0884a8113144c04485668017002c0c940898066089c0b0810107720efc1db826905ea144c0a48c29036a3b0c01181e7011613941518583059e0b6404482d901ea0a940a581dd01710226075808884d305841dc803302020eb428988cf0b66141c41788bf06fe21f2113c5130ad200cc113877d0a2600cc113826904e213a40b08101056631dc01c82f5030606d41db80b90f8606960d2812a876b3acc2ff439b898a30ca1c2c80f004f2cc457e8b8b004e2efa1becb5b0a710b6e16d829a86a3275421689d8847329d42168a6a82c300cc0b0823905eb144c0a481b5050613a42728295098e090454842d58b4e0df215bc1b50a260a4e141821a84730adc4a985930066144c4a684e5098a3afc4a782d10a9e361472240159b0e0052113c033056e144c0d1c4e50b160b520c9c1b50a2613a4272832b0445058601981010326144c11382f5035e068c11c898909d2139414985891d7e07741a882c9058626447598dd7010a115c4078bbf16622f540b0879686a3064c3e142f583261e8216ac583073508e611382b7006608e40d18513029206d402780ad062e138a11cc0330b4e06d4289804f09c60c8419481e7073506a60da851309d20c840d44227832600cc2898441064a13a20c9c03305aa0ca419081b50a260ed40a4802303ce086c17a83510872040427285831d7e28f40c981ed0a260a8c1a8856f16aa10e41c2822704722c6447c419383fa04cc1388192876b00cc16a832106520adc0da81e70a2613942c485830ce50e6e150829f02923a2a1c4c58306d7162c2c4867286a306d42898c29064a0e6c27184c903010bd601982f508661dba17ac033056e06d428982f5009e138c1948149062e02b2027c4c7009d0bd601982b7036a144c16a83210652079c17a81491ade008c0ee85ff07c20c5c733819b057a1df218bcc810acd0bd60da803305aa0c8419481e7056e144c0a48e8c85ab00cc28984e8857b0ef41da80b8856f37fc0194189814a02d40d840cb8b420b9415e4033800e00cc0c487f480670624065803305fe252a01ec2c70079062628b81890fee062401980cb0a2e0bfc4a6424d862e204209ec8050856204a065c0cb14360934514842b079a009409e424d819600cc1f481b5149e252c14187f50eee18ac4ca843505a207643538ded028d056e1a88e1a8197093401981890a26145c0658a2b143a10ac1e68025108a388450740cb8312145c15b81890a2e009450e824d006621944a682c912220acc50783191c2a0d3406582f5146d00ce003803281cb328c6194033880228fc2008a4f088a00cc200815b0b5e03941b58595080228a423389c5088e218a072c0e503122d0a072c401147e03942008a4e81cb10242008389151a0394161896081cb10040ad836b0b2a100420a84670586211c4bf841b08521a0c342868105aa198c3358a7301c910562008a28881310041c48a8d149e10041b583890b2a1054385896114ca0b2c233840910d11056200815b0829111e1698408882b100422382d310c61054514444788022712222c4010fe90e261c48033880200ca206c81f085e200a1c4c401147e10041f48189149e2714169894b059618ac4ca886303ba000c6eb82ed1d6628d422e863707110dae200818906d627cc161898686d710040c48ab50b262ac41698827081a16bc4c382cb10e6067c34f8dd506d510362008189156a2ac4169859314ee3b144c382cb10e6067c001869f08522a9c22f8cdf1529102e17984a48813067c34f44018312145c52a84010312145c161894c8803062428b8a41138e145c0c48025049a16bc4a682cb10ca364c3e883ad1c050ea66b483a9079d0fa60c4802c87a7134c29c402d805a231a0e3c1c70a750f3e1eb8ed48767022c2c7438987ba1214316411b87ae163a072c59b161a0f346a280e50816103408d865b0dbd0de646b842d11b50dd617180b885b3) (ReplayFast.packedGroup 6 0x165c4094293850632d414a4135897a13da04bc2c30366025c14989ed0112002c2dd8d91041e19341e68577102a165409a862b13fa21dc1688bf08527025c0448557102a035600585b10d7a364432b83e50b7227dc4f1829301aa274a04bc1b3012d08562658eea812f025c10a83cd0112002c68685b10ae215d42cb85dd0cca185c07b83ed19ce299a04bc2150112025c35e43cd8112002c14180970d7a34342d885710aea17742dd86650c363ae40e6c3ed10d629b44ee81cd14e1025e33186570b72276c04b42158112033410a808900160f9435e8d0d0b620f342ba85970bba199430b80f71dde0fb453343e58016195c2dc85b513be276c060421581123bbc00582151a1a16c42cb89b514cd085600586bd0d8a195c34385b90ae20854149841b08be0f9210ac6bd0cae10542b885b9042a27d220ac6bd0cae16e4362868700160a0c20a8eb9018110564ec8855082a273a2acc5351b2a240c48a8e5d122d155e315899503ba3acc6eb864e894f154c131417982f2129c69382950b0a02546f3444d82721132149c5b106be12a41898c9f198a1d8401d82930a6d0d461a8842b085e27922a9c5b70b72264a255c7d90f6a12ac3eb441b93de106c42b40978b6e15ec1f689d680c711d42d1809700c638ca10ac9d113e2278410a86328403080476b4547884e108c641454180f2046a28fc4c5039213c227fc6a91b29122e18c8dcd103912163ff880b02762092238c3f9050d104e31b853687a70ee41c786eb023d0d2623b848a80ab015404482fb02d50c962918c768527162c14a4287839e13aa09fc427027e2622142c0390bf2381c02e423d848a06b425c41eb9d3e09da0e2c10f052501560e2805502d5072e64381f4838b0b0c017850502d501160228348831b1b6c11e832c82ff0cac242405180a200fc3988303097212d4197812702fe11c421e405585920b0c0e584c500aa0a5414282870a3d01560e585f3007e072c26281c50a8e015416482cb05860c0c197838106b20d7c0c68051097212d4093843d08260dfa0c6c4c503d62cdc29c81bf043207d428c818d190e12e425a84351c8d07ae2628e0d0aae14320e5c1c50a8e0b241618525065a072c14a853d09d507162a3805505920b0c0f5878f0a4a3be4192832b0646081414a83f7068a09042c785510b52071427d41eb8a8e01540e58295021e042c1a282a903d6316c1e941cb85920b0c2c582850a1a3a7c0e581f6878f01d41c7434582160fe4028854085d302cc5948344847b0ccc2c1835c80ab01540b541b7871e0e341e380db047901561648055052a0b0c2c58285050e156209bc5f70d620e3a02ac16b0ac6154c5b582c305d20b24165808909ae0a8c2828329064204dc2b780fd004606dc27f8e7d17ce0154578805103e62f2a02ac02b00a913fe012854701120a8c289842709fd15be26282e9035e110461f8b370a1a3a7c5e545638a8e154c0858227021e040c29282a918b613b40b5456180ea09dc070838e8abb01e42adc06f09d9154e0b58553052a0a1c142858b05860b242acc02f0a3f0a8c28f85051c1a145c28680390aaf3a7c0fa455382d60b0c13e802f098a141401f832f060614da0e3c637038e0c3429b4551816e029429c8277037e07d22a3c2c31a0a00ba2a2ce9d03e9150635884b88a6b14d46d98a7c8a7b13441aeca8906b914d65438da3150914ce02d852f835604ca296c5b30d9d147653a8a6b0bd229ba0f5c1fd03d607e228bc505041a14da050c0b30142145a28dc5891df2022a1a2c4990969071e1a28637016e071a285c01f0a15146605980a104ed145e13b8ee48a2b0d8c1e7450d843e14e2285c3631d8d0d761ae853c8a0f319c22b42b18b7227da0dcc431056234540dc430188620ac418081b888c7236c23188d889ff336c4dc434b8a520d2a1d2c3a50789082e6d5820b004513ee0b1853689eb14a427244f384ae2e6a26fc7fd0b821fda26ec4df09b913c6282820d19d113b629c853b00e201e21bfc03f06fd13ae01f833289c71d643a487350e061bb43c2875084c70efc10741cf803e003c089405580aa06862f581ce82ef098c0d08177148d137e67f8db514b512461d5834309f2124226ecd7514b1059e2d3843502cd0db611181e71a150b0659f836d191e0b0471244898c060ee42448245184d1306260854f0b82101c27a4489877205fc711445b87ae1224181845a84672b6c1278232843716542c9821a869f001c4a9431d8b42077c6888521069d05ae4d585b5123e0b2432b86ab02d605bc18e81b3114905ae3ea816b123e2294395827a89b31b6404283bb0971133677f8d570c0a03fc0848222895f165c216820e89570ebc62e44a98d7a1afc3468b0a82bb10d430183b9083a388c0d5815d02fd129648b842b1231128653d842b1531111e2618446893725142158942885310a44ad842d12bd122e13f856c84f709ec2c587c488c311846d2448987ae3a046b4424989860922243cd4f09d112161918204857f123415f431d935223fc20c89ac84a7001c51141eb84a607aa113c6051dfe089c6ab404f8986013a121c587063904ee217813a8027004c1a3400d803200320bcc58702f10316182824280d300ac062406580ca01a2240c3d91c8109be1b78b1a801b0034137447f85063a32237c86d161a21c2236c7df08561f821d4c083007e))) (q (q (ReplayFast.packedGroup 6 0x3520adc8151402071c1c9844b1cae37e436586b714e619fc34883070982056c50341c7902a11220bbc08900c20b2c0038a01102a05dc00581c704720e4c2258df90d961adc53986950d220c1c2e0844308be0d343748092860f283c7748a1c847302240038061039b002c22441c78112001c030800b084e11220bbc00b0689056638081558da2083c30c86670aea16540e640c387a2113203cc15504bd01d6184823080c3001404482830c2e0b2c0bb807900ea169c061810f02060c7c2ad80608187169c16582c30c2e2cdc19a83150a7206341dc81c70882354203ac07902ee022416582c30c2e001c0028307021e040c11c82f506ba05640ec82a9018609c403a856503e60e3c1fc823d1312097e247838480f305dc044861705060b0c003800b00f2169c12f810f02060f5468583ed09a227b42b184271b05097e04480790b4e05dc14182cb0586185c0038005166e073c18a833504be14ec1d0818c84bf0f740ee81c50bfd01e604482c30c2e001c1418307021e040c11c807904be0bd42bf835100420d921a8c2a10b0a14dc10683fb136215141a842f58c2e040c087807905060b2c16183d70a160bd4120425f8112185c1838103021e001c11c807905060b0c002800b1d520e3401081d90542161412f83771b050e360448617060e040c0878007047201e416582c30016146c01185370a2a0c0c1fd8377884e27b41b1c815041d0c1e0bb8089000e002c18343518542160c29c4307902a320c103418d8ada07bc2b340d5990603520bbc0890c2e03dc14182cb0586001c002800b0eee042c07e830706c620541a8833306ba07641bb83ad0ec20ee40c68b5505360e342d882d1069a1af433183e102ee191a1f0c4010a390dde2b68075031a0e3a199c01b06661cba1aec07906ba008a1b1c777050618ac4ca830903b201e40a34351800e0b0c04482830c2e0b2c3bb810b01fa0c1c4f6881506c60084269835106cb0e8429b4351801614dc707835086c70b0c04486170eee03f418a84ec86a3099c1a2cb55041d099e13384b4862b31a4650829a860f2c9403c819f0b0a3b541b1802305eb07640e4821904bf0a6c0e2cdd71d66115a061c56d0d6207d204bce0f06ca173c05a8046800b06cc0448005012e109c061825f03890a0600d84d51a15097e1ea83fd0206043c1418d0b07f61574183841b09a908e61848ebf1df107160618089000a185c087841b0dc6022404b8427000a0b2c06186170586043c0818239000e07142928989082a0d140ee81fd0a3209dc723841084730f5c31c8ec70836083210dc103021e008c68a81c48187022418d800583660b0c1658004806f13e426a8cf6800b02240058097000e001406185a7006e109c1418617166e073c26a858f19ee086c09b847b197602fc1da413788223b9c25940c38586062a002c2c301121ddc0038097084e0a0c09b85a70c562654061830903b202b40028022826f02240058097006e001c165825f062a08e45008777084e0a0c30b828101ee08946fc844b026e136417a8341944210ac51742f58a862e5c6444137889637e42928315011a04dc19682f50a862fbc6238c25166a08bc1bb8906862b280420484a10cae1aac36e83e50ab210ac54a42f594020bd425f84bd18b2246a09bc8151402195c2ee86cb0d2e1b74332866d026e0c541a0854f098213bc2e143418bba1994555846f153e11144ff4315956e2abc54383411a56298217aca0105ea17745c386890a6a150c2a4881d14b90bd662c84a484bf02240038557006e1ddc16580970506185c07e828104be0c243cc8712850307646f282518a32094467c82310391097e14080231d8e13e41a683931402002c2ee86891bf2112c6778def0a862f2209bca5f15361dac53f40c385060c52024c5a105c6330201bc2c30112002c04b804906a2062c213861705962cdc0e7825f13da086c149811301861624033841108be0bd401f80370a4a04dc0ee81f885eb195c36e82f51056351c3f342f58bba1a2432b86dd05ea351c54187e885eb20a43ff880b0632143a061ce8501861432149c0ef05a9086e4f682f50f721eac10d8db10a92202c4f5882484bf022430b80f705060b2c005809700920d440c58427052633dc6c484bb05ea1ee43d5840d04be36c42a4848483170dc423687bb031604f472e854909fd0d4604487770c2e03f42ae848b0a1a076429281f903ee016c0f54239902a08e41a88a690fa20b4c36e8d9707c21ae2245c1dd1d3e379217cc2590a71097e2d985b90af6274c24589e2833f0a4409cc1d9054101260248097084e02241658579190604e40658479082104e62d082f50f72097c38685810ca634f42e482d108be0be40cf880110361f9409c875e8b031f4432b85b70fc515e62d08d271dde2d72024c097011201243bb82830c2e03f42bc89950aff31a427645798b42156c2a0c0790a82163c0108c8c8aef1dcc215877a8a8301e40118d2d0a6d01260668048812f06cc1618089012e001c0058617021615042b0ca010ac504de09b856103f915be18f84d50046163c1fb872e8ac7083c6c885951055150604480970c2e042c081810f000e002c141855d1a1620542d886bd0cae36442dc87ea8837076420ac52505510c7e18f8d2d0ec50f361e6820e87db2ea42a040978596025a1f2ce5d0a92365448243cd8b2a) (ReplayFast.packedGroup 6 0x11246fc8e5708960d042a18db10a5a11ac4854063800a017401b8617007e004c11382cb0586061408980ef00c6148c3e2870f050a0c5c7108ebf010a3b7461f8441038a354412f4063800a00dc30b803f00260b0c03184e11d7e39d402b861480c7004c00280370c2e0174113803f0596044c07782c300aa28040058e850165004e002805d044e00dc30b800b0026139c636872f098e018c3bb80fd0045018e0688c83007700941e6402b92ee00ec3b08085070e02946e84013806e015400282c3050616840de805d044e185c07b82cb00160c4c01f80130056018c29187c50e1e09ec2c4808500e22de45e2838b0ef20eb40348ce5084a109c22f80790b6234342ba85fd0ee501e635e86c50cc61a1c1f884a30ee101a6036876d08722f045f68c2116662f5c1178cce80c7001401b86170016015402e82c3050616840de802b01fa0c8401f83130092089c07b806300d21384111806b013a1cfc13b822b0e0a39642fd40698b42163c1f380cd16d63af401140638c2e03f44ca81d90046339c5b5402b8642185c01f82830b42089c165837f09c20aa414f82e501aa089c1b784d7087a320c5f68c21037600ac0f680cf186201ec599402b97da135c0fe8aff005200ac5eb405d80aa001401b82cb0586185c02e84e718da162426380630eee03f4011871309c5018e00280370586015402e8c6d09ce018c30b8283059601a403c40a1838a0a7a03cca01001601e42b08427187e1fe409b86cb08be29cc26f407999060d8a034c4c7023201a202ec055000a00dc16180630c2e0a0c02e810b007e28040058091064a16442d38345041e37e422583410a862e5c21384b108be14b202ec0370c2e0b2c64a8005006e185c01f80550586018c14182cb0646040c1fc811900ba280400587c51a1601e44c4856280f3028472383a50479018e02a8005006e185c16582c30b42018c27385cb05ca05cc71480790eee03f402e407980aa001401b82c300c6185c2d085cb05ca05cc714870118da139c1658079016a0346068804e81ab162416a80d199ce110205ac00b0167320c1e64079898e01a6271824080c700dc14180050b42345430b803f00aa0b0c165832f1a2a00fc08183f70232163c02ec4e30445015600280370c2e0a0c16582c300163bc428284c505f6104c01f8055044e018c2c285910b42169c02e80fd06ba07640e4821900d2049c14d85d3038a066c37489ed1d0e083a034c21903b2002c0fa81eb190e03846a48e4713da12d41a2405d807e10f46418b37196a14dc286838107060d6405180b305d2017403c4063807e398c09c835c80ab185c282803f0586015408580fd193a0c5427840558506185c28284c508a6168401f82fb1de20b2c64a82f50646090427d80a500ba154201bc2c3059600140b58ef10a0a00dc1908329040a131420982a300aa02d414a80fd06ba018c6f58c0701a201a402d81f10846147c2468219017101a60b583291de20d7470682fb0a3e086403440d18b3e103c2e4406382d60014282803706523bc405a8321040a0a5407e835d044e131417d82a300c614e429b8d4918b608641c0851300d2048c25c8b55094d01a60e5813280c705ac0028037044e0a8c2898055084e10e403184a6805701a401581a0816b00140b58ef10a0a00dc1908329040a089c1518513098a015414a837f196a167c64185530b3e098a01bc2c3006d02260bf898080c334546af4037800a05ac262850500aa0b2c01b8eef0a6e301c0b14037800a05ac17d84c50a0a3bc402a803702fe0c8c14a810b07f201840ea8089014321e405a84108113383c29b406182d60bec1df82a30a2626242d886c30bc212ac3ed4037800a05ac2828c9d193600dc14a803f041a17ca01bc16b000a141464e8e0d193602f417d84c500aa161c29b8517060600fc01c80a103ea054c2e48e9f190e04ac7078d2716ba10fc0af8794800b06cc161806101120a0c06a80d1000a00dc00c8280806f185c081810f0596169c1418037004204f201bc5a7050604e40114005800a022403080d501a204fc165828302ba056c30b8471039e2cdc01b82c0827f0b2c06880d500c2022409f844102b70a0c30b81cf166e0a1c01b829312ee00ec089400980120cca09fc0d1011226540ec81dd027e185c07e8146827f0224141806101aa03444ca81d9006e1ddc2d38005180e0e6469886db0666077415e838681a3001406a808901a20b2c0ad842702ee0ee4301824505fe04fc0d641778636262209ec10f020615ba068c00501aa0184044815b084e2d541dc860301a204f40d381ab0eee02141e940d185960334068413f84e2082206ac06101120a0c06a800702ee169c1ea8dd5037208e421383fd0dc6109c10d8cf1027d06e62d381b88473280400582039b22073610781c78b2a29520bbc15b0112035421381c700c2001c3fa8a01001605dc2c283fb06262e141bd8a5082ef022406a815b084e071c14181770541071e3bb810b07fa0f641984177884e02240ec82830c2e1b8c10d413d884e1eec09e846d06aa0dc412684b105a6153c101845f0b8d056e0448061000e039640a81cc81ab001c044861705060b2c030800b01aa169c072833503b207740a38561084e30fc1da8136828f169c14187770c560c24759814704c2008c186842481ab018400380890596002c40a815b02ee)) (q (ReplayFast.packedGroup 6 0x8b41c540ed81ee001466a86bd0d76198c53983f1116a351c22f82671a92118a062c0e50b2616cc050816f041e320c2d380c50c2d03661c085f281ab004c00288ce8167039426280a10a6e2f7c30b40a181ca0c6c049c0050f4101562f980550ada302c0b14073802600143d9405598ea17ca028cd9f07c500c63d28b0d0f4d00a65cd85f3043e02dc0b1401d8b42044a00cc4c50165004e16582c3002600a406a8019003a0b244ca81e3050611447248c071baa37fc00286170eee0144017401d8052004c00c80d5180e26546ea82e1050602d42d0800508fe2d6c68c86730386185c1ee82c90a7234c46738055003a0ef41cb401d800a004c01480d5003237544ca8c0708fe0b8414180b51a3216843398617003a054c1648b5b038614e41ee8d3119ce015407b809302de1c0401886cb0d2a01cc21780a1117101ce43f807311b9024e380816f02a901561ee80f7003a3a4c0d483bd1a36041c213815880a3027475183331d31006606a80510592001c009802905c20a0c05a85a1000a185c085809300aa2d6c0f480ed003235b421c8b55021e17dc06c8102821f00145ad80290026185c0858b5508720b8400281330db23294081cb1910f9024e01480130c2e042c170800500aa07a407680931d2503560038013020600a406a84c3132a078c14184511baa168430b8777005e139c6738b6b0121035601481030026185c08582830eee03f416480070b422b1c26180b309ce035404880cd037a2dac6a58446820f17dc36c81328207040c00340ed8c2e042c2d08283000a0bac33980ed1d15040e009802900aa001430b877701fa02c427a40e18152078401740b18386088c05481e88057088c1484029805200ac00980e1000e168414184c30492043a015c013005601542d0800501c22cdc083402b800a015401480130b420a0c68581c3020d00a6161801300520b84070800500562cdc02a81e900a337fc003402b81c2004c141802b030e01540f186e3048100ae07080130b420b84002805503d207041fb8c6d000d00a616480130b42038402880b102060a0c09b80f700562d74002816f0052083c2ba85970bfa235a015c013019a038400981030506168402880b1026e04940e78c8d0b1e0a1c0154137839e132c65a8dac82070b24081805101c2001413a8ed118d204dc21d8b5d16321e7209bc01305061684058810318d203847688051039e00140668c8d0b1e13f413a816f04561e72092c4c3021f0dfc273410380260d4c05840c5898a0dfc28240b1802603840288b370b420a0c00280551d160a7a02ac0130b420cd2028c2c9000e0384009828300a2037402a8ac707ee353202ac0e1021e040c00985a1050602c41f680548163038400982830b4202c42c780c509cd02c600980050711014600982830b4203841fa858f000a09d40878103024a132c0588ac7076601441ca852b00d608ac37c412581c2001400983f50b420a0c339411385ca0a92083ce8b0b95038630b801281ab3444227817481a310cc1ff40138586004a017c0fd020e008a010c881161a21fa009c2cb0042004c5818d11091a0342009c16b005e00842cf80050026050c12a82591736149c2b440d185ce09645fe816a814b1e743d887a3175a1ea2050c8d511de23cc5cf8884806320e441b8833027620c2017c02f0042167c002816b099603442888edb173617cc05080a504b200c417340a5867e303c2658741082e02946f540d184ae2ff2050c33f1ce502262db80c2805f05ac00288b1000a028445185b90bba1afc01788af02823712017c021005e00142628ef101120d2a050cce7004305ac010859d01422ff2010c2c90041030e18c8b8480e7237c08988d080430084039816a81830c0c070402982de16e42da80c113bd00860148021052a001407b88a918aa229c45185b9084100a613e8294804300bc0b58295004200a404980fd0352042c08380f7000a3bc42a0850505460d742c8831309e614a428f83b901aa08642b6834d194a12e42138b570cc619bc1f880d111b222d406188d6805300840b58227000a131428282a30a6e0e04294843d0972091411e8029041100860b584c5031e035429c80210b9e3b342824113916a2eb446c40ef91c620d447588d307d222da072c0051149035629d85370b060282051c4c5173617cc06a8361014503866fe83668147028c1e18ea881ab3a4c10f40d190a235146b0886e819f29cc72e40b58b420eda059c06109cd024e07e810702f211d45dc8125044612d427383811daa024c1858458815f13146a440a58b16366410240a1815e004a042c5830b0a0be40e2407b84461f12034c50d016e13ea031c1d903ba143202ec5850b06139c76a8c9d0419004e00985ca80ab046469683ce80a3331c2e5403782ae065c0cc85cc8043328412c82e70042084a002c2c90009004e24f85c8800b06cc00280370506185c16182cb00aa0174009805109ce16242c184c700560cd40ee80a080a3004c002805d044e015401b828305960b0c30b800b007e0c8403180fd00f60144291870f04f63884042806f0ef201a2028c321007e002c03c80510b121c4c111407b81fa265402981d9028d014601f800b00f203945aa844b068201442c2819f00da01c45b3857708b20eb422f895480a300fc3898ed500460e0c02881d904a207d203cc8151402) (ReplayFast.packedGroup 6 0x1bec11f403780de1adc365869914e600da03dc04d059d01be01d820e80db03541674015801e10dc0608289002a168405a8144802b0034060800f022a042c00a832b064602f44bd8437007605bc10786b70b761b2c34c865514e600dc29187c50292160c134896900da01bc05585690932210c12e84b305a224aa01bc03b113e225c45084c1119100561958323017a2ea400a402b851200aa00ec04d06560c8c1f983f905c216840f3858f0992138411181e9003a03d401b8d6d02e215a2015c3d71bba046c4ae802b098e0cac0a0405d9de214141cd8138802b0cac191813704d20054111807b025a0174272410b854e042a0a0c6390c5e060421f413782a2116a096c289086e0f5c22d8473029e0aec0e481e10a5e346208ac433026d040e5a1810281cf076407340ef83b21bf206ac50506460cac7788269042e2e6a05ecef104d208745cd400f801a05bc00780bd09360442050c0a10d7a16c42b88c92801f003405e849b001a02f401d800f058a05bc07785b101aa1af2077c00d017a00ec282831302de16c435e80a18cc6028205ec001001f003c00cc00d0f85003e0078019001a03040b780bd18d603bc4cd8111807603e6298820e81df25ec06bc20f0b2a253205ec0cd19ce014e4bd803b00a5015601d805192f6083a01dc5970b2a25ba007c00d02de003c6358d91038e081a007c05505a2006400680c102de003c05e85a702fa1b1c01d84dd0b5a1adc36585e114e6170c47c8a5914b6106452a403b8d8e083c2c985951315003e02a8019001a05bc01d88150936003c27380d706220ae4167400f801a060c00c8055007620540b78051064a148c007803901de188409881a5025633e4256801508aa035e363820e80a30c4c028403b81d210d427284e70f8a060c02e803b025a33ac281817b0ad9015600c800d018205bc02a80bd016231ac05e8d910bfe0a2450081cc817b126c40a8206816303a4273405580320034060816f0626060c64e8c9b028217fc3cc828901da2804213820f0bba36442ba866507d6288a029c49b041d014624d80508077320402984928033006402a80b1098a03040b78413187e110405e82dd005235e401d40bd801a006402a8441187e131420980b1022a06bc05e80c102de035c1e68ac5157a059455f40d79af200a414485fe8163003402a80190a0a0c4c0b78c3f01ae1af433180b10af6080a02ac0c1001a044407c8054827f087c5cd413d867214da07cc2dd059d015608880190a0a0c4c26282a3018200340b78055027e169c09e85a71ade33dc0f781f109f6062407c4055898a0df402a85a71ade04f62c682891d962e6a088c0190222030428284c5001a104c0c18c9d193604f421c8517007204c209ec5ff0512090c2418028822300642628505054603040b7813d062614a408882890bfe04fe5aa813e827b131417d837d0536030202acb5500a100662828313001a03040b78019059e0b7402a8143001a0064167805501820b741448505098a104c189816f0b4e33dc2c784fb079611dc2a380d70d7a198c058405580321414006818306260a8c060816f05ba01540a08eaf086a036202ac0c10512141400682a30a52015424d80c105461414144852900aa006416e813c80ab131467b80548287320c09f4019801a0064167411180c60a6a00cc0c10512141464d800d062605bc2ff81410b42044400c4141893604fe40a85b10d7a198c058857b041d04f62828313001a05bc028c895112e0144450413b87aa0c8c16a413986560c8c1b641199dae18d431c8303023104de1ea85e71a423a2419183fa824b150c35741138a52068a087c20b0046163419f842482170e24273410786d6139a081cbdb07aa10c441082d481f304ac0fa829708a503be0fe8c77007213a2076c13119ca00e473b405d98fa0172074c435009d03862c98b7c81b307c409840d799aa34344c540c1801a247a051c2a30a0a030416380a281ab1f4449940cf928e31ec4a6407583a601d2062c3c10b6e16e4569880713d1025e04b85f28183148c02a40b38dde035c09740b187d6364451140a18566195a014c505193a00a203ac58f0a7e146a006c2c90596004c0728283001a169426180750c2e139c68a8079005e024618482f680f3078c715407581ca028400685a5024a185a02ec0f90ad9014e605856c8043004c00288e1085623b2006c0e50026003427380930992131c00286170eee03f401780b100e90036161800d0166039400980a102de035403c86170eee036421380210642014c1a38b550772040c12280e101d1014e3bb80050c56014c73a8e610dde04ca010c16f01ca0284059800d0026001406a80790c2e036407b80fd0eee064c1418c9d18362a4404880c108fe0c1402e8b911cae1b2c3688a730cce0084459833d01dd01e60b780a101ca02cc0068079018a109c6418c3f083a1222062c013000a033c06a4079992a185a006c2c301420014294800d01660394009816f044a031427a83210b1203b430b847f005e1c4c03c40ed8142035400284f50b1203940b780d9084e0b5464140d9800a004c067c1931b1d031613a8193183608ac365888d10f6222c06788888167001426282a30a52104c06a82c3098a0c4c05080e502de02cc19480d9018a185c75480ed0207004c213810316aa18ac75984228207099c30184d90356)))) (q (q (ReplayFast.packedGroup 6 0x6200dc01500de06bc3e180050c2e1e4416480f71da21254043879c802b01bc00a80210036003c003831b12a5008600a806f0016006c02488930026011c470802100d9012600a800f000a0d3a022c96712fa02244c54031819616842e48d3d08fa0dd200dc01500e61f0a00ac04900de005418d861701ee0b2416180050b66002c2dd861b0f3a1e443cf807705a605b40ce8050802b01bc024861701ee00142d9800b001e36442ee86cb084e199434a80150062011c00d826f06f500c6037861701ee0b2416180050f3e00c46c480a4802b01240378617050601ec3bb80fd002a303c119807900460c3c0ba401580de012403d804700160b0c002800f0b66195c36e8d91084e0cb42938045002a09bc6218d47170a101c47440478c56011c12d899480f716cc2ee866500de012430b80f70506001403d85a50996163c1e587a506320fba03dc06f00161ebc06187a48093224c037800b1b22109c03d8049001e02143e1808f12ea02d416886a708be0aac4a28de1128d023e00581030b66195c36e86971b22164c4a7894d09822512042c5b300de002c6c8842700f6012400781190f8602d405e407b80de012400585b30bba1a240518097010a3644144807b01420a240058d910bfe0b44353845f084e389c1ef8ceb011e12c204bc8951dd2227a042c06f001601242d985dd0d12028c6c884270b7a025c0ef807b0b1a021424d409780de002c02485b30bba1a24051800b1b22109c2de849b012e14cc2c687bd00ce339422f847701621d72051c7c71dd2253a024c89300de012405187c30182002c6c88427051216cc4a6871d170a0c4c1fd84030b120f6407781808183003c0624049912601bc0058d91001e028c14487c300f6002c6c88427051216f402485ff05a21a9c22f8e2719d6322c06385368147224c03780a3001e1f0c06080c58b4a077c05a82148183028c3e1806f001e002c6c884270b6608045a180bd9262251c4208445128902d61808d20814701bc44987c3014616342c5800b1b22109c0508ef900ce339471385330756117c05c80b18d4e077411440a38016364421385bd00f6028404bcd6f0bfe025c12d81d901920a4c7598e61084604cc02c8d3e8143126c6c840979ade17fc097825b1cc10216033824b03ae0a6a03dc1df1ade126a03ac5a103be0852037c8a5000a247a036c319014100666c880190142094a034cd911b420b7c49f40499296126c6c8804880c7036c1e240518d4e08846c8404992e625644c58967003232da023c0131331006626b8018803b133c00e401f803e0de201cccad02c100de002847e80530f64234401d851e076a00dc8eb1d1e237a00cc31904a500564de842b137d003e00780c1001a24a4449400f801e0b3400c8015001e00340b78cad020a00ec00d85050c5e100c4bd8554803700540078cad001a006c01e82ac8037003400a800f195a00ec0b7801b058e00a200dc01b001a00540078cad018205bc163801d020a38441958ef103ce13142d080490b1e011c0ec813e803b00ec028401b803600540078cad001a05bc29482a3113e16d401e806c8037003400a800f195a00ec060816f007a040416382ad006e00a200ac00d0f86006c00a800d093602c4635401b802a1414007800d02de0b1c49d80d6802b003c166800d002a0c4c00780c102de006c1638c6b1276083c2ca80a112c5006e00e849b0f86069c00d40299276083a00ec2c712760c4c03481a700de006e64e8435026604bc01c8a9100360b6200ac01d001a003c0518063098a0a8c18980c102de31ac00a8068803b018c060801d0b42349c014401d8182003c03a800d00c61314151831302de005400e806880eb00dc080406981421f1a031c2c7001d01761718eb6808f168414e80b5027a011a01bc4c50b420b845cd85cb0a6e172416e83390e59007621384c50316104c64e833b00d100562948c9d1936018c2868e9f0a6e07d402c820c801f00343e1800f018200340b7801d002a00dc08a803b008624ec02ac2ad041d00de006816f022a00ec156802a802b005400e800d001e03040b78ef10a0a131402e832b064600ec15681e70b621af401b85a10236163c5cd83f3011608740628656806f005400e800d0182003c02e803b02de0ab4282832306560a8c29484c51de200dc028c20f1b220dca01bc1e700ea03bc2c28181004603d415d8538803b0054007800d086e007401b811905fa1adc34d894f12a2033c4a040378182010c00a801d001a0304007810302de00dc2d985b514b100de01d86cb14e6253c4a88953024a0bc431e402b893a083a00ec00f1de21414191832b04d203040f382a3002a14a400684c501ce03bc1674015801e0304006816f022a00ec00a82ad005600dc02a801d00a101b644b84af113500762d08ba9023201ec167801d020d01561568a0100dd00de015800d001e030408a8015007605bc778850505f60cac19181e7006e0154170809680ab0ab444d85b10d7629cc44b88a1155a171417983c8806f131408d85a1010a2e6c5ad829a8057003400780c1022a0054156816f006e0154060800f022a005401b800d02de2ea401585830f8a227c44b889b0b6a10b4037403781820a240078ef10a0a0cac1918b9b043a146c0c08023057603d200ac0c1001e0454006816f086e005403682fd00f600dc2d082e10196) (q (ReplayFast.packedGroup 6 0x11c01e82ad112e165c2d886c50d0e1af4337803d113604146b58313007218bc1e584611131011e00c80470016012c01e82ad0076081a025c5a503be14840258eb1147a133c0864047912600f4156800b008e00ec2d886c30bc21a640344047808e0062034c00b09ae149401d8074808f041424085a500d2077c19382b48033006416580148033011c00584d7093600644a04047808e00f400a40478636224c0058015020a0b1c023806906260ab426b806b0ae6136c34886c3000e3682035c00b002a0414163804700d20c4c1568d6a80d3319401c4047855a00ec2d886bd008e18bc1898d6a80cf004c0028066803b0b2400e40278b4a009a00ec01d0f8500a60598130804f0e7428481e307610076449802903be009c00e81211add007616680690052077c2d2800b09ae0054042801503be009c039801d1d62029c05482c505da08c2034c07300d100a60008893059a020c013802904da24b400a4029859a224c26b8015005201ac038872f07160c4c1d68951069e1ab44a64029802a00ec013800b0052126c0398da10d861a642f0807589ae25441a7894d0a9204d43ab8dc080830eec03f826b01c500a60208027010601d421b802904d2079c0ec811d03ee0974045831312a2253426e8ddf074d022e6bd83fa80eb168406585c908fa022c03a40838002020a045c1dd08b9020e1668083058a00ec0058b79011610a4107408b810600ec00582ad0b621af4337809a8107002c01d80831136225c21685b10d7a1f4416288908107020c01d80270852002c2d886bd0cae10e456b4083859a009c00582ad012a09b40398da10d7a1a34041894f19de0c4c0fe80a1010d020e0398015012a09b4013808307ae18441af85f1058a2e440a684970ad5020e0058073002a02541368027091e01040fe81f7058a0764041808b05320e8c0948aad17b10256156803b004e002c2d886bd0d1a005404a828b03b202640fb81f9129e09946778313046e06da04ac00b00e6005416282ad0076010404a84f902820c4c3e6894f1a92160c0414095801601cc156808f80ee028a041c097011e077451e404180b20102013c2c9004d019e2c9859711d9009e4498001004d017e0ef85a7086a0a6c7578c65083e019c23c81d70495009e16680050f86001400584d70106009c2d281df00be0054042c009010a085424d8da10d7a362c015408780ee195a042c1df010a1bdc11d807583fe02e416b807f01c5017e01381df0b4a28f42908005010610e400a8b6b00be01d4043826504d607cc04a81b10256032408b82c5013d028e66d8da0813f33e40a98aa10a0e0ea204ac2db0536398409940878106009c290801509ae2dac0ef85a5147a07d402c824f0a2231fc6488d1d070d01d601381df0b4a085202fc02703be02142d28a3d1db2054c0028083002a01d402f81f504d60b5c0d88357025603241d4811680bf01641278dc909223442013c4d70a4a005402f80050106135c292826d002a021c01d849b0016027c0f8802b000a002c24d826d010e10e416280270b0a04cc098809501ee184403b8154804f0b140ee843904da021c013828d0266398414f4027800a09b404384d70012009c0ee82bd0319009e24d843909ae04cc09881950322032427586f3004e3314556409f858a027c2c280050106126c26b852504da005404380a30076002c2d886bb14e60a6c1688cb30be22ab4654834e813f28f404f40a38076002c015409f800a00ec00580830936135c292826d002a021c004802b04da07d402c81e5011d021e26b80090b420b840434083800a020c2d281df002a01cc03484370052007405380a901560b1417683430462144200ec4370052077c2d2839d013e02940518289003a0e7c2c740a39cc2028a052c0b71b39028e0ef8e2b026601640f3409f83be23ec550828b01d501a600582ad058a01a2044c3d709f2034c0c082ee8107135c292801500be005426b8525000a00ec00582ad0b621af4337809f013602240f881d9010600aa04dc2c501350226005800504da07d402c80890055028631c81270c5d027e00580050b621af4337826d0b420b84162808701372ea438f86e70e461c5467d872081070104162809a8083020c08483270081026e04583a30c4a008c0c0809f0256062412381910be2055a04bc08b011e0a3407f863f013d023e312802281130b14044828b0131022604583a3024e120414d8e5f00460be46eb809e810f15b42e585c903360af2042c2e5053501ee2a485b31dda0bc407040778b6616dc4be407389ae001a036c3b91c4609141a4405f877237a47104047806a195a00ac06d0016017c0098005008e005400786170f5a239c47a80f7063601be74788dc80db01bc02f404780be001400a800f00de011c18d87ac808f01bc0058013000a005400787ad0586237447a804700da164c4f588f080df00140078015115901b62d982b080bf003c00a894a803707646b740158036005400288be8037250400ac01500de002c00d8073000a004c18d805f029601b46c888e080bf0c6c3bb82c300260014007862b132a39d412d8e610016006402f8427026501ce00a806f0016003c03982ad009101ce00d801500de003c00580211a42179c19b845f11260d3c028c5b30d4e195c16882d30d2e17fc14d828903a2077c04d8938809336441a7402198d6) (ReplayFast.packedGroup 5 0x766ff84871aa60ca40138d6f03c61404056401b8de200a200bc1a7026604bc25b80168023006c0088435003a04c409981a70469007602c80230642139a004c1a7019a0b1c2d08031098a14f403e83bb010232e40f380610b1e03cc07d400791262524005803500120b8401c8c070732007413f80b9000e38bc01287c3129a037c06d85950aaa04ca004c039009624a401a894d0b2a25443e1816900ba00cc01284050016195c10786ab084e31ac5fb80dd009e26042f38cad0012042409d80f106d20f044a0808d08be0afc03283af0abe09e405d8caf0a9615343604039806a168402588fd0076002c0128054806b012c01c80511bfe0bec00587c3129a00d42ca8c6b005501460258039001604041568dff128a254c420881508ce084201cc953009624a401c89508097000c4a5404980160442019c01b02d20e6c019800e80331a1c00c4045902a012c2d840338a7a008c1948504804f0c8419481e680430a2c08e401d83be148401983991a220b8413f82bf0ad6036c29081fa8033119c20585c4802f048c03184b88013006c1ea843301a2007c076400380061b8c00184d7002e1bec165831b0012005200bc003000a1c72001c00301261f0c001c0190042004c315899504b60b0c1768017003a008400c800509ae0b2c4ca862b04b6004c00582c30c2e1ddc4c88eb31d36375c63480fd08ca193c001822b0a4e169c12781e3021d008644980210032009c02f8045008f10d4036404589ae25441a7803980f62532013c019006a31ac01340219126005400c80390041006e145801a807310d4299805f02ce00d400581a719ce12dc736845f08f602e405f833700a201144ac4021803200d400584d70042250201ac03516860adc14581e31add00d665680148033006400280350722006400280670026002c1078d910b720b0c45e403586360062001c88d110a20b4441887b1a12000a00cc0190936009e00584d70091006644980350072006400e8027086e0ee41d886031c4606ac08f822d07b60b3a013c0270076002c15685b10d7a007401c84a90626011c043804380860b3a023c0350072006400e804707ae07740ec81411d0613e41ad814f0579011e31c862f024e07e40fa8565078d009e01a80390032002c2d281df0a420c7451e8027008e109c047404b810e1af201ac893003a006426b8035086e0ec40ec804b0a4a07dc0fc805b00ae0a6a025c437076207641458e2a806b00d4156800b007616c436185e10d32135c2928074806b00e400c85a503be28f402382ad00160abc03b8ed90069011e1eb8089008e37d40698180808f0f5c044880d051208ca01cc0190016))) (q (q (ReplayFast.packedGroup 4 0x1e000831b000a000c3d640019126001c000800700120134025400980121f0c025800f099a126c682804880131f0c003804b001e1334004849b0082341401d800b098a141401883130b621af43618d490cc61a6400b8011002a25c200bc1b512cd005624d803b001600444b786a10a920b4414d81d109ee15f41f5895a802335144a14009928a012c007800916aa002c2cb85b10d7a198c0088439000e012c3e180f90042131428282a31b320c4c19080231a8a288c2d08e6301b228f2008c00916aa012c6828011001609cc2d886c50d7629cc00c8982802300440258d0504e600245aa800b0b7a00aa008c04b0546144c28283131a0a09cc0048b55002216c435e86631a8a2872008c00700960a8c289800916aa152416286a1107639aa004c7c30096133400740078006001c3e18009086a004444e80e9001e007406e801f0226339c2738101003500463e18009000e000c0088ce7002a04044a54015808e0052008c00700121f0c21a8011002e0054008c00700121f0c02f8435003e012c07480108013224c025800f000e1f0c0258025007a002c4948027019a00240294027800e1f0c0258025007a126c494800b0076009c057802a804f002c0224025802a012c3e1800b000e24a401d80250936010c015820f015e01da012c43701b9) (ReplayFast.packedGroup 2 0x2600380010506000c71c8009132a078c01782948007000400680070002001400182cb006e18ac4ca81bf0586185c16488870026264474d84650a4e00b4115400f850601e2005c005090d00260018001000a1eb2003c001001a001c0008013000a000c00780f700160022007c61700010026473806f11e9)) (q (ReplayFast.packedGroup 1 0x1c7400040038006004c0484003800a000405580a9014e027468c829b00260c22000c003000e00041418e39001237fc2618c330c2e002c01f800f0045) (ReplayFast.packedGroup 0 0xc000891e80070394000c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24103 : (runProg 6 (evenMask 217) (s24103,get4 s24103 0) p24103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s24103 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4861 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5583,Z1025,Z1025⟩,⟨(R (R Z2187 u110 110) u122 122),Z7619,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z291,(R Z5064 u20 20),Z291,Z291⟩,⟨(R u57 Z1254 57),Z5782,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2438,Z3758⟩,⟨⟨Z473,(R (R Z5223 u36 36) u100 100),Z473,Z473⟩,⟨(R u65 Z1689 65),Z6897,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z4200⟩,⟨⟨(R u7 Z707 7),(R Z5398 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1951,(R Z7279 u75 75),Z1951,Z1951⟩,(R (R u57 Z2948 57) u58 58),Z4648⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4884 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5669 u36 36) u100 100),Z1072,Z1072⟩,⟨(R Z2239 u75 75),Z7683,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3472⟩,⟨⟨(R u71 Z320 71),(R (R Z5087 u20 20) u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5815,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2463,Z3806⟩,⟨⟨(R Z519 u27 27),(R (R Z5316 u26 26) u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1744,Z6971,Z1744,Z1744⟩,Z2699,(R Z4284 u26 26)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5445 u27 27) u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2007 71),Z7347,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3057 121),(R (R (R (R Z4756 u12 12) u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4940 u26 26) u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1137 7),(R (R Z5688 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7796 u119 119),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3531⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1499 u125 125),(R Z6219 u75 75),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨Z621,(R (R (R Z5352 u26 26) u36 36) u100 100),Z621,Z621⟩,⟨Z1808,(R Z7089 u82 82),Z1808,Z1808⟩,Z2826,Z4412⟩,⟨⟨(R u65 Z851 65),(R (R Z5524 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2077 u100 100),Z7393,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3232 u64 64),(R (R Z4785 u12 12) u26 26)⟩⟩,⟨⟨⟨Z194,(R (R Z4995 u36 36) u100 100),Z194,Z194⟩,⟨(R u32 Z1202 32),Z5751,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2402,Z3677⟩,⟨⟨(R u71 Z370 71),(R Z5156 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1595,(R Z6758 u75 75),Z1595,Z1595⟩,Z2589,(R (R Z3988 u12 12) u26 26)⟩,⟨⟨Z654,(R Z5376 u26 26),Z654,Z654⟩,⟨Z1911,(R (R Z7209 u75 75) u82 82),Z1911,Z1911⟩,(R (R Z2900 u54 54) u64 64),Z4520⟩,⟨⟨Z954,Z5548,Z954,Z954⟩,⟨(R u121 Z2125 121),(R Z7510 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3335,(R Z4817 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4865 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5655 u36 36) u100 100),Z1044,Z1044⟩,⟨Z2196,Z7623,Z2196,Z2196⟩,Z3425⟩,⟨⟨Z296,(R Z5068 u20 20),Z296,Z296⟩,⟨(R u121 Z1274 121),Z5791,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2443,Z3763⟩,⟨⟨Z481,(R (R Z5248 u36 36) u100 100),Z481,Z481⟩,⟨(R u65 Z1698 65),(R Z6913 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u119 119),Z4228⟩,⟨⟨(R u7 Z720 7),(R Z5407 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1973 u118 118),(R Z7283 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2961 121),Z4672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4893 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5674 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2243,Z7701,Z2243,Z2243⟩,Z3498⟩,⟨⟨(R u71 Z325 71),(R (R Z5093 u20 20) u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1459,Z5831,Z1459,Z1459⟩,(R (R Z2480 u46 46) u64 64),Z3826⟩,⟨⟨Z590,(R (R Z5321 u26 26) u27 27),Z590,Z590⟩,⟨Z1757,Z6980,Z1757,Z1757⟩,(R (R Z2717 u100 100) u124 124),(R (R (R Z4322 u27 27) u36 36) u100 100)⟩,⟨⟨Z799,(R (R (R Z5449 u27 27) u36 36) u100 100),Z799,Z799⟩,⟨(R u71 Z2018 71),Z7364,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3069 u124 124),(R (R Z4760 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4947 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5693 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2318 u46 46),(R Z7822 u119 119),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3591⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5133 u20 20) u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6435,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2542 121),Z3868⟩,⟨⟨Z635,(R (R (R Z5356 u26 26) u36 36) u100 100),Z635,Z635⟩,⟨(R Z1816 u100 100),Z7141,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2830,(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R Z859 u82 82),(R (R Z5528 u36 36) u100 100),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z2082 u100 100),Z7428,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z4791 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5015,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1215,Z5758,Z1215,Z1215⟩,Z2411,Z3715⟩,⟨⟨(R u1 Z398 1),(R Z5160 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u96 96),Z6787,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z4064 u27 27)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5382 u26 26),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1921,(R Z7234 u75 75),Z1921,Z1921⟩,(R (R (R Z2926 u118 118) u119 119) u128 128),Z4544⟩,⟨⟨Z966,Z5559,Z966,Z966⟩,⟨Z2136,(R Z7553 u82 82),Z2136,Z2136⟩,Z3353,(R Z4823 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4870 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R (R Z5659 u36 36) u100 100),Z1050,Z1050⟩,⟨Z2217,Z7639,Z2217,Z2217⟩,Z3441⟩,⟨⟨(R u7 Z304 7),(R (R Z5074 u20 20) u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z5799,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2449,Z3780⟩,⟨⟨Z487,(R (R Z5253 u36 36) u100 100),Z487,Z487⟩,⟨(R u65 Z1704 65),Z6928,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2665 u119 119),(R (R Z4253 u26 26) u27 27)⟩,⟨⟨(R u71 Z733 71),(R Z5421 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,Z3018,(R (R Z4733 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4910 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5679 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2269,Z7728,Z2269,Z2269⟩,Z3505⟩,⟨⟨(R u71 Z329 71),(R (R Z5099 u20 20) u27 27),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1470 u30 30),Z5838,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2501 u110 110) u128 128),Z3830⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R (R Z5328 u26 26) u36 36) u100 100),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R Z1761 u100 100),Z7031,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2741 u54 54),(R Z4340 u27 27)⟩,⟨⟨(R Z808 u96 96),(R Z5473 u27 27),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2046,Z7375,Z2046,Z2046⟩,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R Z4764 u12 12) u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4956 u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5698 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,Z7849,Z2334,Z2334⟩,Z3613⟩,⟨⟨(R u71 Z362 71),(R Z5138 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,Z6639,Z1553,Z1553⟩,(R u121 Z2550 121),Z3876⟩,⟨⟨Z644,(R (R (R Z5360 u26 26) u36 36) u100 100),Z644,Z644⟩,⟨Z1879,Z7168,Z1879,Z1879⟩,Z2839,(R (R Z4484 u36 36) u100 100)⟩,⟨⟨Z917,Z5539,Z917,Z917⟩,⟨(R u57 Z2095 57),Z7470,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3263 u119 119) u125 125),(R (R Z4795 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5025,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1227,Z5769,Z1227,Z1227⟩,Z2428,Z3737⟩,⟨⟨(R u65 Z430 65),(R Z5172 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6852,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2623,Z4088⟩,⟨⟨Z680,(R Z5387 u26 26),Z680,Z680⟩,⟨Z1925,(R Z7261 u75 75),Z1925,Z1925⟩,(R u57 Z2938 57),Z4564⟩,⟨⟨Z1006,Z5569,Z1006,Z1006⟩,⟨(R (R Z2162 u46 46) u58 58),Z7572,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378,(R (R (R Z4841 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4875 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1062,(R (R Z5665 u36 36) u100 100),Z1062,Z1062⟩,⟨Z2232,Z7674,Z2232,Z2232⟩,Z3456⟩,⟨⟨(R u7 Z315 7),(R (R Z5080 u20 20) u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1385,Z5806,Z1385,Z1385⟩,Z2453,Z3789⟩,⟨⟨Z492,Z5284,Z492,Z492⟩,⟨Z1729,(R Z6955 u82 82),Z1729,Z1729⟩,(R u60 Z2671 60),(R (R (R Z4266 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5426 u27 27),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),(R Z7316 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57),(R Z4741 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4915 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5683 u36 36) u100 100),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7783,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3521⟩,⟨⟨(R u71 Z333 71),(R Z5108 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1476 94),Z6015,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2506 u110 110) u128 128),Z3854⟩,⟨⟨Z609,(R Z5335 u26 26),Z609,Z609⟩,⟨Z1782,(R Z7049 u75 75),Z1782,Z1782⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),Z4392⟩,⟨⟨(R u1 Z814 1),(R Z5502 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2070,(R Z7387 u119 119),Z2070,Z2070⟩,(R u62 (R u57 Z3131 57) 62),(R Z4774 u12 12)⟩⟩,⟨⟨⟨Z181,(R (R Z4991 u36 36) u100 100),Z181,Z181⟩,⟨(R u71 Z1169 71),(R (R Z5704 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2345 u110 110) u125 125),Z3645⟩,⟨⟨(R u71 Z366 71),(R Z5149 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1590,(R Z6699 u119 119),Z1590,Z1590⟩,Z2576,Z3880⟩,⟨⟨Z650,(R Z5372 u26 26),Z650,Z650⟩,⟨Z1900,(R Z7184 u75 75),Z1900,Z1900⟩,Z2878,(R (R Z4500 u36 36) u100 100)⟩,⟨⟨Z945,Z5544,Z945,Z945⟩,⟨(R u121 Z2117 121),Z7486,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322,(R (R Z4806 u12 12) u27 27)⟩⟩,⟨⟨⟨Z268,Z5055,Z268,Z268⟩,⟨(R Z1233 u96 96),Z5776,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2433,Z3752⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5196 u26 26) u36 36) u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6869,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2637,(R Z4124 u20 20)⟩,⟨⟨(R u94 Z692 94),(R Z5392 u26 26),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7267 u75 75),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2942 57),Z4596⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z5577,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2177,Z7606,Z2177,Z2177⟩,Z3386,(R (R (R Z4845 u12 12) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4862 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z5585,Z1032,Z1032⟩,⟨(R (R Z2188 u110 110) u122 122),Z7620,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3418⟩,⟨⟨Z292,(R Z5065 u20 20),Z292,Z292⟩,⟨(R u121 Z1265 121),Z5783,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2439,Z3759⟩,⟨⟨Z476,Z5225,Z476,Z476⟩,⟨(R u65 Z1692 65),(R Z6909 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2655,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5400 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,(R Z7280 u75 75),Z1957,Z1957⟩,(R u121 Z2955 121),Z4652⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4886 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,(R (R Z5671 u36 36) u100 100),Z1073,Z1073⟩,⟨(R Z2240 u75 75),(R Z7684 u119 119),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3489⟩,⟨⟨(R u71 Z321 71),(R (R Z5088 u20 20) u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5818,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3821⟩,⟨⟨Z583,(R (R Z5317 u26 26) u27 27),Z583,Z583⟩,⟨Z1746,Z6973,Z1746,Z1746⟩,Z2705,(R Z4288 u26 26)⟩,⟨⟨Z788,(R (R (R Z5446 u27 27) u36 36) u100 100),Z788,Z788⟩,⟨(R u71 Z2010 71),Z7349,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3058 121),(R (R Z4757 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4941 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5689 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z7801,Z2295,Z2295⟩,Z3534⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5129 u20 20) u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6279,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2535 121),Z3862⟩,⟨⟨Z625,(R (R (R Z5353 u26 26) u36 36) u100 100),Z625,Z625⟩,⟨(R Z1813 u100 100),Z7101,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2827,Z4420⟩,⟨⟨(R u65 Z853 65),(R (R Z5525 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u100 100),(R Z7394 u119 119),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3233 u64 64),(R (R (R (R Z4787 u12 12) u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4996 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),Z5753,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2404,Z3708⟩,⟨⟨Z386,(R Z5157 u20 20),Z386,Z386⟩,⟨Z1597,(R Z6760 u75 75),Z1597,Z1597⟩,(R (R Z2607 u118 118) u122 122),(R (R (R Z4004 u12 12) u36 36) u100 100)⟩,⟨⟨Z657,(R Z5377 u26 26),Z657,Z657⟩,⟨Z1914,(R (R Z7211 u75 75) u82 82),Z1914,Z1914⟩,(R (R Z2904 u54 54) u64 64),Z4524⟩,⟨⟨Z958,Z5550,Z958,Z958⟩,⟨(R u121 Z2126 121),(R Z7518 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337,(R Z4818 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4867 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5656 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2210,Z7627,Z2210,Z2210⟩,Z3427⟩,⟨⟨Z297,(R Z5070 u20 20),Z297,Z297⟩,⟨(R u121 Z1276 121),Z5795,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2444,Z3775⟩,⟨⟨Z482,(R (R Z5249 u36 36) u100 100),Z482,Z482⟩,⟨(R u65 Z1700 65),Z6917,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2662 u119 119),Z4236⟩,⟨⟨(R u7 Z722 7),(R Z5411 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7287 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2962 121),Z4696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4897 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5675 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u60 Z2245 60),Z7703,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3500⟩,⟨⟨(R u71 Z326 71),(R (R Z5095 u20 20) u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z5832,Z1461,Z1461⟩,Z2485,Z3827⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5322 u26 26) u27 27),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1758,Z6988,Z1758,Z1758⟩,(R (R Z2718 u100 100) u124 124),(R (R (R Z4324 u27 27) u36 36) u100 100)⟩,⟨⟨Z802,(R (R (R Z5450 u27 27) u36 36) u100 100),Z802,Z802⟩,⟨(R u71 Z2021 71),Z7366,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u60 Z3079 60),(R (R Z4761 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4948 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5694 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2319 u46 46),Z7837,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3595⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5134 u20 20) u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6519,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2544 121),Z3873⟩,⟨⟨Z637,(R (R (R Z5357 u26 26) u36 36) u100 100),Z637,Z637⟩,⟨Z1817,Z7143,Z1817,Z1817⟩,Z2831,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5529 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2083,Z7440,Z2083,Z2083⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z4792 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5016,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1220,Z5760,Z1220,Z1220⟩,Z2413,Z3719⟩,⟨⟨(R u65 Z418 65),(R Z5161 u20 20),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1602 u96 96),(R Z6800 u82 82),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2613,Z4068⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5383 u26 26),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1922,(R Z7242 u75 75),Z1922,Z1922⟩,(R (R Z2927 u118 118) u119 119),Z4552⟩,⟨⟨Z969,Z5562,Z969,Z969⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7561 u82 82),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3357,(R Z4825 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4871 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5660 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2221,Z7641,Z2221,Z2221⟩,Z3443⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z5076 u20 20) u26 26) u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1282,Z5801,Z1282,Z1282⟩,Z2450,Z3782⟩,⟨⟨Z488,(R (R Z5255 u36 36) u100 100),Z488,Z488⟩,⟨Z1712,Z6930,Z1712,Z1712⟩,Z2666,(R (R Z4254 u26 26) u27 27)⟩,⟨⟨(R u71 Z739 71),(R Z5423 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1986 7),Z7303,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u60 (R u57 Z3019 57) 60),(R (R Z4735 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4911 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5680 u36 36) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2272,Z7730,Z2272,Z2272⟩,Z3506⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5103 u20 20) u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1471 u30 30),Z5846,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2503 u110 110) u128 128),Z3831⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5330 u26 26),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R Z1762 u100 100),Z7032,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2744 u54 54),(R Z4356 u27 27)⟩,⟨⟨(R Z809 u96 96),(R Z5476 u27 27),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2058,Z7384,Z2058,Z2058⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4767 u12 12) u20 20)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4967 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5699 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z7850 u119 119),Z2336,Z2336⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R Z5139 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1557 32),Z6675,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2551 121),Z3877⟩,⟨⟨Z646,(R (R (R Z5362 u26 26) u36 36) u100 100),Z646,Z646⟩,⟨Z1885,(R Z7169 u119 119),Z1885,Z1885⟩,Z2849,(R (R Z4488 u36 36) u100 100)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5541,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u57 Z2099 57),Z7475,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317,(R (R Z4798 u12 12) u26 26)⟩⟩,⟨⟨⟨Z247,Z5042,Z247,Z247⟩,⟨(R Z1229 u96 96),Z5771,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2429,Z3738⟩,⟨⟨(R u65 Z431 65),(R Z5174 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6854,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2632,Z4092⟩,⟨⟨(R u94 Z684 94),(R Z5389 u26 26),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1928,(R Z7262 u75 75),Z1928,Z1928⟩,(R u57 Z2939 57),Z4572⟩,⟨⟨Z1015,Z5572,Z1015,Z1015⟩,⟨Z2164,Z7582,Z2164,Z2164⟩,Z3382,(R (R (R Z4842 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4876 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R (R Z5666 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2236,(R Z7677 u119 119),Z2236,Z2236⟩,Z3458⟩,⟨⟨(R u7 Z317 7),(R (R Z5081 u20 20) u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5808,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2454,Z3801⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5303,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1731,(R Z6957 u82 82),Z1731,Z1731⟩,(R u60 Z2677 60),(R (R (R Z4267 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5428 u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1993 7),Z7326,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57),(R Z4744 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4921 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5684 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2291 u124 124),Z7791,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3522⟩,⟨⟨Z334,(R Z5112 u20 20),Z334,Z334⟩,⟨(R u94 Z1481 94),Z6043,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2507,Z3858⟩,⟨⟨Z615,(R Z5336 u26 26),Z615,Z615⟩,⟨(R Z1787 u36 36),Z7062,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),Z4396⟩,⟨⟨(R u1 Z817 1),(R (R Z5521 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2071,Z7388,Z2071,Z2071⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z4775 u12 12)⟩⟩,⟨⟨⟨Z184,(R (R Z4992 u36 36) u100 100),Z184,Z184⟩,⟨(R u71 Z1172 71),(R (R Z5706 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2346 u110 110) u125 125),Z3647⟩,⟨⟨(R u71 Z367 71),(R Z5150 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1591,Z6725,Z1591,Z1591⟩,(R (R Z2581 u54 54) u58 58),Z3881⟩,⟨⟨Z651,(R Z5373 u26 26),Z651,Z651⟩,⟨Z1902,(R Z7185 u75 75),Z1902,Z1902⟩,Z2884,(R (R Z4504 u36 36) u100 100)⟩,⟨⟨Z947,Z5545,Z947,Z947⟩,⟨(R u121 Z2119 121),(R Z7495 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323,(R (R Z4810 u12 12) u27 27)⟩⟩,⟨⟨⟨Z270,(R Z5059 u20 20),Z270,Z270⟩,⟨(R Z1234 u96 96),Z5778,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2434,Z3754⟩,⟨⟨Z467,(R Z5201 u26 26),Z467,Z467⟩,⟨Z1659,(R Z6873 u119 119),Z1659,Z1659⟩,Z2642,(R (R Z4128 u20 20) u26 26)⟩,⟨⟨(R u94 Z695 94),(R Z5393 u26 26),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7270 u75 75),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2943 57),Z4604⟩,⟨⟨(R Z1021 u92 92),Z5578,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7610,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3388,(R (R (R Z4846 u12 12) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4863 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z5653 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2189,Z7621,Z2189,Z2189⟩,Z3422⟩,⟨⟨Z294,(R Z5066 u20 20),Z294,Z294⟩,⟨(R u121 Z1270 121),Z5785,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2440,Z3760⟩,⟨⟨Z479,Z5229,Z479,Z479⟩,⟨(R u65 Z1694 65),(R Z6911 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,Z4216⟩,⟨⟨(R u7 Z716 7),(R Z5402 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1963,(R Z7281 u75 75),Z1963,Z1963⟩,(R u121 Z2956 121),Z4656⟩⟩,⟨⟨⟨Z35,(R Z4888 u12 12),Z35,Z35⟩,⟨Z1074,(R (R Z5672 u36 36) u100 100),Z1074,Z1074⟩,⟨(R Z2241 u75 75),(R Z7687 u119 119),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3491⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5090 u20 20) u27 27) u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1393 u75 75),Z5822,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R (R Z2477 u46 46) u64 64),Z3823⟩,⟨⟨Z585,(R (R Z5319 u26 26) u27 27),Z585,Z585⟩,⟨Z1755,Z6976,Z1755,Z1755⟩,(R (R Z2713 u100 100) u124 124),(R Z4312 u26 26)⟩,⟨⟨Z791,(R (R (R Z5447 u27 27) u36 36) u100 100),Z791,Z791⟩,⟨(R u71 Z2012 71),Z7351,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121),(R (R Z4758 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4945 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,Z7810,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5131 u20 20) u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6335,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2538 121),Z3863⟩,⟨⟨Z626,(R (R (R Z5354 u26 26) u36 36) u100 100),Z626,Z626⟩,⟨(R Z1814 u100 100),Z7112,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2828,(R (R Z4469 u36 36) u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5526 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2079 u100 100),Z7417,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3234 u64 64),(R (R Z4788 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4997 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1209,Z5755,Z1209,Z1209⟩,Z2406,Z3710⟩,⟨⟨(R u1 Z389 1),(R Z5158 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1598,Z6773,Z1598,Z1598⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4056⟩,⟨⟨Z663,(R Z5378 u26 26),Z663,Z663⟩,⟨Z1919,(R Z7221 u75 75),Z1919,Z1919⟩,Z2923,Z4528⟩,⟨⟨Z961,Z5552,Z961,Z961⟩,⟨(R u121 Z2128 121),(R Z7520 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351,(R Z4819 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4868 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,(R (R Z5657 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2212,(R Z7629 u119 119),Z2212,Z2212⟩,Z3428⟩,⟨⟨Z298,(R Z5072 u20 20),Z298,Z298⟩,⟨(R u121 Z1277 121),Z5796,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2446,Z3776⟩,⟨⟨Z484,(R (R Z5250 u36 36) u100 100),Z484,Z484⟩,⟨(R u65 Z1701 65),Z6920,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2663,Z4244⟩,⟨⟨(R u7 Z723 7),(R Z5414 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7288 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2963 121),Z4712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4904 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5676 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u60 Z2248 60),Z7719,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3501⟩,⟨⟨(R u71 Z327 71),(R (R Z5096 u20 20) u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,Z5834,Z1464,Z1464⟩,Z2487,Z3828⟩,⟨⟨(R Z594 u75 75),(R (R Z5323 u26 26) u27 27),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1759 u100 100),Z6990,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2735,(R Z4328 u27 27)⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5451 u27 27) u36 36) u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z2030,Z7367,Z2030,Z2030⟩,(R u60 (R u28 Z3081 28) 60),(R (R Z4762 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4951 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5695 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2320 u46 46),Z7838,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3596⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6587,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2547 121),Z3874⟩,⟨⟨Z638,(R (R (R Z5358 u26 26) u36 36) u100 100),Z638,Z638⟩,⟨Z1871,Z7163,Z1871,Z1871⟩,Z2832,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R Z5531 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2086 57),Z7453,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4793 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5017,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1221,Z5763,Z1221,Z1221⟩,Z2423,Z3733⟩,⟨⟨(R u65 Z421 65),(R Z5164 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u96 96),Z6812,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2619,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5384 u26 26),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1923,(R Z7244 u75 75),Z1923,Z1923⟩,(R (R (R Z2928 u118 118) u119 119) u128 128),Z4556⟩,⟨⟨Z1002,Z5565,Z1002,Z1002⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7562 u82 82),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373,(R (R (R Z4839 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4872 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5663 u36 36) u100 100),Z1054,Z1054⟩,⟨Z2223,Z7654,Z2223,Z2223⟩,Z3445⟩,⟨⟨(R u7 Z306 7),(R (R Z5078 u20 20) u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5802,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,Z2451,Z3784⟩,⟨⟨Z489,Z5272,Z489,Z489⟩,⟨Z1718,Z6934,Z1718,Z1718⟩,Z2667,(R Z4260 u26 26)⟩,⟨⟨(R u71 Z740 71),(R Z5424 u27 27),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1987 7),Z7305,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u60 (R u57 Z3020 57) 60),(R (R Z4736 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4912 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1104 94),(R (R Z5681 u36 36) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2275,Z7772,Z2275,Z2275⟩,Z3517⟩,⟨⟨(R u71 Z331 71),(R Z5105 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1472 u30 30),Z5856,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2504 u110 110) u128 128),Z3833⟩,⟨⟨(R Z598 u92 92),(R Z5332 u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1764 u100 100),(R Z7036 u119 119),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2764,(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R Z810 u96 96),(R Z5487 u27 27),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2059,Z7385,Z2059,Z2059⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4769 u12 12) u27 27)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4969,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1163 71),(R (R Z5701 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2342 u110 110) u125 125),Z3619⟩,⟨⟨(R u71 Z364 71),(R Z5141 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1563 32),Z6691,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2556,Z3878⟩,⟨⟨Z647,(R Z5366 u26 26),Z647,Z647⟩,⟨Z1898,(R Z7179 u75 75),Z1898,Z1898⟩,Z2850,(R (R Z4492 u36 36) u100 100)⟩,⟨⟨(R Z940 u20 20),Z5542,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2112 121),Z7483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3318,(R (R (R (R Z4801 u12 12) u27 27) u36 36) u100 100)⟩⟩,⟨⟨⟨Z265,Z5044,Z265,Z265⟩,⟨(R Z1230 u96 96),Z5773,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2430,Z3739⟩,⟨⟨(R Z436 u75 75),(R Z5182 u20 20),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u32 Z1614 32),Z6857,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2634,Z4112⟩,⟨⟨Z689,(R Z5390 u26 26),Z689,Z689⟩,⟨Z1931,(R Z7263 u75 75),Z1931,Z1931⟩,(R u57 Z2940 57),Z4590⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z5574,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2166,Z7584,Z2166,Z2166⟩,Z3384,(R (R (R Z4843 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4882 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R (R Z5667 u36 36) u100 100),Z1067,Z1067⟩,⟨(R Z2237 u75 75),Z7678,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3470⟩,⟨⟨(R u71 Z318 71),(R (R Z5082 u20 20) u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1389 u92 92),Z5810,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2459,Z3803⟩,⟨⟨(R Z515 u12 12),(R (R Z5313 u26 26) u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1732,Z6965,Z1732,Z1732⟩,Z2693,(R (R (R Z4268 u26 26) u36 36) u100 100)⟩,⟨⟨Z758,(R (R (R Z5443 u27 27) u36 36) u100 100),Z758,Z758⟩,⟨(R u7 Z1996 7),Z7328,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121),(R (R Z4751 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4937 u26 26) u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5686 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7792,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3524⟩,⟨⟨(R u7 Z335 7),(R Z5114 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1485,Z6087,Z1485,Z1485⟩,(R u57 Z2509 57),Z3859⟩,⟨⟨Z618,(R Z5337 u26 26),Z618,Z618⟩,⟨(R Z1788 u36 36),Z7064,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2770 u118 118) u125 125),Z4404⟩,⟨⟨(R u1 Z823 1),(R (R Z5522 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2072,Z7390,Z2072,Z2072⟩,Z3211,(R Z4777 u12 12)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4993 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1182,Z5743,Z1182,Z1182⟩,(R Z2347 u125 125),Z3651⟩,⟨⟨(R u71 Z368 71),(R Z5151 u20 20),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1592,Z6742,Z1592,Z1592⟩,(R (R Z2582 u54 54) u58 58),Z3882⟩,⟨⟨Z652,(R Z5374 u26 26),Z652,Z652⟩,⟨Z1903,(R Z7196 u75 75),Z1903,Z1903⟩,Z2888,(R (R Z4512 u36 36) u100 100)⟩,⟨⟨Z948,Z5546,Z948,Z948⟩,⟨(R u121 Z2121 121),(R Z7506 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325,(R (R (R Z4814 u12 12) u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5061 u20 20) u36 36) u100 100),Z288,Z288⟩,⟨Z1235,Z5779,Z1235,Z1235⟩,Z2435,Z3756⟩,⟨⟨Z469,(R Z5202 u26 26),Z469,Z469⟩,⟨(R u1 Z1663 1),Z6878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2643,(R (R (R Z4144 u20 20) u36 36) u100 100)⟩,⟨⟨(R Z700 u110 110),(R Z5396 u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7272 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4624⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z5580,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7612,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3412,(R (R (R Z4848 u12 12) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4864 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,(R (R Z5654 u36 36) u100 100),Z1041,Z1041⟩,⟨Z2194,(R Z7622 u119 119),Z2194,Z2194⟩,Z3424⟩,⟨⟨Z295,(R Z5067 u20 20),Z295,Z295⟩,⟨(R u121 Z1271 121),Z5787,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2441,Z3762⟩,⟨⟨Z480,(R (R Z5247 u36 36) u100 100),Z480,Z480⟩,⟨(R u65 Z1695 65),(R Z6912 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2660 u119 119),Z4224⟩,⟨⟨(R u7 Z719 7),(R Z5403 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7282 u75 75) u119 119),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2957 121),Z4660⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4889 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R (R Z5673 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2242,Z7699,Z2242,Z2242⟩,Z3495⟩,⟨⟨(R u71 Z324 71),(R (R Z5092 u20 20) u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,(R (R Z2478 u46 46) u64 64),Z3825⟩,⟨⟨Z587,(R (R Z5320 u26 26) u27 27),Z587,Z587⟩,⟨Z1756,Z6978,Z1756,Z1756⟩,(R (R Z2716 u100 100) u124 124),(R Z4316 u27 27)⟩,⟨⟨Z797,(R (R (R Z5448 u27 27) u36 36) u100 100),Z797,Z797⟩,⟨(R u71 Z2016 71),Z7362,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121),(R (R Z4759 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4946 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5692 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2316 u46 46),(R Z7817 u119 119),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3589⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5132 u20 20) u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6427,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2541 121),Z3866⟩,⟨⟨Z632,(R (R (R Z5355 u26 26) u36 36) u100 100),Z632,Z632⟩,⟨(R Z1815 u100 100),Z7124,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2829,(R (R Z4471 u36 36) u100 100)⟩,⟨⟨(R u65 Z856 65),(R (R Z5527 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2081 u100 100),Z7419,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3235 u64 64),(R (R Z4789 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4999 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,Z5756,Z1212,Z1212⟩,Z2407,Z3713⟩,⟨⟨(R u1 Z392 1),(R Z5159 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1600 u96 96),Z6775,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z4060 u26 26)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5381 u26 26),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1920,(R Z7232 u75 75),Z1920,Z1920⟩,(R (R (R Z2925 u118 118) u119 119) u128 128),Z4536⟩,⟨⟨Z964,Z5556,Z964,Z964⟩,⟨Z2131,(R Z7535 u82 82),Z2131,Z2131⟩,Z3352,(R Z4821 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4869 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5658 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2216,Z7637,Z2216,Z2216⟩,Z3430⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),Z5797,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2448,Z3778⟩,⟨⟨Z486,(R (R Z5252 u36 36) u100 100),Z486,Z486⟩,⟨(R u65 Z1703 65),Z6926,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u119 119),Z4252⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5419 u27 27) u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7289 u75 75) u119 119),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4720⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4909 u20 20) u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5677 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u60 Z2254 60),Z7727,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3503⟩,⟨⟨(R u71 Z328 71),(R (R Z5097 u20 20) u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1469 u30 30),Z5836,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2489,Z3829⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5326 u26 26) u27 27),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R Z1760 u100 100),Z7005,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2740 u54 54),(R Z4336 u27 27)⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5453 u27 27) u36 36) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z2044,Z7368,Z2044,Z2044⟩,(R u60 (R u28 Z3091 28) 60),(R (R Z4763 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4954 u27 27) u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5697 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,(R Z7839 u119 119),Z2332,Z2332⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5137 u20 20) u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6611,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u121 Z2548 121),Z3875⟩,⟨⟨Z641,(R (R (R Z5359 u26 26) u36 36) u100 100),Z641,Z641⟩,⟨Z1873,Z7167,Z1873,Z1873⟩,Z2836,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5532,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u57 Z2089 57),Z7457,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z4794 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5021,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1224,Z5767,Z1224,Z1224⟩,Z2426,Z3735⟩,⟨⟨(R u65 Z422 65),(R Z5165 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1605,Z6823,Z1605,Z1605⟩,Z2620,Z4084⟩,⟨⟨Z679,(R Z5385 u26 26),Z679,Z679⟩,⟨Z1924,(R Z7259 u75 75),Z1924,Z1924⟩,(R (R Z2930 u118 118) u128 128),Z4560⟩,⟨⟨Z1003,Z5566,Z1003,Z1003⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7566 u82 82) u119 119),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375,(R (R (R Z4840 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4873 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1056,(R (R Z5664 u36 36) u100 100),Z1056,Z1056⟩,⟨Z2226,Z7665,Z2226,Z2226⟩,Z3446⟩,⟨⟨(R u7 Z314 7),(R (R Z5079 u20 20) u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z5804,Z1378,Z1378⟩,Z2452,Z3786⟩,⟨⟨Z491,Z5276,Z491,Z491⟩,⟨Z1720,Z6942,Z1720,Z1720⟩,(R u60 Z2668 60),(R (R (R Z4265 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5425 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),(R Z7314 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u60 (R u57 Z3021 57) 60),(R (R (R Z4739 u12 12) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4914 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1116 94),(R (R Z5682 u36 36) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2281,Z7774,Z2281,Z2281⟩,Z3519⟩,⟨⟨(R u71 Z332 71),(R Z5106 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1475 94),Z5870,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R Z2505 u128 128),Z3839⟩,⟨⟨Z599,(R Z5333 u26 26),Z599,Z599⟩,⟨Z1765,(R Z7047 u75 75),Z1765,Z1765⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),Z4380⟩,⟨⟨Z811,(R Z5498 u27 27),Z811,Z811⟩,⟨Z2064,Z7386,Z2064,Z2064⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4772 u12 12) u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4973,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1167 71),(R (R Z5702 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2344 u110 110) u125 125),Z3620⟩,⟨⟨(R u71 Z365 71),(R Z5148 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1579 u27 27),Z6695,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2560,Z3879⟩,⟨⟨Z649,(R Z5367 u26 26),Z649,Z649⟩,⟨Z1899,(R Z7182 u75 75),Z1899,Z1899⟩,Z2851,(R (R Z4496 u36 36) u100 100)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5543,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u121 Z2115 121),Z7484,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319,(R (R Z4802 u12 12) u27 27)⟩⟩,⟨⟨⟨Z267,Z5050,Z267,Z267⟩,⟨(R Z1232 u96 96),Z5774,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2432,Z3741⟩,⟨⟨Z440,(R Z5189 u20 20),Z440,Z440⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6863,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2635,Z4120⟩,⟨⟨(R u94 Z690 94),(R Z5391 u26 26),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1937,(R Z7266 u75 75),Z1937,Z1937⟩,(R u57 Z2941 57),Z4592⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z5576,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z2171,Z7599,Z2171,Z2171⟩,Z3385,(R (R (R Z4844 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4883 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5668 u36 36) u100 100),Z1070,Z1070⟩,⟨(R Z2238 u75 75),Z7682,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3471⟩,⟨⟨(R u71 Z319 71),(R (R Z5084 u20 20) u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5811,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2461,Z3805⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R (R Z5315 u26 26) u27 27) u36 36) u100 100),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1743,Z6967,Z1743,Z1743⟩,Z2696,(R Z4280 u26 26)⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5444 u27 27) u36 36) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u7 Z1997 7),Z7337,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3056 121),(R (R Z4754 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4938 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5687 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7794,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3525⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5127 u20 20) u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1487,Z6155,Z1487,Z1487⟩,(R u57 Z2512 57),Z3860⟩,⟨⟨Z620,(R Z5339 u26 26),Z620,Z620⟩,⟨Z1805,Z7078,Z1805,Z1805⟩,(R (R Z2771 u119 119) u125 125),Z4408⟩,⟨⟨(R u65 Z849 65),(R (R Z5523 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2076,Z7392,Z2076,Z2076⟩,Z3231,(R (R (R Z4784 u12 12) u26 26) u27 27)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4994 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u32 Z1197 32),Z5744,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2401,Z3675⟩,⟨⟨(R u71 Z369 71),(R Z5153 u20 20),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1594,Z6744,Z1594,Z1594⟩,(R (R Z2585 u54 54) u58 58),Z3885⟩,⟨⟨Z653,(R Z5375 u26 26),Z653,Z653⟩,⟨Z1905,(R Z7198 u75 75),Z1905,Z1905⟩,(R (R Z2899 u54 54) u64 64),Z4516⟩,⟨⟨Z952,Z5547,Z952,Z952⟩,⟨(R u121 Z2123 121),(R Z7508 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326,(R Z4816 u12 12)⟩⟩,⟨⟨⟨Z289,(R Z5063 u20 20),Z289,Z289⟩,⟨(R u57 Z1253 57),Z5780,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2437,Z3757⟩,⟨⟨Z470,(R (R (R Z5210 u27 27) u36 36) u100 100),Z470,Z470⟩,⟨(R u1 Z1672 1),Z6879,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,(R Z4180 u20 20)⟩,⟨⟨Z705,(R Z5397 u26 26),Z705,Z705⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7278 u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2947 57),Z4636⟩,⟨⟨Z1023,Z5581,Z1023,Z1023⟩,⟨(R Z2186 u122 122),Z7618,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413,(R Z4858 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24103 ok24103)
