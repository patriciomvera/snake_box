import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22395 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486276978811053899804) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 117661435084876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426865689) (lf 855775193229410342) (lf 66526426865689) (lf 66526426865689)) (lf 3244331)) (node (node (lf 253969) (lf 8855247895680004816936) (lf 253969) (lf 253969)) (node (lf 97318390276241) (lf 15704342618) (lf 97318390276241) (lf 97318390276241)) (lf 15772442787) (lf 3359091)) (node (node (lf 18143619768329) (lf 954857685043019820) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078634) (lf 1130500273559961622) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 13503521126143398363182) (lf 12483387450)) (node (node (lf 15235063971) (lf 9150620987438333214772) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 138003608223812) (lf 13758980237) (lf 13758980237)) (lf 16577781975) (lf 8855247886883911794712))) (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 8265105231896812109908) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869853) (lf 8781560010671462629438) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 2214731789) (lf 954855486019764264) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9150666049822886068324) (lf 12148170899) (lf 12148170899)) (lf 15504007335) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 9150593961442522431532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 1130534358689366042) (lf 105015911309487) (lf 105015911309487)) (lf 16175194289) (lf 136348770959450)) (node (node (lf 99517413499043) (lf 8412670160794827784246) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695949) (lf 855771894291628040) (lf 1695949) (lf 1695949)) (lf 2056429) (lf 8412670144302153367576))) (node (node (node (lf 188423) (lf 8412670146501176623132) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 125358553464916) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 105784551419033653416149022) (lf 3424599)) (node (node (lf 1728659) (lf 9150611973642008690728) (lf 1728659) (lf 1728659)) (node (lf 34638307581975) (lf 138003608412254) (lf 34638307581975) (lf 34638307581975)) (lf 1974441) (lf 1008898684836642856)) (node (node (lf 14832345229) (lf 100067638165556) (lf 14832345229) (lf 14832345229)) (node (lf 5570617411) (lf 1130525563267301412) (lf 5570617411) (lf 5570617411)) (lf 2023669) (lf 6641530511643681980440)) (node (node (lf 88859811120685952419553286) (lf 125356540198966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 8191210129628363997196) (lf 14430150867) (lf 14430150867)) (lf 3449251) (lf 8486511163792654336024))) (node (node (node (lf 1400971) (lf 131951865233436) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 17248821471) (lf 3375461)) (node (node (lf 14295670941) (lf 98967589650476) (lf 14295670941) (lf 14295670941)) (node (lf 991285) (lf 720652914447876108) (lf 991285) (lf 991285)) (lf 9224435015574619766954) (lf 1008905281906409524)) (node (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979623499) (lf 138000118513706) (lf 58829979623499) (lf 58829979623499)) (lf 958549) (lf 8855193843688383250456)) (node (node (lf 3288670247) (lf 123157785346106) (lf 3288670247) (lf 3288670247)) (node (lf 65427317907527) (lf 8781650062872800903194) (lf 65427317907527) (lf 65427317907527)) (lf 3162391) (lf 6715371533333206204444)))) (node (node (node (node (lf 286739) (lf 7527082315773431414812) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 1080976068271882316) (lf 129204227498147) (lf 129204227498147)) (node (lf 52233044189211) (lf 792726998811541546) (lf 52233044189211) (lf 52233044189211)) (lf 3522861)) (node (node (lf 81605370723245044590002182) (lf 8264961092519480180776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328744) (lf 125359358771296) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1603345245797105732) (lf 3449251)) (node (node (lf 2214797321) (lf 9150539918246993887276) (lf 2214797321) (lf 2214797321)) (node (lf 4094124085) (lf 1130534358420930582) (lf 4094124085) (lf 4094124085)) (lf 1080995317913796782) (lf 1117004867103031372)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 16845045830) (lf 1695823) (lf 1695823)) (lf 1693419988264583256) (lf 7896026202248525037592))) (node (node (node (lf 1597587) (lf 837755298638151708) (lf 1597587) (lf 1597587)) (node (lf 11068316686594672508940) (lf 1008922871206723668) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6241820749) (lf 8781650089261079969866) (lf 6241820749) (lf 6241820749)) (lf 3227975)) (node (node (lf 3288604689) (lf 116559507521576) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (lf 1892581) (lf 1116976279800709144)) (node (node (lf 837755303000948874) (lf 9150620983040286703660) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819284142) (lf 855771898385514528) (lf 12819284142) (lf 12819284142)) (lf 1974449) (lf 1117015862219309152)) (node (node (lf 99517145063557) (lf 8265105215404137693238) (lf 99517145063557) (lf 99517145063557)) (node (lf 1974477) (lf 96762929217544) (lf 1974477) (lf 1974477)) (lf 1941725) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 123160269340878) (lf 3391835)) (node (node (lf 12147957907) (lf 126455112319016) (lf 12147957907) (lf 12147957907)) (node (lf 855784546461073558) (lf 137999849668616) (lf 855784546461073558) (lf 855784546461073558)) (lf 61030076801067) (lf 810742500255236140)) (node (node (lf 4228128799) (lf 7822338320538517733428) (lf 4228128799) (lf 4228128799)) (node (lf 124258908455107) (lf 1130507971215212582) (lf 124258908455107) (lf 124258908455107)) (lf 2023651) (lf 702645110793535512)) (node (node (lf 127005875314855) (lf 131953610063926) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134419) (lf 747680007421476886) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 123155503644696))) (node (node (node (lf 80999653353768227677749252) (lf 774711500924616744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 9150666042126304673878) (lf 12819226791) (lf 12819226791)) (lf 1153045214564941984) (lf 3506533)) (node (node (lf 954862087519223940) (lf 7822257251347178405932) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 991273) (lf 1130494775330652172) (lf 991273) (lf 991273)) (lf 15906726093) (lf 1116991671687872523)) (node (node (lf 123156108116120) (lf 9150548929844295155764) (lf 123156108116120) (lf 123156108116120)) (node (lf 99740291233317385855918090) (lf 1130507971886301232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007253) (lf 6862963498122637312024)) (node (node (lf 26940786647049) (lf 126456320278586) (lf 26940786647049) (lf 26940786647049)) (node (lf 122060220809366) (lf 8191210140623480274976) (lf 122060220809366) (lf 122060220809366)) (lf 3391773) (lf 756690505345335324)))) (node (node (node (node (lf 1138821) (lf 8486313007608072929308) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 123158993305676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033349713947) (lf 8781505959779352690736) (lf 50033349713947) (lf 50033349713947)) (lf 3522869)) (node (node (lf 1433739) (lf 100066832859176) (lf 1433739) (lf 1433739)) (node (lf 1080961228892078224) (lf 128657893703776) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1099008066820260004) (lf 3219847)) (node (node (lf 10805780631) (lf 9150548925446248644652) (lf 10805780631) (lf 10805780631)) (node (lf 499757) (lf 1130496975293464602) (lf 499757) (lf 499757)) (lf 1974385) (lf 1026937272601968724)) (node (node (lf 55528357404707) (lf 7822338321638029361206) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731143) (lf 1130525565817438282) (lf 7449731143) (lf 7449731143)) (lf 1007723) (lf 100065759117336))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1117009263874228308) (lf 97318390292621) (lf 97318390292621)) (lf 15101305037) (lf 3244363)) (node (node (lf 11879587985) (lf 1008898681950912552) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950764785700) (lf 136355548954736) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 2040039) (lf 1035913685531148316)) (node (node (lf 10478164998020239958042) (lf 9150666019036560490540) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228259873) (lf 1130534359092019232) (lf 4228259873) (lf 4228259873)) (lf 974931) (lf 15436144742)) (node (node (lf 125906229436549) (lf 1008906378532306998) (lf 125906229436549) (lf 125906229436549)) (node (lf 1974497) (lf 6051225687487578062860) (lf 1974497) (lf 1974497)) (lf 17248952545) (lf 9150548914451132366872))) (node (node (node (lf 9740061028098481635332) (lf 8412724189696705167388) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 1843297) (lf 3539291)) (node (node (lf 10537345157) (lf 131952670539816) (lf 10537345157) (lf 10537345157)) (node (lf 1107989974220062870) (lf 16844898312) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13355992207350703931434) (lf 11543830572)) (node (node (lf 4228112407) (lf 9150503893848021368884) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918561476612) (lf 137999850078246) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2056403) (lf 85772107743256)) (node (node (lf 6715398561535624495238) (lf 8486457139288823463994) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262711230546) (lf 6272631660065350516762) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3195149) (lf 8634112137980363456536))) (node (node (node (lf 112711552868493) (lf 6715425583125804515368) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1117015860944044122) (lf 1450033) (lf 1450033)) (lf 7181492323) (lf 3441003)) (node (node (lf 118209782161559) (lf 8633913990591875072044) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638710399003) (lf 1130507969470382092) (lf 34638710399003) (lf 34638710399003)) (lf 16175177901) (lf 12214919222)) (node (node (lf 2617548835) (lf 12080332852) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 1130525564072607792) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147479) (lf 8412490000317058220056)) (node (node (lf 11342766245) (lf 136351925076026) (lf 11342766245) (lf 11342766245)) (node (lf 53332287348821) (lf 765702102512386084) (lf 53332287348821) (lf 53332287348821)) (lf 3178785) (lf 6641602571436743295004)))) (node (node (node (node (lf 1138823) (lf 7527091322972686172188) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 126457528238156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 1071961172301348926) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 1695919) (lf 7822338313941447966760) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 9150621013826612281444) (lf 3959873587) (lf 3959873587)) (lf 65428391780423) (lf 3441021)) (node (node (lf 50031738724379) (lf 1035922479141044268) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 137999044624410) (lf 4094009373) (lf 4094009373)) (lf 24696987696) (lf 1117010364661170262)) (node (node (lf 55528894341157) (lf 112162400469046) (lf 55528894341157) (lf 55528894341157)) (node (lf 1958095) (lf 720658405899026440) (lf 1958095) (lf 1958095)) (lf 2056379) (lf 112160387203096))) (node (node (node (lf 1155205) (lf 9150503880653881835548) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 9150593983432754987092) (lf 130304007577765) (lf 130304007577765)) (lf 14832738461) (lf 3391829)) (node (node (lf 1812127763) (lf 8412724196293774934056) (lf 1812127763) (lf 1812127763)) (node (lf 4228309031) (lf 138000118751274) (lf 4228309031) (lf 4228309031)) (lf 2040037) (lf 774711504212951080)) (node (node (lf 10537361549) (lf 819754094268170292) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1130500274499485732) (lf 1597507) (lf 1597507)) (lf 1007667) (lf 16644104312)) (node (node (lf 8412526040113556504708) (lf 8855446061760190873654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 3219847) (lf 1080947480969560088))) (node (node (node (lf 352267) (lf 125354795368476) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8412724221582542372950) (lf 7449600047) (lf 7449600047)) (lf 12986944728738600517664) (lf 3408225)) (node (node (lf 14295441541) (lf 8264952087519248678956) (lf 14295441541) (lf 14295441541)) (node (lf 991287) (lf 138003608223752) (lf 991287) (lf 991287)) (lf 131407411765419) (lf 918833289358835764)) (node (node (lf 53328528777241) (lf 8265096207105371308084) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 1130507971483648042) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1728691) (lf 7895963151853741735960)) (node (node (lf 8486322024707295297670) (lf 1008908577555562554) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 855768597501820954) (lf 1761367) (lf 1761367)) (lf 3244303) (lf 9150666008041444212760))) (node (node (node (lf 7526974222789667537028) (lf 810740297943646248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 1053968763756265562) (lf 7583703081) (lf 7583703081)) (lf 15772475619) (lf 3408241)) (node (node (lf 7896026202252887867526) (lf 8265060173910305767468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 1130525561656688652) (lf 32439015923739) (lf 32439015923739)) (lf 8855504637150434525356) (lf 1035930177937129530)) (node (node (lf 6644097059) (lf 9150593965840568942644) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 1130514569895690302) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 7822230218754297856024)) (node (node (lf 1400875) (lf 8486457149184428113996) (lf 1400875) (lf 1400875)) (node (lf 53332287348761) (lf 855774093717782564) (lf 53332287348761) (lf 53332287348761)) (lf 3211559) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286725) (lf 9150359765465805717532) (lf 286725) (lf 286725)) (node (lf 102816082665643) (lf 1008918473160212556) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526963769369) (lf 855775194571587622) (lf 66526963769369) (lf 66526963769369)) (lf 3375405)) (node (node (lf 647185) (lf 9150395800859894513704) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 1117024657037197402) (lf 132503030833321) (lf 132503030833321)) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 2214797335) (lf 8265096202707324796972) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 1130507970141470742) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407411994831) (lf 954875280517398604)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849485) (lf 138004682096708) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943) (lf 9150395792063801491480))) (node (node (node (lf 1335435) (lf 7527109337371195686940) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8486466160781729382484) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510321749) (lf 999903577189843006) (lf 6510321749) (lf 6510321749)) (lf 3178821)) (node (node (lf 3288473613) (lf 8265096200508301541416) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 131956697071716) (lf 12550856883) (lf 12550856883)) (lf 16040911015) (lf 756688309610414104)) (node (node (lf 102814874558611) (lf 123156845821996) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 1130494776672829472) (lf 105015844192430) (lf 105015844192430)) (lf 1974509) (lf 1106010)) (node (node (lf 125906229436579) (lf 8486457137089800208438) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101190349) (lf 87966836064264) (lf 15101190349) (lf 15101190349)) (lf 2056413) (lf 8486457120597125791768))) (node (node (node (lf 319495) (lf 8486457122796149047324) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 8634112170965712289876) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12913153249393756454942) (lf 3178841)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 137998104625160) (lf 65425170161703) (lf 65425170161703)) (lf 2039977) (lf 1026913083346157608)) (node (node (lf 990879889489084556) (lf 837768492777685044) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6644359235) (lf 1130534359360454692) (lf 6644359235) (lf 6644359235)) (lf 2056437) (lf 6715317487938654404632)) (node (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 8781505939988143390732) (lf 14295916739) (lf 14295916739)) (lf 3482023) (lf 8634085116382599184408))) (node (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 9150621006130030886998) (lf 11745452199) (lf 11745452199)) (lf 15101321377) (lf 3391845)) (node (node (lf 14295670917) (lf 8412535047308448284716) (lf 14295670917) (lf 14295670917)) (node (lf 8120606761) (lf 1130491476795719692) (lf 8120606761) (lf 8120606761)) (lf 9224444022773874507946) (lf 1026919680415924276)) (node (node (lf 123705863905425) (lf 8265105214304626065460) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979607107) (lf 1130525563669954602) (lf 58829979607107) (lf 58829979607107)) (lf 958517) (lf 9150341748868272947224)) (node (node (lf 26940786663433) (lf 9150611983537613340730) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 747685504979615776) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 6862945485923151052828)))) (node (node (node (node (lf 548883) (lf 7822230220953321111580) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 1117004865827717196) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133398212635) (lf 855777393594843178) (lf 51133398212635) (lf 51133398212635)) (lf 3211569)) (node (node (lf 1187979) (lf 8412535045109425029160) (lf 1187979) (lf 1187979)) (node (lf 8855234388183685070992) (lf 9150621011627589025888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1603345245797105700) (lf 3473785)) (node (node (lf 48930482233353) (lf 116559775957036) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124077) (lf 1130491477735243802) (lf 4094124077) (lf 4094124077)) (lf 1080995317913600174) (lf 963886877818667092)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 138003608223814) (lf 5302214727) (lf 5302214727)) (lf 17249018103) (lf 8264961083723387158552))) (node (node (node (lf 1597603) (lf 8264979100320919928860) (lf 1597603) (lf 1597603)) (node (lf 11068316684945203691532) (lf 1026937269984641108) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6241820701) (lf 3293511)) (node (node (lf 10805715085) (lf 8265105207707556298792) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150666053121420951658) (lf 12550824083) (lf 12550824083)) (lf 16712081639) (lf 10201653272)) (node (node (lf 102264984453258) (lf 126455380754476) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015844192430) (lf 1130507970812559392) (lf 105015844192430) (lf 105015844192430)) (lf 974965) (lf 1117018061242564708)) (node (node (lf 125906229469349) (lf 8486466144289054965814) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679505) (lf 104459510726664) (lf 1679505) (lf 1679505)) (lf 1153058959936815324) (lf 8265105198911463276568))) (node (node (node (lf 79790579942186610048679940) (lf 1080949679992815644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 9150639019429028773972) (lf 4228259887) (lf 4228259887)) (lf 15034212566) (lf 3440987)) (node (node (lf 14295441555) (lf 9150638995239772962856) (lf 14295441555) (lf 14295441555)) (node (lf 1107989974220161190) (lf 138000118136840) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 61030076604459) (lf 837764098019508268)) (node (node (lf 2080595991) (lf 7896125296833490157620) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 137999849914406) (lf 55531042021443) (lf 55531042021443)) (lf 2023635) (lf 8264843990133075312664)) (node (node (lf 100617059360931) (lf 136351656640566) (lf 100617059360931) (lf 100617059360931)) (node (lf 963886882651390098) (lf 855766398478565398) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260681) (lf 8486529178191163850776))) (node (node (node (lf 81000833945388945089052676) (lf 8264916056523206393896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 1859683) (lf 3539301)) (node (node (lf 1237015) (lf 837764094731173932) (lf 1237015) (lf 1237015)) (node (lf 991257) (lf 1130496974353940492) (lf 991257) (lf 991257)) (lf 15906726061) (lf 1116991672963498036)) (node (node (lf 123156108116112) (lf 117659824472116) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233317385788735498) (lf 138000521019440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007221) (lf 7822194189957278826520)) (node (node (lf 2751766537) (lf 9150639005135377612858) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951382) (lf 8781505950983259668512) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440925) (lf 8264898035527627112476)))) (node (node (node (node (lf 1204357) (lf 9150395794262824747036) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 125358016593996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104576584825608357357961290) (lf 8781650074967428808752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211577)) (node (node (lf 1695883) (lf 8486340035802906968104) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 9150666047623862812768) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3375485)) (node (node (lf 10738671766) (lf 117659287601196) (lf 10738671766) (lf 10738671766)) (node (lf 499741) (lf 1130500273828397082) (lf 499741) (lf 499741)) (lf 24696987758) (lf 1117009265149542484)) (node (node (lf 29140078370853) (lf 918834385582129206) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 1130534361910591562) (lf 7449862223) (lf 7449862223)) (lf 1007707) (lf 9150422813661565763608))) (node (node (node (lf 4630585349) (lf 7822338307344378200092) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 14227816532) (lf 95119232770189) (lf 95119232770189)) (lf 15101304989) (lf 3293515)) (node (node (lf 1319057) (lf 1035920280117788712) (lf 1319057) (lf 1319057)) (node (lf 12148170917) (lf 137998105485324) (lf 12148170917) (lf 12148170917)) (lf 16711999657) (lf 1116978478823964700)) (node (node (lf 10478164998020239958028) (lf 131952938975276) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 499761) (lf 1130494776941264932) (lf 499761) (lf 499761)) (lf 974899) (lf 15435874315)) (node (node (lf 8412526040113757855906) (lf 12214550582) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1843345) (lf 6272586616372495335436) (lf 1843345) (lf 1843345)) (lf 141303889133792) (lf 117657945423896))) (node (node (node (lf 9740061028098951421958) (lf 8486511165991677591580) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (lf 53332690051161) (lf 3162463)) (node (node (lf 12147990681) (lf 136350717116456) (lf 12147990681) (lf 12147990681)) (node (lf 450613) (lf 138002265882632) (lf 450613) (lf 450613)) (lf 131407546245347) (lf 11543863340)) (node (node (lf 6375858207) (lf 112162266251316) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 1130525563401519142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2056371) (lf 6641584554839210524696)) (node (node (lf 8486285992611741450374) (lf 9150539925943575281722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262509879364) (lf 6493992588950267789338) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3244301) (lf 9150620972045170425880))) (node (node (node (lf 112710479093893) (lf 7527082322370501181480) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 15033172058) (lf 3288703017) (lf 3288703017)) (lf 15772459235) (lf 3457387)) (node (node (lf 118209782145171) (lf 9150422824656682041388) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 137998105100300) (lf 33539064422427) (lf 33539064422427)) (lf 15906676941) (lf 12214951990)) (node (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228362) (lf 1071953476190060592) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8121147447) (lf 9150359763266782461976)) (node (node (lf 11879653543) (lf 954875277229064268) (lf 11879653543) (lf 11879653543)) (node (lf 66526426882133) (lf 7453277329477995986980) (lf 66526426882133) (lf 66526426882133)) (lf 3195173) (lf 6715389547731715719196)))) (node (node (node (node (lf 1204359) (lf 7822239228152575868956) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9150639015030982262860) (lf 1417261) (lf 1417261)) (node (lf 6510321755) (lf 104459510792254) (lf 6510321755) (lf 6510321755)) (lf 3277119)) (node (node (lf 927837190414745734) (lf 9150503887250951602216) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12282405043) (lf 126459138850916) (lf 12282405043) (lf 12282405043)) (lf 65428391780391) (lf 3473789)) (node (node (lf 50031738740763) (lf 1116987273641672748) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1130514567479771162) (lf 1564735) (lf 1564735)) (lf 1974511) (lf 14362402902)) (node (node (lf 88253503491431971867082756) (lf 7896161326730020814902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972619) (lf 855766396733407240) (lf 14966972619) (lf 14966972619)) (lf 761917) (lf 7896161310237346398232))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 123159530176596) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008927826794610844) (lf 3424597)) (node (node (lf 1237139) (lf 8855446054063609479208) (lf 1237139) (lf 1237139)) (node (lf 4228309015) (lf 138001460928574) (lf 4228309015) (lf 4228309015)) (lf 1876137) (lf 810740301231980584)) (node (node (lf 14832345243) (lf 8264961099116549947444) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 1130507971080994852) (lf 4765294659) (lf 4765294659)) (lf 811091) (lf 16644137080)) (node (node (lf 8412526040113757855876) (lf 123157516910646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107603027) (lf 765688908372852748) (lf 6107603027) (lf 6107603027)) (lf 3252619) (lf 1116976278525394968))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 9150593984532266614870) (lf 11879702699) (lf 11879702699)) (lf 1585320401457348640) (lf 3440993)) (node (node (lf 14295670937) (lf 8412526040109193527340) (lf 14295670937) (lf 14295670937)) (node (lf 8120623129) (lf 138004682096648) (lf 8120623129) (lf 8120623129)) (lf 9224444023324234498250) (lf 954862086377865268)) (node (node (lf 6509830173) (lf 8486457135990288580660) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 138000118349866) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9224480056518695862450) (lf 756688306322079768)) (node (node (lf 1384489) (lf 1035930175722438714) (lf 1384489) (lf 1384489)) (node (lf 52232775721043) (lf 8191210137324945391642) (lf 52232775721043) (lf 52232775721043)) (lf 3260687) (lf 131951596797976))) (node (node (node (lf 7527046280383705464964) (lf 8264952085320225423400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 1117019159478976602) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15504007363) (lf 3441009)) (node (node (lf 963870386017198214) (lf 9150503889449974857772) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558541550665770) (lf 1130534357749841932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1957999) (lf 1053944576715079738)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 138001460691006) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 7896017195049270280216)) (node (node (lf 58827831877675) (lf 9150539935839179931724) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882073) (lf 855774095059959844) (lf 66526426882073) (lf 66526426882073)) (lf 3227943) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 548869) (lf 94568469331996) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 1026932871938129996) (lf 129204361732267) (lf 129204361732267)) (node (lf 12691792317210438565912) (lf 8191210143922015158310) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3391789)) (node (node (lf 385055) (lf 98967321215016) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 16107044954) (lf 132503030833297) (lf 132503030833297)) (lf 1876069) (lf 3408249)) (node (node (lf 1677910025) (lf 8412670155297269645356) (lf 1677910025) (lf 1677910025)) (node (lf 1126002723126591642) (lf 1130514567211335702) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 131407411994799) (lf 112159514902604)) (node (node (lf 12013854883) (lf 9150639001836842729524) (lf 12013854883) (lf 12013854883)) (node (lf 130305886871693) (lf 138002265882694) (lf 130305886871693) (lf 130305886871693)) (lf 16577650871) (lf 98966247473176))) (node (node (node (lf 1597579) (lf 7822257242551085383708) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9150548947436481200212) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510321741) (lf 1071961172301512766) (lf 6510321741) (lf 6510321741)) (lf 3162439)) (node (node (lf 2214731785) (lf 8412670153098246389800) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (lf 1108016365720846502) (lf 810731505138958360)) (node (node (lf 85772310036618) (lf 9150611975841031946284) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819316918) (lf 1130496975696117792) (lf 12819316918) (lf 12819316918)) (lf 16175177905) (lf 1138778)) (node (node (lf 99517413531813) (lf 9150539923744552026166) (lf 99517413531813) (lf 99517413531813)) (node (lf 1843407) (lf 90165859352584) (lf 1843407) (lf 1843407)) (lf 2105581) (lf 8634031073187070640152))) (node (node (node (lf 581639) (lf 8855392004271011168284) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8855473099850629562452) (lf 1433647) (lf 1433647)) (lf 12913148743045081579550) (lf 3277145)) (node (node (lf 14161207443) (lf 8634112146776456478760) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 137999044263944) (lf 105015642841255) (lf 105015642841255)) (lf 1117024664420122792) (lf 1035920280117379083)) (node (node (lf 2214846491) (lf 8633913994989921583156) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1130496976098770982) (lf 14161633475) (lf 14161633475)) (lf 2007219) (lf 7822122132363240767512)) (node (node (lf 100616656707747) (lf 9150639002936354357302) (lf 100616656707747) (lf 100616656707747)) (node (lf 14295916691) (lf 7010483406417541988374) (lf 14295916691) (lf 14295916691)) (lf 3178761) (lf 8855446045267516456984))) (node (node (node (lf 1155085) (lf 6715389554328785485864) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 15101304993) (lf 3424613)) (node (node (lf 954848893111255172) (lf 100067101294636) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120606745) (lf 738667312957390860) (lf 8120606745) (lf 8120606745)) (lf 16175177963) (lf 1035926879670681652)) (node (node (lf 88521156264080) (lf 8486466143189543338036) (lf 88521156264080) (lf 88521156264080)) (node (lf 99739700883462732043010058) (lf 1071950177655177258) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040053) (lf 92369177608216)) (node (node (lf 2751782921) (lf 125356808634426) (lf 2751782921) (lf 2751782921)) (node (lf 103367511432038939215151126) (lf 792721501253402656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463) (lf 7527028272577902870556)))) (node (node (node (node (lf 548899) (lf 810733700873879580) (lf 548899) (lf 548899)) (node (lf 129205167055019) (lf 13690945612) (lf 129205167055019) (lf 129205167055019)) (node (lf 52232909905947) (lf 8781505956480817807402) (lf 52232909905947) (lf 52232909905947)) (lf 3424565)) (node (node (lf 1433745) (lf 8855256902879259574312) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 126458870415456) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13134604253569890156580) (lf 3506553)) (node (node (lf 5972959257) (lf 8265105209906579554348) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 1130493676758532122) (lf 4094124061) (lf 4094124061)) (lf 1080995317645164718) (lf 116557561413716)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 138004682096710) (lf 7449731147) (lf 7449731147)) (lf 140754200477940) (lf 8412535036313332006936))) (node (node (node (lf 7158066364012550996100) (lf 8412553052910864777244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316686594672459788) (lf 1035944469373599828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 6241755165) (lf 3342663)) (node (node (lf 11879456909) (lf 9150548923247225389096) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 131957099724906) (lf 1482805) (lf 1482805)) (lf 1974503) (lf 10201686040)) (node (node (lf 1286173) (lf 9150638997438796218412) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 137999447277600) (lf 516145) (lf 516145)) (lf 1007735) (lf 15301927012)) (node (node (lf 99517413499013) (lf 9150548930943806783542) (lf 99517413499013) (lf 99517413499013)) (node (lf 16175079629) (lf 1071961172301299720) (lf 16175079629) (lf 16175079629)) (lf 17249018097) (lf 8412679151501408124952))) (node (node (node (lf 9739988966106397196292) (lf 1116978477548650524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 15034212558) (lf 3473755)) (node (node (lf 12147990675) (lf 128654135607336) (lf 12147990675) (lf 12147990675)) (node (lf 1107989974220161174) (lf 138000520839176) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 13355992209000575549514) (lf 1053936880133685292)) (node (node (lf 4228112411) (lf 918833286070501428) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 137999849930790) (lf 55531042086981) (lf 55531042086981)) (lf 2023603) (lf 8412417942723020161048)) (node (node (lf 127005875298467) (lf 9150503897146556252218) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972369477) (lf 8781505945485701529622) (lf 48933972369477) (lf 48933972369477)) (lf 3293449) (lf 9150611964845915668504))) (node (node (node (lf 81000834017446539126980612) (lf 9150359772062875484200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 6913040483) (lf 3424615)) (node (node (lf 84022336846697872777953286) (lf 8412553061706957799468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120508441) (lf 1130500272888872972) (lf 8120508441) (lf 8120508441)) (lf 16175177957) (lf 12080701492)) (node (node (lf 123156108083344) (lf 1008905279020679220) (lf 123156108083344) (lf 123156108083344)) (node (lf 129206375243971) (lf 1130514568956166192) (lf 129206375243971) (lf 129206375243971)) (lf 2023543) (lf 7895981166252251250712)) (node (node (lf 3288670217) (lf 128655343566906) (lf 3288670217) (lf 3288670217)) (node (lf 135254360342678) (lf 747687704002871332) (lf 135254360342678) (lf 135254360342678)) (lf 3490077) (lf 9150341751067296202780)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 8855473095452583051340) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 104576584825608357357961242) (lf 104458302816318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277113)) (node (node (lf 1433735) (lf 8633913988392851816488) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (lf 61029808365639) (lf 3391869)) (node (node (lf 1269787) (lf 1008900880974168108) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1130507970409906202) (lf 4094074925) (lf 4094074925)) (lf 202317723713584) (lf 14228185172)) (node (node (lf 55528357437477) (lf 8486421108292781178934) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 1071978764957499486) (lf 1695947) (lf 1695947)) (lf 1007675) (lf 102264782405656))) (node (node (node (lf 4630618117) (lf 8265060165114212745244) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 8412724220483030745172) (lf 130303739125925) (lf 130303739125925)) (lf 14832804045) (lf 3490125)) (node (node (lf 1450129) (lf 1080956277062582312) (lf 1450129) (lf 1450129)) (node (lf 134152566751396) (lf 137999045009434) (lf 134152566751396) (lf 134152566751396)) (lf 1892521) (lf 10470088732)) (node (node (lf 10805813403) (lf 136350985551916) (lf 10805813403) (lf 10805813403)) (node (lf 401441) (lf 1130496975964553252) (lf 401441) (lf 401441)) (lf 1007715) (lf 1117021359777448042)) (node (node (lf 8412490009117514285188) (lf 8412724203990356328502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1080987069697327248) (lf 7453223273088327909388) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3187075) (lf 1008889885857890328))) (node (node (node (lf 106507) (lf 9150593952646429409308) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1117010363385856086) (lf 4228243495) (lf 4228243495)) (lf 53332690018337) (lf 3277151)) (node (node (lf 14295474329) (lf 7527082324569524437036) (lf 14295474329) (lf 14295474329)) (node (lf 450601) (lf 8255111176) (lf 450601) (lf 450601)) (lf 131407546245291) (lf 819754097556504628)) (node (node (lf 1318945) (lf 7896161325630509187124) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1130534359494672422) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859795) (lf 6715371531134182948888)) (node (node (lf 8486322021408760414342) (lf 116560715481146) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12544308438262711230532) (lf 7010528444612839030810) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3162383) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 7822230227550390878248) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 1080989262411497562) (lf 62125695672361) (lf 62125695672361)) (lf 15369789635) (lf 3285391)) (node (node (lf 819738705199775878) (lf 102266124582956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115739) (lf 1130514566540247052) (lf 34638576115739) (lf 34638576115739)) (lf 15906676909) (lf 102263641817146)) (node (node (lf 2886000675) (lf 8486511179185817124916) (lf 2886000675) (lf 2886000675)) (node (lf 1053954476615417994) (lf 1130534360165761072) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986798679) (lf 94568200896536)) (node (node (lf 11879653541) (lf 8265096220299510841420) (lf 11879653541) (lf 11879653541)) (node (lf 48934106603545) (lf 792723700276658212) (lf 48934106603545) (lf 48934106603545)) (lf 3309861) (lf 6862963500321660567580)))) (node (node (node (node (lf 1335431) (lf 819740900128636956) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9150666036628746534988) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241869909) (lf 999903577189695550) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 1187857) (lf 112161460944936) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9150639028225121796196) (lf 12550840499) (lf 12550840499)) (lf 61029808136231) (lf 3506557)) (node (node (lf 85231410240267290920763402) (lf 11543461932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 137999044771866) (lf 4228341815) (lf 4228341815)) (lf 16175194289) (lf 123154631229530)) (node (node (lf 95119098552483) (lf 954863182601158710) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040714443) (lf 82469277843464) (lf 16040714443) (lf 16040714443)) (lf 1711434936395464764) (lf 954846689926742040))) (node (node (node (lf 1351813) (lf 954848888949997596) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 8855464092651374805076) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1826911) (lf 3473749)) (node (node (lf 1269907) (lf 9150593959243499175976) (lf 1269907) (lf 1269907)) (node (lf 3691307031) (lf 16845283398) (lf 3691307031) (lf 3691307031)) (lf 2040049) (lf 954855489308098600)) (node (node (lf 10805813389) (lf 8633895980591412068404) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 137999715713060) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 6198808653873847435288)) (node (node (lf 88858040197222780681601030) (lf 8486529194683838267446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704933395) (lf 792710506137124876) (lf 5704933395) (lf 5704933395)) (lf 3318163) (lf 10201284632))) (node (node (node (lf 1155211) (lf 9150638988642703196188) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 123159664394326) (lf 11879702695) (lf 11879702695)) (lf 1585320401323098144) (lf 3490145)) (node (node (lf 12147990661) (lf 8486313016404165951532) (lf 12147990661) (lf 12147990661)) (node (lf 434217) (lf 1130488178260787212) (lf 434217) (lf 434217)) (lf 9224444023324234498218) (lf 963869285632622644)) (node (node (lf 6509830169) (lf 8855392017465150701620) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 138000118366250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 991349) (lf 8264898033328603856920)) (node (node (lf 2751782949) (lf 1116994970223067194) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 8781505947684724785178) (lf 52232775721031) (lf 52232775721031)) (lf 3293455) (lf 136349643374616))) (node (node (node (lf 7527046286980775231620) (lf 8486313014205142695976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526761) (lf 15435874394) (lf 97318524526761) (lf 97318524526761)) (lf 15504007331) (lf 3457393)) (node (node (lf 963870385950048390) (lf 112161729380396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1130488178931875862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129856929895) (lf 1116994971498381370)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 1495245658989871172) (lf 1130525565012131902) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16712130775) (lf 810731501850624024)) (node (node (lf 90067113590792198824411146) (lf 116561923440716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769429) (lf 8781505953182282924068) (lf 66526963769429) (lf 66526963769429)) (lf 3309863) (lf 774704903854850076))))) (node (node (node (node (node (lf 286731) (lf 6862999529118679597084) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 1035940071327088716) (lf 102815948431523) (lf 102815948431523)) (node (lf 52233044189259) (lf 8781505954281794551846) (lf 52233044189259) (lf 52233044189259)) (lf 3457325)) (node (node (lf 647199) (lf 7822239234749645635624) (lf 647199) (lf 647199)) (node (lf 797232803100295312) (lf 16643981402) (lf 797232803100295312) (lf 797232803100295312)) (lf 55531981545509) (lf 3424633)) (node (node (lf 5972893719) (lf 8486457131592242069548) (lf 5972893719) (lf 5972893719)) (node (lf 499771) (lf 1130525562327777302) (lf 499771) (lf 499771)) (lf 1080995317913796814) (lf 1008918476045942860)) (node (node (lf 15235080355) (lf 128654940913716) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097464460) (lf 8255111238) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2039929) (lf 7822239225953552613400))) (node (node (node (lf 1335443) (lf 7896044218846057807900) (lf 1335443) (lf 1335443)) (node (lf 11068316686594672508964) (lf 117661971955796) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6510321693) (lf 8781650082664010203198) (lf 6510321693) (lf 6510321693)) (lf 3211591)) (node (node (lf 3288473609) (lf 9150539916047970631720) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9150639029324633423974) (lf 12282388627) (lf 12282388627)) (lf 16711999717) (lf 1026904287253135384)) (node (node (lf 102265051635850) (lf 125355869110316) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819316910) (lf 1130500274231050272) (lf 12819316910) (lf 12819316910)) (lf 2105585) (lf 1053965467436007520)) (node (node (lf 95119098552453) (lf 116560447045686) (lf 95119098552453) (lf 95119098552453)) (node (lf 1843405) (lf 91265370996744) (lf 1843405) (lf 1843405)) (lf 2105565) (lf 9150539907251877609496))) (node (node (node (lf 1237127) (lf 9150539909450900865052) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 9150621005030519259220) (lf 3288719403) (lf 3288719403)) (lf 123710025162959) (lf 3359067)) (node (node (lf 14161240211) (lf 8855473075661373751336) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 137999446966280) (lf 105015642742935) (lf 105015642742935)) (lf 61030076801099) (lf 11275395112)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1130500274633703462) (lf 15235375299) (lf 15235375299)) (lf 2056439) (lf 7895909108658213191704)) (node (node (lf 100617059377319) (lf 128655075131446) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430134467) (lf 720658409657204758) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 9150593950447406153752))) (node (node (node (lf 42334217805837) (lf 6862963506918730334248) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 128657222615126) (lf 16040452267) (lf 16040452267)) (lf 17248821409) (lf 3457381)) (node (node (lf 954862087250788484) (lf 7527109346167288709164) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 335897) (lf 1130493675819008012) (lf 335897) (lf 335897)) (lf 15906726117) (lf 1116991671687872519)) (node (node (lf 1008894837687255184) (lf 8855401024664405458996) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291179273090748661770) (lf 1130534359763107882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007269) (lf 6641602569237720039448)) (node (node (lf 3288670245) (lf 8634112156672061128762) (lf 3288670245) (lf 3288670245)) (node (lf 135254830145746) (lf 855771896036704288) (lf 135254830145746) (lf 135254830145746)) (lf 3195163) (lf 7822176177757792567324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952078723155656732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022243) (lf 9150593979034708475980) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232909840411) (lf 855780692129726512) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 1695889) (lf 9150404808059149271080) (lf 1695889) (lf 1695889)) (node (lf 1080961229026295952) (lf 9150639026026098540640) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1603345245796859940) (lf 3187075)) (node (node (lf 5972893705) (lf 8412679162496524402732) (lf 5972893705) (lf 5972893705)) (node (lf 499765) (lf 1130494776270176282) (lf 499765) (lf 499765)) (lf 1076488969238724782) (lf 1008922874092453972)) (node (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 111058929516618) (lf 6375989319) (lf 6375989319)) (lf 2056315) (lf 9150404799263056248856))) (node (node (node (lf 872488965) (lf 9150422815860589019164) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1080980466318393428) (lf 97318390292645) (lf 97318390292645)) (lf 15101305045) (lf 3195211)) (node (node (lf 1187981) (lf 117659019165736) (lf 1187981) (lf 1187981)) (node (lf 3557187621) (lf 136355146301546) (lf 3557187621) (lf 3557187621)) (lf 16175128745) (lf 810733704162213916)) (node (node (lf 18143888236557) (lf 128654404042796) (lf 18143888236557) (lf 18143888236557)) (node (lf 516129) (lf 1130514567882424352) (lf 516129) (lf 516129)) (lf 974947) (lf 1117019160754192486)) (node (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (node (lf 16174915729) (lf 130849266401288) (lf 16174915729) (lf 16174915729)) (lf 17249018081) (lf 8486466127796380549144))) (node (node (node (lf 9740061023700435124228) (lf 10469720092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 9150666041026793046100) (lf 3154468903) (lf 3154468903)) (lf 14967029966) (lf 3490139)) (node (node (lf 14295670931) (lf 9150666016837537234984) (lf 14295670931) (lf 14295670931)) (node (lf 1107986125593821334) (lf 138001460477960) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13355992209000575549482) (lf 1116987274916986924)) (node (node (lf 6375596059) (lf 8265060178308352278580) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 1130514568285077542) (lf 55531042021381) (lf 55531042021381)) (lf 2056419) (lf 9150287705672744402968)) (node (node (lf 127005875364007) (lf 112162668904506) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400632900) (lf 7010483408616565243930) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765) (lf 125354526933016))) (node (node (node (lf 81000834017453136398098442) (lf 94569274638376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959783715651750) (lf 1026943867054456922) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7181475939) (lf 3359083)) (node (node (lf 100615582834835) (lf 8486340038001930223660) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511308763640348606488) (lf 855760903269236748) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 16175177933) (lf 1116992772475125814)) (node (node (lf 1335331) (lf 1116991671688183860) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 999895882152001584) (lf 129206509461699) (lf 129206509461699)) (lf 8121147495) (lf 8264916047727113371672)) (node (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (node (lf 135254830145686) (lf 7453250307880231714852) (lf 135254830145686) (lf 135254830145686)) (lf 3522845) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 6863008536317934354460) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 9150621000632472748108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104576584816600607743361050) (lf 104459510775870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359035)) (node (node (lf 1695879) (lf 102265856147496) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (lf 61029808365607) (lf 3416479)) (node (node (lf 50029725442067) (lf 1026915279752085548) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094074909) (lf 137999044608026) (lf 4094074909) (lf 4094074909)) (lf 202317723713584) (lf 1008923973604081750)) (node (node (lf 55528894308389) (lf 9150503894947532996662) (lf 55528894308389) (lf 55528894308389)) (node (lf 1827023) (lf 1130534363252768862) (lf 1827023) (lf 1827023)) (lf 2056427) (lf 9150503878454858579992))) (node (node (node (lf 4630814725) (lf 8855355975473992138780) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 8486511196778003169364) (lf 97318390243469) (lf 97318390243469)) (lf 14832803997) (lf 3375445)) (node (node (lf 1204243) (lf 11275026472) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 137999850315814) (lf 1499191) (lf 1499191)) (lf 1974501) (lf 10470121500)) (node (node (lf 88521223397517) (lf 7822239241346715402292) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441185969645944864) (lf 792723702625468452) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1007699) (lf 15704612970)) (node (node (lf 8412526037914533249156) (lf 8486511180285328752694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728595) (lf 738667310608580620) (lf 1728595) (lf 1728595)) (lf 3195139) (lf 1026904284635807768))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 14362034262) (lf 7449468967) (lf 7449468967)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 12147957893) (lf 810742496966901804) (lf 12147957893) (lf 12147957893)) (node (lf 450585) (lf 16845045768) (lf 450585) (lf 450585)) (lf 131407411962027) (lf 837768496066019380)) (node (node (lf 2214830105) (lf 954862083089530932) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 1130500274902138922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859763) (lf 7527028270378879615000)) (node (node (lf 8486322024707362447494) (lf 117660227125306) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 134155184283858) (lf 7453340374375221149722) (lf 134155184283858) (lf 134155184283858)) (lf 3211535) (lf 128653061865496))) (node (node (node (lf 6346382602072256233604) (lf 7896017203845363302440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 15301640282) (lf 7583703085) (lf 7583703085)) (lf 15369789603) (lf 3309935)) (node (node (lf 963853893275631750) (lf 918828888023990316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 76974069055500) (lf 34638576050203) (lf 34638576050203)) (lf 15906480301) (lf 102263910252602)) (node (node (lf 3422871587) (lf 8855446060660679245876) (lf 3422871587) (lf 3422871587)) (node (lf 1053955576127045770) (lf 138001460543550) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7986798647) (lf 7527082313574408159256)) (node (node (lf 96768366002340) (lf 8412670172889455689804) (lf 96768366002340) (lf 96768366002340)) (node (lf 66526963769431) (lf 8191147092427720228900) (lf 66526963769431) (lf 66526963769431)) (lf 3162407) (lf 7527046286976412385308)))) (node (node (node (node (lf 1597575) (lf 9150404801462079504412) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 136353133035596) (lf 33538393350187) (lf 33538393350187)) (node (lf 6241869901) (lf 1071961172301365310) (lf 6241869901) (lf 6241869901)) (lf 3522881)) (node (node (lf 1140957193) (lf 7896161319033439420456) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 128658162139236) (lf 12148170915) (lf 12148170915)) (lf 13208400242012121219110) (lf 3539325)) (node (node (lf 85232590957989897477251082) (lf 8412724198492798189612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732412989545260630046) (lf 1130525562596212762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 17248952559) (lf 126453166162010)) (node (node (lf 99517145063587) (lf 8265096208204882935862) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040845519) (lf 855768595756695560) (lf 16040845519) (lf 16040845519)) (lf 2105595) (lf 8265096191712208519192))) (node (node (node (lf 73735) (lf 8265096193911231774748) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 9150611997831264501844) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332690034775) (lf 3490133)) (node (node (lf 1466515) (lf 123156577386536) (lf 1466515) (lf 1466515)) (node (lf 34638307680295) (lf 138002266234954) (lf 34638307680295) (lf 34638307680295)) (lf 16712081577) (lf 963862688562855976)) (node (node (lf 14832378013) (lf 9150404814656219037748) (lf 14832378013) (lf 14832378013)) (node (lf 5033746499) (lf 1130514568150859812) (lf 5033746499) (lf 5033746499)) (lf 111830139851395718072385586) (lf 6346382606463792283672)) (node (node (lf 88859811084653856798556166) (lf 9150611981338590085174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 855760900920426508) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 8412724187497681911832))) (node (node (node (lf 1269899) (lf 9150666010240467468316) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8855464093750886432854) (lf 12819243183) (lf 12819243183)) (lf 15101321437) (lf 3514795)) (node (node (lf 14295474309) (lf 9150395803058917769260) (lf 14295474309) (lf 14295474309)) (node (lf 434201) (lf 720652914045222924) (lf 434201) (lf 434201)) (lf 9224444023324234301610) (lf 98965375369268)) (node (node (lf 87046200935750735069642768) (lf 9150539922645040398388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50032947060803) (lf 1130514568553513002) (lf 50032947060803) (lf 50032947060803)) (lf 958565) (lf 8412471985918548705304)) (node (node (lf 22542605918217) (lf 12482986042) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232641470535) (lf 8781559990880253329434) (lf 52232641470535) (lf 52232641470535)) (lf 3326223) (lf 6346436651858344083484))) (node (node (node (lf 139275) (lf 8633886966795087544360) (lf 139275) (lf 139275)) (node (lf 132503030849709) (lf 1117021358502264922) (lf 132503030849709) (lf 132503030849709)) (lf 15772442819) (lf 3482023)) (node (node (lf 1253401) (lf 7896161321232462676012) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 1130491477466808342) (lf 105015911276715) (lf 105015911276715)) (lf 61030076833871) (lf 12483354682)) (node (node (lf 12013838499) (lf 8855473082258443518004) (lf 12013838499) (lf 12013838499)) (node (lf 12249052438445024641036) (lf 1130534361105285182) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16712130743) (lf 8264952076524132401176)) (node (node (lf 90068884478223274941366282) (lf 9150548943038434689100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287332377) (lf 792724799788285990) (lf 53332287332377) (lf 53332287332377)) (lf 3195179) (lf 8412490002516081475612))))))
set_option maxRecDepth 524288 in
private def p22395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc6558660990b02843688cbb168a314e24e8b5c8c5b02bc2efc03b00ed16fe66585fa8b7b0514097808900d616d62ea868f0b9d02a62cc89e8814332ec05086d100b209340ed80a9197a32a42de8aeb168a2d740518391159600bc663804f037e171400685b50c4a0d5a2dec0a9197a32ec2a3854f094a1b4402c824d03b616f42df8221125516fe0508ae915e62b0c03f8391198d16f605380a3158502a665d85470a9e1294305805903b61b4466c8cc519ba02a41b4c395190902a612685970b760da405480a7158e2b145698c53099629e22ddc38d07222e121b4c0a10b32165c1b48b4d16322e1403f84cb0bf6279c53c85bb0236334a1b4c5bf00fe17f466385bd15a618ac1b445bf8b32165c5878b4f09960cfc4f38a7906ae046c31680890b7e177a663c5f70bfa16d42de85c50c56331a66eccbb19b2017405086d100b209340ed8b4516ba2b2c1c880a7015e337404c8c8516be0cfc1ab86250c5616d42de85c50bfa013c00181be99bb182c5888cc5008e1664195809b056e0e5c0e08b630bf6053c66dc5bb19a717640444cd1811217542ec85b50b7617143148cc7998e013a653c08906ae17643418628992f08cc10a4c958bfa195c31540a1808601145a6407f82ea06fa02cccbb0da2028402c807f19590da619f835680ff2d1c66c8b5702ea182c589809d00fe095c02181db159a02945938c4d03ee2dc401d83690b7217e4668436980ba335c2ff862f19a632145b684cb081e07fc1b4821b06f201ea642c05d0b2e329a02cc0a100ba32ec5a386d100b233645ab8c85192a325a642c17504ae010c0ed8c8519a306fc24e8b6a990b182c5898cd704ae010c2fd85bb0bb20224642814f19a1336602e85990b2e099410a823303ed335624e835680b316642cb805700b22c4c5ab8c8904ca009c10c4c979602335c12b804303b602242ec85bb0bf60af402185990b2e06f464c816f16ae099410c4c9580ba321464a8137826e2c9a050c59901420c92642c145028e2c4c64b8b00814332ec3688b47197a32a45ab817504ae076c02182b7037a17ec2dd85d915da015466b8c850112028466a8b2699af0e445b54cd595da01546268b710726022404f8acc99a70e4c1ca8b6d16d6132c19f840f06d53216642860b1626053c0a28cd196e2333e6268b268c17017c64b40ed8096000407645d18ba21a443054ccd866a2cb2665c6830bb133260f68ac4998f00141ab4cc580ae01645884c959626052c580413d80ba04f464a4c91832e2382368cc910da216842cc8cb7047a330e1328326998309240218599011217642dd83250bf60adc0de4cbf99320adc1924cbb8b3232ba64dc14b01d932466488c8119362cc42cc85530a8e04446504c91997e326c5988cbb198104de09b8c90998304f40b24c9b997e1b4411b8c9a997f1b4465b8cbd8b4216642cb823f048601841328cb2997716646454cb382fa0862368cca916ce1b446598cb716ea088457d80ab19522d9c6598cb716ea1b441108afb00ba08745a1803b027a01da65cc68f0c4932de2cc8cb584be0c9a659cb31066a32c412f8b74996316641934caf84d20c9a648c599024f017c09348058aa6151c0238049059e3242369c0bb01e91786076804b0bc21a3c2e246d1923a167c2cc85470a860c94193809904be2dd4656833516621b4448980f10eea0bac2c689348da3166447a86d3192e2c8408c88050da2165c1ec844f172e10fc2078923172605841bb802901ed32b62cc832704d232141924cab8d421a02654c5990b2e06ee03081ba994f0e041b94ca58b7a17f2651c12b00520ddc04c832699430c9c64fc269059d32762fe80890b7a177264dc33516e9325e2cc8c968377099410a41b3836600540dd4c9982ea06f264bc0c30255325601c807699270e3c5c64c918b3202541954c8f809209a4646c17b03a119f6024826902f6074a2e1c5c30cf9322e046832699131664643c05f025532162a98547059d320e2cf85470a861632640c599064931fe2cc8c7d84da0c9a63dc569086a0f5a0c3c5690b1906160c281870ab531e607882ce8cb7046409845c18cb61704343858898ef15fc63648db85ba236a349c6930b3918ee31d85c10d331a642ce4c7584f21452639cc59005931c601d81b498df18e434b865898db15942c64c6b8d1218ea31bc6370c8f1a84323460d8d121832634c0270052120a633c263042505fe0bf817d06093196181830500c205f41328212860b16641824c63811e11322f1c6750bc5318614e82b498bf024c04b802c98bb157c2478c5b8b3a1994344869898b305fc0c0855a98af03041e54c55872e1122629cc4d189d194e347865298a302ec07244678b2e16644f6446581620a321f7c0c9034200b21f4c3ef0a960fa2230c46708ca16aa22fc46108be16aa627cad3081e2b62626c46318970e5c2264c498362068c0164c47887216aa622c41f0b260d84621c4130b3a191c620c6a10d2530fe0c18210987b1a14331c6970cc530ee2c9841f1873089c61bc59d0c0e19fc34d4c35886216aa0e4c5590a9607241674c338b26107c1b084169863106c20a43a5874a0ecc04d40c7818e0492613c3c3078a00b260ec2770a3130166138c1d093a3012617c18304c60762616c41b0b2610fc1df841286fb10941be488d85b20ba44464c2b84ee089a2c4c55d0b11) (ReplayFast.packedGroup 6 0x14861aa804d00d70f6407f80f6803301ac00c809504da14845be40198b3200641938b7c8033165c2cc82f70a422d8c00e8019043101ae08c811b00ae00fc0358cf9048a0984136826719ea2d646768b69013e00bc11085b500d1346600f809a99f3165c67c839d093133e6035840f0b3231f45bc406b881e165c2cc82f700d6007400c801f012a025c10c8cf88a4316842cb859905ee2d8c0308267042a08640be83990a410ebe1d7809a80d7103c17b806b16ba16f45c245218a16026c2908d17815e090a2dec59900c2165c133821900560e741bb406b85ee103c08c811b00ae00fc2cb838f0b7a02cc1cc8d1516be2bac0318373013e00bc04d837900d609142da45bd871e103c02b803f0b2e0e6468a8b5f164a2bac0318373014a00bc1bc85bd048a092c686850a9a2b0e642cb82670931344e59f8ce78112077c0188ce69a230da457c4d0f86d22bea67acb7d15e2103c67a4aeb96c62bac207836916bd34362908b569a170bdc0904d098b32341e17b89de99ef0bdc2cb859919ed341666c8b5904a62dfa681c37906e534061f08c4099ff0cf45628b2099fb132c1b54cfb85e2310266cc25119b117962ec86830c52175434785c5067200ac01f8033009e0d5c0ed85e499f30ddc5af4cf7899627b21b1c25105ee002c006812106c60802593c32f164d334601f8cd08b7716ec5c6838b172533d61b48b7899e7091c1258b5899e333145888175193933be1988b6c99db0e3c5bb4ceb99d6095c12c8b4899d72d5412a8b7e99d30224673c5d50d1e17140274ce580ae2d2c5748033025e01aa671c2c3057e310264ecc9d037d1a1e2cb868699c316644d9831d13bd337e01f81df0062012a287c4930a1d33765b38c811685091e128824716d1336612c8b668bcb124c0e945e18946143a076c03f01da195c2fe81bd0012000c2f040ed807e17342f280ec99270e4c64945bf8b7e0702669c59904be0caa659c51d0a112ce62cb859916722d5c0308cb2990305f46404ccb8c520d52664c25b168932fe02e85970b3208c410a4cad84c21a1a2dac5b5011132865ab82f716d13236030858c9903165c2cc8061045e085a2e9c27b0ba52cee20d83bf087e1052324c0490c912bfe12d82188b1b165c2cc8afe867b0cf4305858d0aa6151c2cc8ca105990cf619e8b3b19922c4a629c62906ad313e2a9854705952cee65b858d0aa6151c05a82cb04ba0cf40ed8b358a520a3a2efc05d015a08dc2ef4b03996e2c4a57fc18304c6086255ec25d03a127162ce86850d2e1a5239bc5470aa20f9a366c33f06a91a1e290850a8c93097464646398d2e19222c6c33d0b2e0b544e345438d121a1a19ec597067a2332233c6970c710cf619e84670a8616342cc83668b1b16842cb806100ba08fc366454388ce2c4c57f832d1629119e57f84670aa6151c2a18b15197e0c742cb89c68a87182c2a98547059a119c2cb8543063a271a2a1c5530a8e0b34581873703ea165c2a185530a8e167c15a893d05c216344e24737857a07cc5a4433d867a119a319cc8516290cf657f8633067a2c543058c4e8c670cf43198abd056e1cdc30582bd16052af615b873700be086c2cb859916922af459d817b03de085c5b48b5904422cd45784abd99120adc39b805f0436165c2cc8027042e2d6410e81f316d11cde2cc8abd065518ce19e8b15056e320219ec31d18a60c6c10d85970b321cdc627860b16220cf40b7821686cf02f4095433d8436165c2cc8b1100c2085c10a8015005605f40c1808d0132091412d826706ee2c345878b1316422c6c1128043037a016c1c68add0bfa01ec32b83790c660d9c19e8b1698a7314c18e8cac998300cc0274cad8636165c4e38cad161a087458985530a8e32fe0f982ca995b0c6c2a98547059607bc642c32d1625314e18e860b0636313e2a985470b2e0b344e34b3580be166405e813902512bfe6588abd84da097c01a413d815604f2478c8f1157a21ba562cb1109962c6a55eccbb03c207b45644ab7989e2b124a2c1e116a523c61388c7f0069185e05e8c888933143c256850a8147028c57e814515fd028624c80a115d517e60ba8cc08ba3018413285990b2e08640b78cc08b93165c1b9814706f200bc03545b982ea12740e144ff8086326462981c0893308941108b3484f71a0c2e4421f87222d320ffc6a10c2d051e2cb806306e60e0457940a3828e052c58540a1843a2b9a01accad0b32330c01a4059969e12745c240358142182c3688059049a076c65d8597198a321410f81ff169e018c051849909fa0da41ca8ae906e62d2c110803506f209ec2e8806c893332ec24c80588147028c24dc36915d112662cb8369197a2ba4110892e83ff1b4465d860b0142087c24a8c85198a1b4424e81750086016412681db0b322e1424c81ff0da2127402c81db0b3213fc1b48cbd15e6247447a80a30236330224cc6d1093a0164110836915e5125e15b8c98843f182c0508cbb0da2087c24acb0f093a2c6210fc6d1190a028402c8cbb092e2d3424c8495156e132c2d085990b2e17e4208840b197e087c17988f1047a06941878944892f1b4464284cb0c16331405080590936125c24e85b9043e17e4208840b157a32fe2c78c4105f2119a620c53f0b3a310434045f98b2e2a022dcc1750086132c12681db0b3207fe0ff85ff0b7217e465f4cab8916)) (q (ReplayFast.packedGroup 6 0xeac04d42f3865a2dd2137c221072a051e68186fe803f01b413d8019003e051c137809f19ea097c1d6426f803209ec036801f028e0284031859701320ddc19c82451926053c02b803f011217542ec868f0d061714314826f04be0be4692849d168e2d2c01981ed009d09be00c80a1007e2ddc66a8b48828f026412285470a9e12940fc8c93029e015c01f859906360bdc13782f30112027c0a38d0f13d2127424d42f3848a151c2a784a5029e165c2cc82f313d227b427e852913dd0bce2ed86750c3618045aa401f84f60dd400f809f19ea32dc1d6401f80da00641ba80a104a6165c13d80631926053c02b803f011217542ec868f0d06173c17982f906d20e541b9837706f2007c19c809b18a602cc24e8ce516450be65bb8b4d0bf22daa179c019192601b41ba80a10a8e153c252859905e627a417c8cb716ed0be624e8cb716910bce02b814f04a600fc0448409081a0be417984c906860eba264c599064e2d221a1c5d90d0617ec3148253007e163c2cc8175093a0d0c0e18abb056e0caa037c0630b2e01ba1d7c599064e2dda1bac0190a8e165c13d854f094a01b40a780570b320bdc1ba89e913da13f44f783951a350dd61ba809f1a1d0dd65aa8251192600fc04485db0cea186c300406f872a02d468c837680db1664036806f191a32bc5ac406f803201b40508c93029e015c0378375048a099412d8b7716922da424e80a703c633421bac06f04f6165c0318599170102863688b7e80df01b413d80191926053c02b803f16ce2d145ac82570142338c66d806e814300645b38b4504ae01b45ac825f19d101be2fd82570b320cac15b81e509fd01b613d80630032324c0a78057007e16842cb8375013209141b9837706f200ac00b833900de323412e8b5b16ae00cc0538aeb011201942ea823f0d1e173c2e2862300da013c1a980a103b612140da406f84f6018c2cb837501320ddc01582450b32132412d821700de0eb61b48d2280df086c00c85470b2e09ec2a784a500c60dcc204840d1926053c02b803f0b32154404485d50d1e17142f2836900de27b44f484fd13de0eb44f0843f07ce275a037c057007e02242ea868f0b9e165c031837306f2163c08c82f505e201bc2e48ae915662bb424e81e3075d179601f8b5516ea2e0c0f18cc0899300645b384c9013e2baa1bac27b00c60064649814f00ae00fc2cb8ce306ea01246468b5d19b202241ca8b5b0bca0dda671c0630b2e166404e809f15d6086400e839501350dd600c831b19d6165c13d80631926053c02b803f0b3202242ea868f0b9e0dd42648b81843200ac57ac39506ed1bfe017806c899300646498057029e0c6c675803f0112176434186290a8e153c2528409081a163c2cc8b5d15722d1424e89e905ea0bc41a1c03f1a420d6c1a18d0086eb018c02b85970b322d9c10a8219043600ac0be837516860de41c0803100da2bea13dc40f0032324c0a7805704f613245af8af516f209a412f86ff19c52bd6207827b15ea09746894af5881e13245af82f7169e0ae418d85530a8e1664165898e899309ec12280910032103c649814f00ae00fc132858d04b62de45a78b6d014e02242ed86750c361324300c2b9063d132600c8c9300ae053c13d8245007e103c12d8b6d014e02442c68b4f03c62e4c1328b79157e1024206858f05ea0bc402c83af8112176434185fb193a07040bc82c3188109ee00c840f172610242068c93029e015c01f860116be094c13d83af16f21bfc04485d70bb2176c34886830cea17fc2fd861b1976132237fc0a71a390ebe5af859905ee1c0437f809b016a33b213dc019081e2e4c3008b5f04a6324c0a78057007e1664047827b0112029c04f8b6d15ea32dc5bc82f7170214a40f9828b112e08dc0f58b3e84f700642078b930c022d7c12985990bb21a0c2fd827b16f20cac15b83af19762d3a13dc2f704f6344e1968b6c84f72e04047852904f52e065c9854f0a8e16645c046018032103c5c98c93029e015c30080a7013e2db465f8af499c72d3c5b685f983c617e25c0c4a500b227a2264c2530b322d3c2648b7906560adc1d744c9969e05d41298abf029e015c2c782f703fa080418f83110992338a300c03f0b2e1664030858d04322d3c0be82571a250ebe01f81e5193109ee0f9828e8033015c01f80191a3e34a42de8b63170200cc1b48af9013e0ebc122826104d62dc45a9822102ea078c0fe804f04f618021d7c063073a165c1bb801f075e142a694cd1f00ae00fc5c88d17048a0984135826d04ce2dc45a98b7d16c6029c0ba81e3029a2e2c1cc85970716349e28d8c9c9a4300fc1ab4ce7807e165c2cc858d04322d4c0be825519ce2d0228dc4930a36141a68fcd1704ce09ac130824501320244207814f0032015c2cb8d2106e60da41bb833919d2348c1d4803f0b2e141c2498d25169a2dac0f18d1e9a4b00fc1c78cdb18a5348e053809f15d9314e01f8c5299d3053c02b803f15d62d5c5ae8b45013e00bc1c781e319d13486133826b04c2091404c803f16be2db45a781e30a36347e0ba85970b32141c24981bf0bf61a0c4f7860104ee07f268dc5971a35347665b8b6c9a37018c1bb801f075d345e1cc8cf98b2e12622dac5970b32018410c801d0b6933b65b680b306622cba1d7c59700c60ebc1b945b58b42165c2cc8061042a086404d817d1a2d) (q (ReplayFast.packedGroup 6 0xd8c006801900ae00fc00f80a1072209640e086290d0617640448145189a32dc59541c18722113c1ec803f03820ce419f826f00b20d6a137c59704c3018c1bb4259848a094c12b8ceb168a018405a8251900a026a0e0c391038108de1268257168d003600c800d014a08dc00c800d014a027c12c805d014e333c08e82f7013a0d8c130836904a10986024825d013509666268ae284a3153c2a385970b32007c2528c4d165e2cc459184cb04f504766268b2502f22b8a006c00d00c6165c12c8018801b0064006806d071209bc00f85ba80db0e2c2dd8c4d1a2e2cbc1308cee801b01b4006811d19ee2e1208ec00d003204745c682510583165c1d6425180320474226806d04a2015c0a68597169a05d45c682c106820ec42834341807e124c64e81e316d50b06130811d0d0e2e3208ec39f17190036036825100ae053401f80890bb21a0c31485d70d220bdc00c843d0b1e0b0467b8abf06c6113c1ec83550bfe179c02b800b001a0d0408e81fd08420c646214363872e0062160c0190b2e0d8c1608b93073e0eb613585e086c70d8c036825100ae053401f80890bb21a0c2fd82c1169e2db40f182b919310d8e00c859705822e4c1cf8cac858301b41288057029a00fc04485d90d0618a42eb86910bfe179c00c8363058101b600c806d0517018c2cb825987361134054c3a706e501b600c80a90b760a2c12c814d0032015c01f80890bb21a0c314806d191a2d7c5ae8375867e0b061cb81c1807e0eb2036c28b04b2053400c837500da070400c826f96d60cc411bcc4d16590706030825900ae053401f80890bb21a0c2fd86290baa1a3c2e285970b3209bc5a7805916da078c0df81c102de003400182b7058208641ae804b160a02541ec823684df015c01f80890bb21a0c314833f04de2d1c1af8099075b113c1ec835486bf01842ea868f0b8a00fc2cb8599043205f4599803103d2013a137c33f007e02242ec86830c520d7a036c06100ae00fc04485970b32096c6408179042a086410d816f00da2e142eb86910b6e175434785cf00ae00fc59e8af3006209ba036c057007e02242eb86910b6e175434785cf075a00c41d78b4f15d20cfc03643af807e12740ef8c9c875b175c34885b70baa1a3c2e78057007e2cfc573833f005e01b6036806886eb096402b814d007e02242ec86830c522d7c5a28b5d007e0cfc1afc49d06ba0f641cb844e851700640548b930b762d9c030858d16aa0c6c675814d00ae00fc04485d50bb21a3c34185c50c5208045ba81e3171a0cfc030803f0b2e16641aa804f07b200bc018844f15f62d0c04c8c968403176434185fb0baa1a3c2e28b6700c216345aa831b19d600fc2cb859919ba096c0ef817119be08640de80ff003a009c15b82c101ea2c22054c14d00ae00fc2cb839f01523234135850b16ba0d0c10086290d061764044824b1a1902a6054825505160d0e0bb8d1516b905de1c5817684ab092c12a8b46851702a41cf814d00ae00fc2cb80890bb21a0c31485fb04022d7414582670a1d0a2e01f85970b322d345ae8b6b00c2099c10c81e302de06fa100c39f089e0f6401f86cd02ef34545af40a9873e007e2cb8cac8033153c2a385990032007c5cb80a9171605dc1a182f316fa080408d8cb716e232ec01a894516a6129424e889284032e5c10082530722015c01f8175196e12741458c9c85e70d0c02b814d05ee0bca1a1c09f1a210bce5cb82530b2e2e2c1c88063007e02242ea868f0b9e0bcc5b88369072a051c57c42f3972e2e2c1c88253007e02242ea868f0b8a176434186290bf60c7c5cb825317160e4401f854f0a8e16645a984a502ea12740e186f906ae0d6c15b82c1000a0f64583804d046f03fc07d41778032007c5cb80a917160e44031805716c616345a98257093a0bcc0bb8b7d029a08da179c01f16c602a40538ce304b62dc211bc0630b1a2d4c5c5823719a20a2e0f18b70846f018c12d8ce68153006400f8b97172202a404e80a7013e2dc457c8cb716fa05e45b184cb05ee0bcc12e85970b3207cc2948895051607ac11b8b4085e72d4c5cb854f0a8e165c2cc8b8b094a09ee24e89e682f3096c65f40a98032007c5cb8b9101522df40bb8b63099605e4100ccbb16a505e600c801f0b2e32dc5b8803503c623320bbc599198502a600c801f172e02a46468cf716c502a600c801f172e0e3402b814d007e096404485d70d2217fc5a980a916c6132c17b8175040102a600f8b5300322e5c1c68057029a00fc12c808908161044560827b16e2078c5c5838d00ae053412c80890bb21a0c2fd86290a9e151c2c7833f093a129464e835d038202a40bb81790af233ea13dc0610bae1a442db85d50d1e173c00f8057007e165c2cc825b197e085410c8af9043605bc017826f8dfe01a41af806d822e003a00fc01904f601b400f82f304de027c65d8cf484df01b400c827b003e0bcc050825300c6324c0a78057007e165c04485d50d1e173c1a18cbb16d209bc67a41478442051a1a1c27b003e0c7e12e806e85e7053c02b82f7068609741d680630b2e0d0c04c8377067200ac12e825103f2324c01f85a10b32022417985d90bb6177434186750cae18a430d8677063e0da411f88f506ea1404690827716d50dd62cc82b70b2e27b4024849309fa07544f784bf05b227c21a1c0490b2e018c1ca837305f3) (ReplayFast.packedGroup 6 0x2dc2026c00100b20134649811f02420e44100412181422e5c62683311661047e66b8b74809b00040268b5d071e05dc1458b62809b16f41a1400396ae099c2da400180b200140008003009a00d40f688b6809b31fc001c00502420bc4090811f009a015c01f800100b2000c6468cf30112175c348862f0baa1a3c2e780050b2e04b4050849916f2018c1b48395028e2bc2096c15f024300040018c8d065a2d6208fc003001309ac2cb83990bc1000e08f8b77023e2d34026800919d600040f18057007e02242ea868f0b8a000a08fc04d00ae00fc0048ceb0112176434185fb0002047c09082f7169202840f1849d00fd048600283ac823f0014004804d00ae00fc67580890bb619d432a85d90d0618a4000811f16aa2d1409081c10821048604c835e823f00240268ceb0a8e153c25280050032016402b803f0112175434785c50bc90026004804d829a051412c839e8013013402c82470002001402b803f0b3202242eb86910bce17fc0de8b4905ee1bdc090811f001204b40fe821b04420874574862d166506f62ec86830bf60e6401f859703c602de28d807e809b00041cc8d1506822d640a682f4800301640028001009a01ae5b58cbb168e00d45ba854f0a8e16842cb8599093a129453c89db1166077c03581f9099607ec5b6891906d208fa035cb5704ca2ce2026cc7f000301645b5805916d20534026800500163234000404d80b22dac02c8b69029a3454000c00116ad000e027800300ae00fc04485d90d0617ec00281e3037a0adc670400b8a8e153c2528b4700322dd2000c057007e016412380890bb21a0c31485d70d22179c2ea868f0b8a07e4002859919421bd409080b70016000405c8355009a01ac58042f580ae00fc04485d90d0617ec2eb86910bce175434785c5000a2d145ac81e3009e00040018121063a06f2051cd0916d10166002805900920974051838905e9080610a8b8a8147016412e8201029a028c65b8c4d073d080602c825d0b320c9c1008059191a001417942f5816a126a179cb5d05e334245bb420180b20974658805904ba32340028057007e0bc400f8d050112175c348862f05ea0c7c02b803f00b23234178801f1a0a0802178c059191a015c01f82f10732341404482f3072e2df2179c5d70d2218bc1cc8059191a0e5c17942f180b20974646800500ae00fc1cc8d050112175c348862f05e20bd65ac80a100de12645bc42f180ae00fc100c089000a166468385db0cea19542eb86910c5e016412e8c8d000a015c2c785970b32080455c844500de277c540844307c20f7c5af82f505e2131c19f8365084a31021bac3ed089d0c7e2ec86830c52175c348862f0bce0164646800500ae00fc179844f07b20c7c1aa83750016342a179c00500ae2e5c5b182f309322e4224dc7250135126619f8cfc875b16644ef43758bb21a0c3148c8d06ea2d7a1cfc14d029e2df2126c25d0b2e128c659415f800a342202cccb700b1046e2df808880b3001402c815f0712046a0afc059000a057c5be83970235057e02c8005029e057c08dc01f16ee028408d8b4882bf01645a48057007e0e541cc8b7916ee33ac050833f093a329a02cc00500b20e240af801f042b0e2422685970b7602a603180a882bf0e240af8c93172e0e4410a415f8712007a02cc14d00ae00fc1268397003e33ac04485d90d0618a402c81c1169a09341cb814d00ae00fc00f8ceb01121764341862900b207042ea868f0be217142268451189a2cb45c4810b02be337c096812f167a177c5794059889e0f6401f8059171909360028599049a0e7c05a89df0e461c9404d82f719910e7e0a68057007e093400f8ceb011200142a78547094a085400c839e849b0e64675824d029a015c01f80890bb619d432a80050a9e151c25283ad08232d4c22283dd16a10eb60028019029a015c01f8089073f00142cc8d070401046e2a7854702350d8e31386910c5d0d6e0318372858f02c404d42158a9e151c2cb8599171a129453e89df15021c8c27e82f7150a2d7412d821484a700fc04485d50d1e17140278003193908562cb859900c20854142809a849b026404980050a9e151c2cb8599169a2e3425289df150229f417b84fd16ba2a14640821505062cf40ef88b680b30d541ad8339067e09bc02c8b928237129400cc49d14f90036578817916b1001600c800d000a02940538259196e333a002c0050032046c6268ccd16d5046e65b811a846f31fc050411b800a00345bb400580320d8c22783d9001a015c01f825302360b040508cbb07222da45bd8259049a051408580890baa176434786830b8a18a4026800506a9046e1298363001a006402b803f0a9e151c2cc82c7014212941c881c1046e18a434185d90112051408d8ccf04b200d46268b23093a078c44942c786c60d04163838b00321134006859719f2024413680a916f10d062cb824509310b1e129801906c6113c1ec8057007e0b1c04485d50bb21a3c34185c50c520d5419c8005067e09bc0278b6d03c62d3a163c00d0032051467c826d04b33134595425380320d8c227800d00ae00fc2a385990aa2096418f825d189a0d0405085bb075a094c051808908220e7c5bc40a3822a16640a280a316560b1c1954411867e0f6401f85d90d06332a1d6cc8d089e151c2cc855116b20e7e19582c707d90d0612e868684b3)))) (q (q (ReplayFast.packedGroup 6 0x11c07d40f7808e03f203cc05d00f101de02e807681db011c07c40c7808e03da05bc567092102a62b483d68147165c26f40a18b2e138a04ec59709b5025e2b582b481131664180408780be031a042c05f0249020e02f8128810315ac630407f809230ba037c00115b101b60008ad680d70004568405980022b2202bc001158d014e0008ac2809f0004567404d88fe00b201ac5b30b55007e33f8606803b044400cc0470da500160a582bd01d9000e30b80050c6600140018c8d049a33fa002c001159e001400c400b82f606d2002c00115a600140018c8d00022b6c67b8aca8007000c0058632800700040018ace80330cb4006c0011599000e0058d13001600341968c4d00050036196800b164d000e0018b7080171664005859700c2096c10c801d001a02d41cb809a801b00142a3854f094a00045648adb15a22adc00c400b800e001467f80010a9e151c2cb859915922b3c5698adb05ee132c252827b15a1001e0008aca8007103c05440018b32000c65780030b2e166400680631946000c0008599000e330c5884007800e00045898b0f03c62c64005808701020214001803f003e1b4424a8cc700fd003630b80030b32330c001859918fa0162005c003001a32ec005400d8006013465b806a8017002c03185970b3200d4095802906ee026400640358016001c0018001007e153c2a38b0f16322c4c0f1824900da1b4401a84a50722127467886c50ba1002e0018599195e000c2a9854700160134305806b059e334a026c0a700060004581400b8006154c2a3859900160914195804d0c160b3a026c00300022c3c1248b02803f166463e80028017185c005400d8b320c9c001400b800e000c18d800116262c6c587800b071a08da005c1e300022c6c02d8003007e166404485d10bb20164588868304da17ec24b832a800f32dc001c0010b32003402b800100a6001c0248c8d00de002c00f814900060e6c22680830c16118c585401f8b2e018c0008599003e2c64095802915e9007e0318599003e0d9c000803f16262bf46628b21014e0e4404485d90d0618a41ca826f06720d541ec83e3089e2c7a00fc001007e182c5898cc51642029c1c880890baa176434786830b8a18a41ca826f00520ce458b80330a41002e1ce82c0800f014c02b8001007e001c040808700060e6c227826f01060f6419c860b162e2c4c58c8b0f0066078c005804e800f014c03180010b32007c02b80530b2e018c2cc8007025600a40268376800f09540368001007e2c845898b0f092a0e4405381e304a6331c00381be80db165c000803f073a16f4137802919122c5c5898b0f162200cc05381e3009e171434785f7016d014e0368053012e323430b8058812f015c0298ceb0c2e16ec0008b2116362c3c04b8149000631345854097893a016c0008b1303c6029c01f82b90235014e036861700a5020e00085470aa20dd4001406b814a029c09b8d2280a701ac0008b1b05820cfc1c5805700022c4c0538b0f03c6020c58e844f07b2000401f83550c4a1a3c2e28c4d00a6042c585408380022c3c0f18cf904ce2c440ba838b00b6092c053803f0b2e000c693406b80ae1664049836700d501be1238cf316ad01ae0008c8480af00042cc800d000a015c646825d0c2e01aa02bc05700db185c0008b1880af00146758057000200fc2cb859900de113c1ec806d00c60dcc1bb8379005600a419c8c89162e2c84587849500660e441ae86250c4e18ac34786910cae188c2db85fd06a60d4457f8001067a11bc55a803f0b1e3314588817500fe16e400781df05860afc1de8caa80df151c002854f094a33ac02b8001007e165c001806d00c60ddc014833919122c8424a839106ae1ccc31486830bb2022404f836915b901b600280570c2e151c2a784a500022c845878059016a1274030825b0e62026a02cc00119fd015e02c8099012e0014646806b0c161664049812b004e154c2a3805680d7000419e8b2100de2b1202cc001072e024c2cc801f013201bc0008003000a33ac049859906ce0e2404c809300020cf42cb859916422c3c58d8ac500b632040bc8219161a2b740b7809f075d015e0f982cd157901362cc809306cd00360068b14803f0d9c58c400d80be0d9a005c355001332e42e240058732007a001c15102a62c1c3058b1e80030014000809d014e000c0048d2300ba01ac136839904a1002665b80038002029c00280090146015c002800101060024001800d0142002c12e8b7700de2de424c86310d0618a40528259067e2df401f835507ba2dea006c15f0011002e00480050002027c001812115e202841b48b7909962d24050854f0a8e165c2528b77093a29e2004c001014e002400180051a4601745ab858d00162daa004c0050002027c052811d001a048464682f316c61cdc52b83dd16c1000e1cc801f0002029c0028b6919c20e6400f8001014e000c5b482f70b32001404e8d2300ba1bd404d826b189d000600280590002002402686d1197600d408f821f03c622da026cc7f001300142cc804d1a0e00040048c93042a2df2004c00900da2ddc090c0050153313c670406d8242013400083890b2e0e2c1c7806d16fa2de4054844c80db00041c7838b00b2001417b812d051601b2096c1f90b4216645c88369047e2be411088ea824301645b5800100b20e2c1c78b6d0516) (q (ReplayFast.packedGroup 6 0xd42002c1e50009184618686108c1313ac30445bb883a16ea2f8c2eb0be1179e2b485e683bf00c40ef42c784be0b1a264c4230991012e04f804a8c830a74044463f8b5e123a088c263022108a613b8c37045118d615182ca8c67065c1254631832a1332317c25d024104a60bd81288c5b156416741ef853a03f20bac1ef0c91010e0ba80428c5300f407444cf860e133a313c34d09fd189617088148c4715d42b88aa88c431e7421087448c3f0c14117830080d3291c1a68a16805f00bc034461b84a218662ec85148c2f247c1a689028c2b05f40da46118842196a305c47d0059051e0c1814680d3027c034803e814b0424052803e87370e6c226450989d211fc1b6809c8a0f141c04c85088c13082c11e460787ea0fe41fd8a388c0b0c3c14a8c40837f12740df4601883a0eec12a44e389c611722ffc41d0a8117f62aa854907d917ee2b58c468bf311b412645f7877209522fac107173113d616782a3064d0a1e1178286892313d40d78491012d095e2aa8559031906fe12b81be8be71d3c1708740868f061409b424f868e156a021c24f008517c617382df1105140628083a485ef05440e982f68bdf011c0638021013517b602481250046026a2f4c56f0b11179e1e085e58b0a156a2f0c6790a310df62c283e686571094195837c8bbb13f423882f68bb713dc03a823e8bb308dc33d45d780ba018427a81af048117562bb847118811746236855f1881116627184588b9f18ec26445c983b20952272c0fb014213942864259823209622e2c58107d916fe2df819303321b0a2dfc6bb032a1b8a2dec46f049516ee1ff854187760afa1bac05d0042004402f83748a7f0174030805f17622f441108bd286bf00bc01f43238b42150429f8701004203dc04883230e76024c048808b00c6018424785a50b5e16b4226816b06be028c2dd86b702321c922ddc06300c2017c5ea8bd717b22f6c5e78bdd08aa132c39345b982a2170c28945b782a2074412645b583a60bea2d0c701063a1bca1efc3df05f5062e2ca830b031516760d282408a830b64379412f97b22f9c0978bbe8a7f008407a85410a7d163e00e81428a83034c2a0458d80ba017c21981610285150616c82e10da914fe00e802101ea03dc02e805f0286034c2d3848f0dde0b4c37543e187c21a62293c63b04a9148e2ae85890d0a148633181530a6a092a15ac263030604920ffc3c10151062e0fd869303fe0ad20c4c1890316156a1b1c6390cb2116202dc36300b5146e05a83b483bf077c0b8819a8a1f00a426e8c2701c9140602383e889ff11bc17940698ba601a2271c1fd02bd138603082650135137e274812c89bb11ec2c1855a8523023c046850a85130a44046828889a3134426dc307061e251a268c57f0a9a034c04b83070626205c18887f5034a0b543f144cf8626209215dc2bb17911336236824a89930ee41f882be898f10bc05444bf84ca0ca224dc0af076912662d685aa892f05442e18518892b02bc03d44918aae02da247c57d18d912362d78c6c89170a74182448988ce198c126853b04a9111614d84148887161416642fd82a2074c17e44178d0a162220ac58501e20b32209c20b0609104615f81d90d1a16221f7c65908ad0f8e100816e87c331ac15f43df83821a4a1ebc3fd057d0f562a085aa873f10741cf43d3841604b21e8c9c50b110f3e1058088877b05f408d43af8a8619c21d6c46f05f90e7e1dd828a81570174055809a872f11e404e40838186020a1c6c4f7070d0e2605e813501050d5e2738356809b1204026437784be0a321bac0e7086e050a1b9c29b012d0dc605a8b3486d713a407d4369886a16aa1b3c32706520d96151830486bf1434285847901f50d761e08c7a83870cec0e14359817603da1abc47301f50d5629385230b550d4e62c81b486a303340cf802c8687085c0b7434189d216aa19ec4eb047d059e0598166866309b4194432b83ae057a168c0c70b0a0b2a164c2c90a9a0b4218fcc9505e10c0e06b83ee860316646324055816205aa025c0550dfd00060008ab6807f00fc0254051807e014217ec59109a10bee2c884ce85ef164426642f58b26104a179c55f09190116022835885e301141ab406980aa01a20e1c04506a9010e02181c2837f010c0df42b18ac60ac2161c56107a90b062b083d2857f15841e8405b80b60daa15ac59505f50a2e2c9841684f7164c20a426f8b2630c212cc59505f909562b083ce84a70c4461542518abe123a126c55f0911092e2af848a848f1a2433642458d12190211bc6890cc9054e34b8152843f1a5c30242198d2e17a210bc6210c3d085631086188427188430842118c421822100c6210bdd07f632f865c83c7197c32741d98cbe18fa0ebc65f0c69075632f85ec83a719fc33941d18cfe199a05cc6a101710706350866e837b195c2fa41878cea19120bcc6750c29003e348800e82ef1a442f9416f8d3e16720afc69d0b39054e34a859c82a31a6c2ce40b98d0214fa007c5b7001d010605c8041193505360248abc8297164c59d41498afa061a0a3c06118cd0516031837080fb017403e407b80ba01ea09bc04903a104b62cb84dc825701240ec412980920752092c04903a5048602481d6823f018410c411d80c2084208dc061042504460308c3e8217018410b40fd8b320c0a07dc59709c103d602380f481f3) (ReplayFast.packedGroup 6 0x2c7e2548aa8956b0984529411b82fa046a4f9cab513e509be1dd826e94530e7c50f8361155d27d61dd8c3293e727d4212841b13e527d64fa841f1451149e2988526960f16445834b1d861e0c4446f487185b20ba44384b1b8ae615bc4d14b19884610745384b1785ba1d8a58ac3b90a4d18de20e86369627106c5184b118ae615bc4e148d58622235249fc78305ae24fa130c4b904c12c364b8843f12d5098621b81ff04c12bd618888e084c3038406a803504c22bd23bfc2eb0efd2bd64c68af5162225ea57ac64512f62634586855d15e92c4620183f70ef500d625b8034961b109420d894c86eb022c0b68374960b048c57649af82da050a31cc2e105a60b7c3c745b98b26164453f44ed85c2115e16982dd111d102e31c83868237096c08d44078d26191c619426184c2112c1f7c3c1086e02a2130c40705c210dc1308ae707de07fc52b80d50f7a0fe454085910ac6247418a89ae87df158c21b83ef01520f0406a840b08ae0c5448983f90ee9115e05483c1076e115c25c8a6c88af10fc1fc8c450f31102e53383f90fad0fbe21b840b062a24bc47e81ff06c20fbc489440b8816164c2b1843702be07f422b85930ac610dc27681ff12262c1453544ed8b261a4c323843f185a11641b0815d01aa1e6222bc1ff14ce10fc22b440b8b26158c21b859908160c3c50f8aaf0d260d843238c2d03fe29b2130c26109d90fbe21f83ef185913b621b84f3070e02a42aa855902720c0405b44079522248c18a859114e609842b184370b320b8454b840b152a101c5738a1102a20d840e98b0c880f166421b840b152a2a442c884f3070e129c2838a8d027213f4203440b89da1262204c2d31361101e2dc8407185210245ef4407880e102c5f04b0f8ace13cc56140358ace166427984390069098613089ee961b17742538a8c8c6b0a8c31a4b0b85a626ea584c2df01aa1f22583c59315012b8e2b18ae30d312c1613b849696070a8c2bf863495cb09dc28a46b780ce2b92325c3c10d6d0916122864a8bd717ac100860d02de14e629c82b08cb7109c32d4a05884a106c5024b018332065c4354aff8a7a0ac231ac63501110a5614a89ca95fb00e4056807695f72bec538842110a92bee20d8427109921de174887695670a8c55980bd06092be618888d895eb23844bd878515e70c444d74af192e2106c4bd4aed860a03f4132811a95d702641944ae995d2203c210896c95d3106c213880c95cf2b9c20d842514192b9e508841f14e521a60cc886887a315741e84ae38c1a0ac250cc56f14312b76151832101112b6e56d8839084a215256dc42d084e283a56bcad714222b66216885695af1094213883a95a72b4c4a7842d101d2b4e2128427101127e6516841f13f12b462b18a41126e242a567ca33083e27f241fc5650b320a8c2bf855a907b20f420d8421107d20f6514842710792b36169899e8b9317243344acb87762b261dc8a548fe30c4c18887f0928b10ac4a24ac7883a10a4502467f883a10a44a646498cfe1922562c34d0a4d2b0e2cc8c46958310742148a0c957f0bac3c24abd822a07e41824abb869a122249bc315126d2ae6188815e956f1074211896c956b10742148423140526d61fe89b495670a8c50bc085060927be1ca835a93b716444ed43ad83f20eb24f5c1510d32074430682b10a7a092a161c2c30cd1279e0cb886e93b710a40eb49c585be1ea24d7c15d09c526162c182ce8a4f158429349458846215a31ac1470c6924f601d807c86ff0b844b041d7869a15840af86990cb2075c11b837f0446189a127c345049d24de0cc88748b6f11bc2c885b692330d3412648358332189a115cc37045520ce41a89191066109441f4919884e10b44fa48358852108c215883491d700ec03c4893908e10b44fd46cd85c21b32340c68105c2224a465c2e1130d22f6057807885870764161465f85c2197a44dc2dd113521ce17488728c1f183c10981d902de14dc160463b8c760b0a459c5990546137244ac2e91109224e16e88bc9107220c16a893e90ff063c43ac59108de209662d824a85ef164423782f684c310d41ca80a907860982403c5990b5520164f5885d023229fa3cecc2701511e6e17587d68e8315cc4d74639872a09821f7c63907dd1cde17488748e670b744694731802a009c0734727802e06da380c2df0fb91bfe54d84b30df30b7446146f58aca16bc2d546ef8c8e0c3c34946d5878e00b2369c0f107d11b4608a839e8d9b0b6449b46c585b224e21aac43906a90f5e342846707ad195618786548d6f15f41f3449f83ba127a350c1d90cd119c618786708d3f0c4c4084697861e1a5a34ec5550a920f9a34dc0c301091a5e18988128ce719cc4c343af875e177234ac3e302651a460ec82c08d1f11b42db42fd88e20bf2346c0b5051d1a2616e82d311211a1e1e4855a8c6f0eec1cf863704a91a0e05d82ce8d0321ec17489788cff0b7417088ca8933159424c46498c92261233bc35902250d0e1878343066d173e2b085ce8ceb16242b8896a8ce70b84557467186262052337c55d0ac2257a17ec59105f919b60ad84e2875f0ebc2f446678a5a054a332c18304c6047a32fc2d9127919761fb879a8cb7056c09846598b2211bc17e450b84ce142a32bc3fd07e225a232ac313060e201a327c2d912811926174887e8c8b16444c343518352))) (q (ReplayFast.packedGroup 6 0x249a108c211097a084a130c30f15e9075e1b081d6842f031c16781f1001508460398b07042e0aac108855f160e098447e892f11c20d84187832b069a0fbc48542618836157c583892a8423157c10888fd125e244c13088e08423106c2af8277062205bc34982110c8e0d8c1a1898714ce06640a58c3b05a604540fc8365138d0d0e13b841b0abe0c44349864706c230b44ed896b144e035416987b302ba0d0a1b1c953140206640a5825305a604540fc836513310aae039821715ce24741b1897084c30efc21f830f1889085e03980e113e60384069829d0abe2c1c155826111fa24bc3ba821712150986188815302de1874108826102ba1e643eb87b50f510aae069891d0f7a0574155421787fe0eb2039c0350b3210e45988073154601cc01a8b07042e0fe406a863d153e249c4be85630a2e13f437f43f9842e01cc01a87cf05be25f210bc073006a2c1c06980e10c7a085c5208a9f01a608a62b089270f9e27d40ec85ba842f18f448b87b714560c440ae8561042d01ce2cc8439166201cc109c55f150a24cc556841b13ea076410989371315084e06980e10fb616ec52840738abe00d40398b070452034c109892f123a2384237841b061e05440e8863307cb130c437421381aa034c2af8b07062209dc1f2841b02a605bc34986790422084c32383f908b2066412982d303f215e408a826f073e10f430086d3138d1806188855f02de084412984cb0a2d15e61828293056111662af898710ea14540ca84fd110a12cc4c143f992c22b4452643e592e228cc21183628453157c0398b0707ca106c11483f90eea2384187869918d60d742dd890a87f308a403983e50836157c58383110d3231ac1ae83f90b761f5c49b878487f327144b0422988720f9458380e104521dd426182e710dd08a614e841b0abe0c440a9816f0d261874108864704c205540ae87a907760fe41378115060a050c0fc806580ca08a21fcc55f0d3231ac22a82be87cb157c583891d0f7a057415582df12e10aae18880e11466108c10bc15302de1874108826080e701cc08a859908722cc4583803505562a8c4938a6114ee0c440a5841b0c9a19440f1801f042e057c2b1897d01a609840ae87ce85570aac069855f00e6045458383e512262474470841b0dde052a1f2c0d30c0a0c442af8b070d26191c1f28971029625aa1f2c55f06c6052c49b8a6686c7157c49b8a80855701cc2af81150b3210e45988b0706c615e422c830f0556106c59042ab960e1a4c32382d307ca09dc155834386860c6c16f8b030f210d8e489891d0eea0fe420d814b087e05741b145798abe166421c8b31062215e4211841b01c228ca2bcc15102a61a4c00f861d0c8e0f9413082ab82ba1ef40a587b284c309dc19b826105550f96542814b14d50aae300825280e70aac039803501a615944be82d315e22702155c55f00e6034c58382ab061e0f9418d8b0301fa0a4c2bc819915c61816211841b01aa28ca2bcc55f160e2394489891d077e15e420d860508de24ba1f2c59908722cc42b283e515e30a8c2bf80d515711cc616e886e87cb0c3c58382d30abe26cc4e488e5083609dc0cc81510686007c0aa822d00ca050a155c98711c225ac57889f503b20354264896080e70f942ac854d053a0aac21c8c7b01ce005c0398731081511663c2896b07f21162590c2df0f7911662af8b0d15ea1e14578845887cb2c84180808118f60f92598c4ef09312cbe23782fa96432bb4013854b060a051c25f8957818e0b3a335c66b0b791cc62d28c6c8cd708443354229862208a231ec423083628aa31bc4230836255a2dac15108de16d21f2c73115d9091612283e487430c4448b42f987420be21e5c02b079518060c78080875b0d841a686010c6e18f408a81d3075a0c1258ac8a505ce1e82587c34d16292bce2bc8c40957316645768305004e00ac1e58188956b157c43a4a29869a1804350825093eb164455c49b183b20f4429882be91130f1c62447b5853a0c443498647156a27d21d7c9b105ae1ed214ac2d71111098618d81f90c8100d625b8af304c227cc1d78a290b0e00d42ae8a3b12462a4414e8b0706221a4c3238ab505290ebe25b83af15e72c3c51485870b650ebe5148587006a09844f983af160e293449783fd0aba2bcc06987d6875f12dc13089f31452161c01a8b07075e28cc48e83fd0aba2bcc59043af84c227cc5148587006a2c1c1d7890b14a21574495c2770622125a1d7c3fd0776157459783af165a23f21d7c3fd0aba0d841d780d309521f54579892a965f0eec4998b2d86220f82595c1d9057d28a651484b9150d145e13b85170cf20c440a94a29945212e454b4a2994522c3c25c84b70b6528a620d8b0704c212e401a893514a60a7418885610d26191c55a8a28964f09d428a4b2581a61f22591c3c70ab52ad608a8ab49643034c3de4b1f853a2ad61808080951b191c13d445982ba116246fc2d3136512fe18284bf01f919be27e8a8c8bab0b7445f4295942227d45394035852a25c413082950baa00d4322866f13e6237c18881510b8612dc60e89888bab0a54130897b12c20ff41308035052a19bc4b0864513e62bd417ec15f03b2150214ac03505c22a1c187826113e616e455a8aaf0776158c17e82950ba90bf62dc815f03c628a408a82a3060a07e450f836105fa2c7a2eac9cb0baa) (q (ReplayFast.packedGroup 6 0xd421981ff0556113c0a3826f0abe2c744c684f90ad200d421980d501be0e7c1fc8115024602a21fcc433092a050a1cfc59908c200d20a3c26f01aa00d4219826f08d2051c09c839f0d8a31ea0a3c2a307f20c140a380c70ce51b161e1840a873f16941cf4673859e152c63d465f826a12fa234c26f055611a4227c0350b5e0cac01a85af18ee00d4219826f03fe00d42d784330b321bd427c84bf073f113c1cf4123955e0edc16f87bb02461e5a327c5f10f0518e604683288b7724a40cc898088d303542dd439f886604d4234432b8a9a31b2155c0e104df0aac195829d054609bc32f4343883a10a44c9426f873e0cac151829d05560b844708343083a09ba1a1c59106850e7e155832b053a0a8c366432b960e0aac195837f11960e7c17088e0873f0b841a1841d12e10d0e188855f136227d2195c2ab06860e7c19543ad86c6025a1cfc41d01a61162195c32b01a61e6a195c32b01a60e7a17ec2d9134d0aae15582fd0759189e1a68a1e875b0a8c14e82d285fb00d42a6848c85570aac1d682fc887b24c40cc898885fb16e42af8a53087a24b453f8311083a0bf221eca53126a157c543841d0776193a1d6c63f00690aae32c82ab0b72294c326843d0c3216e450f83ad0c7224b221ec43d0c4d19be54686928cd70b5c3d4444f8746113a32cc3a7006919462bf848c8c9f2cac4fa464d8c9a107420f89fa8c9b28c42148a0a8c73292c50d831115890aae01a84330b320aac37a462794aa2c3c505461987760efc512432b86220caa203c7bf07f62962032c3f700c901ce0be8c7080cb100c3d6403580e6019401a84070c2f0b844be440781a60bac3e741d785b22702039c06500e600d4552406583ae0194151829d0995075e0eb80d500ca0a8c039863900ca075c06a82a3053a01cc49f41238b22107c203406582460192305c5810ab6181623d860a80cb01cc0328a9682470b84091457987e6297222ac3fb0f91048e032857908aa048c0328a3b12f61004592445588aa01942bcc0e112f5115622a859300ca157c2ee8a3b12460eec596445580ca29ca091c06500e625e407081d680cb181403240eb877e03ac091406580ca03542bc8455157d181617085788c031c044c645bb8c7224fa2bcc07308aa26340eb82df01aa1f7222ac0e100c910f6188891a86c7067c0d4802c80cb075c2ae8073160e084c1b183fd087a098433981530d0a17a4265854105c20eb4470898312a6160c1d4898b08aa01922a0c2e112e1132e170864e887b0d8c109843d01a60ff4583855d0d3231ac2a0845985d61ef222ac31b0c6910f60698311073f0bac3ba436386fe0d0e06982eb0f51075e01a8073154a01cc0eb8a9685a7263416989ca83af01cc49a807303ae2aba180c58518f1075e03983430846075c2af89371319075e0398363151e248414e83430abe16e458c8a7103ae27d40f18081031e0c0408a839f0c020ea45494409869a0b0c3134363868601cc49a80730abe0d8a1d7c3c709b90d8e2118aaf150e27d40ec80d30b761f721a1c07314a50cae2af83ae85eb19ac12940658abe164c211831102a6187413b8065066d09be17086c480cb10e4211855f06221a6463583bb057e055421189f503c60eec22a826f05ea145c08a84cb00ca050a13dc589187a16f20ebca8f14e224840eb8a0e848b10041f987aa83af0c440eb421785d61e1a108c1990421048e122827a80e701cc01a8a89024601cc54841238656085c0918073006a0fbc1b1855f13e60d0c47c86170b6d0d0e2af83630b2227cc0a881d114760d0c0eb8937129d0d0e4b6883514050cae10b807301c227cc14e855f06560eba0ebc59103ad085e1a1807306c6085c46c89150812240c06a82df0edd102623785910abe10740a881d10c66130c4354217868610e4091807303fe0d8c2ee821715690d0e039832b1246166421c8b31152a29cc070829d012e063c2ee855f0b22054400f86930c8e0a74300825303f20c143688a3a86570c44491428b84f218642de412380e6048c1b1832b06860a8c2c8855f14e629745738a11077e1a4c1b0864705150d0e039812306850cae039812306562c244bd43f9804e2c12145c28b157a19621b1c30f15f10d0e4dd82d312f50cae091846f0b22157c039840906560a4c151836307f22c2c1a1440980e6248a195c0730246166421c8b310aca0cac2bf8ab9022a17742af89f503c629cc51d839f0b2225ec54a81990c010cae2af859916620c442c88363087a0fe44fa869303c60704204832b022a1162195c56515720c142bd81f906562cba204c40912d911661cf8601042f06644bd412381c2048c14e80d30abe01cc4f9821706220ebe43f8096842f245447c84591205048e070807302460ebc4914123853a034c2b280350afe2ae404b8123007a085a1d7c07301a610e42cc8b31163e04541d785788bbb177453943af875e177620e8a3a8af30a742c8855f13ea078c54a8097031e180451d839f14e51166486876f07ea0eb221ec9b905a625da1fccab7083a10221b1cacd12b10d0e4b6893b12c62be44ac83bb15e50cae3378a94855712f427c4229832e21a2109c423083628ca108c9e711c101ce01a8b0700e60844502821314ee08a45098a9f055612f455142ab92fa158c34981c106c2177437f422994ee281406980e1153e08a452042138622) (ReplayFast.packedGroup 6 0x156416645f595be2b8434a426384c617d2115c31900ce10b41154a8d8ad616aa542c4fb08e528e61dc834d085209524d7c311135d2106275820b01f51d2e420842b084e28e21c3cb19162628e203bc5a70b4a0e1c05780768b9b155c2a482ca844f13f42388226850f141c286839d01f5096e12d8286837b06f42e64185830a04920c4c189023d00fe053803e8e8b1d143a583fd0e9d2a0604b8951807a03923e5c2eb0f951dde3bb82df05d62542539c401080628d246cc4f105062362538c9e9063a270a534c9c1063a2792533c8e5063a23d23b5c76b0f2117d62fa8ba3020a2f1a2fac10f0be9248e49a892307fa242a52cc79b08851dde3cb82e10eed29560348a9881d300e4074466d862619b24eac9a7063a2752526c15b0c2124ae17086e48db30b8436c46c985c21b6a184c3090dae0c2c3644717884a138a387c2e10dc11bee2ca85910df51c2e38583f307fa1c5a385c70b07ee1c3a38ec2e10d751c46045816a8e1b0ee41f982be8def13cc37b413182be0754098470783f61c1a2cec05d00c21672383c06300ba018402f806717722ecc1b081190df51c1635384010e211bde21a89368d97164c2ca86f6862b0c54383841b0e090c5620f84250e390c2618483150d9517c62c385f08e0724ac386841f0e05276606382cc92e7169c112460380ba01842d2824085f7107c39042f78abe0bda113c22703f60bec3014855812221521b2c06100be0d92336c4270cd91396049809100c60184272485591f20c9a245c06100be122a420c84708462152415c42708462102414c82b13b2109c414482b8842106c415435780c2018c1ab491f848202b403c48d9834a08f22e9c081007a083a025c5d3009522e62b2856b08ad21ee43d8973032a23620c9cb01123e064c45c45018a02026a004c00900a1286e09581f694230b8436e4501888e1402502ca3708061e8a501c3fd08021f02327c64f0f9127ee27584790259083e105820f0369144e27e8512868f0a0412141d384e2074a162c4a5068e0b142ad42f583f60bd21a3c269068d03162b482cf018a179c06342278616089a244c489082d27d601c807c8f3b0a7c04b46878d0e00b23c1c5a902851d461e087478b0a03c41f644e7886e1e7224ac03b09290e463a782d90e850cee53187d307ea291a178c54b0f0506fe133811e82e30e440b8833b037d00fe018803e84c7040c084810d173907a60c4811c807f07a401f4231867e0e2c17841838bbe08c40c641378306098c09b415d82ba056c3a3415789ce215c0ab87c889cf05740ad875088e7139c23949ed8b0212924f3c0f10225277e064802c90ff0a6c43f8874873f157c291852f0a5a2092137c39f04dd13762b584dc8fe306ac1b9449b861a054a0e9c46f03a2074c3f8824a87030e0424d45b58abe16d24edc18f04851a2634482dd05aa25024e2c20d040600d235cc06100ba08ec35c450b82f604da26cc4d90a1511ce239812c8ddb0b8437649b9872205c40df414b8232052a4d8c049008e25162ab8549059d02e62ca8297017120f62668c3d0bd11fc6597818f03f208f21e9c4eb07a5196e189865a8d9b01d4366450f928a20f224ec30f0fe102de27980b6863f00ac28741bf893a0c7c0df49af8abe054a290c55f0a41253e20f8698927f069404b493b834a0202112c05f00ba089249bc05d00c60e1a499c0f30bf924be07982ce8d0f1e6c34340ef81de0b3a496c6a905be1baa352c2eb05c21a923b6c76d181e0cd45f3492b883a10a4382491d8b0a0fb248ac5570a920b32488c1c50319243619382ca86eb03541ba4903878e0d22380c2a3060119ce2c28b228c47188c339427f8482090c13f811e8be317c417087009137226c4a8487f82f60c0226ec29b09b9089e0fd822680a7003443f805291ff16542c889ec91fb164c2ca89de91f3017c030830491e323c451c842513f523c62118429141d22565da8bf304422fba112c08b135d088e21188a8843b08746048bbd04462fd210ec895043a08945dd4895976e08845f8488f88461172444c0d302d9220e18388f490ff32a44788221000d030e06180f490ef099408f45e58ace17942b38687111121d60788301088621c613481248f6b1ed449a486b93e20c744e545e585361792434c2e905d61d92002c10500090b4616882c8906b0ba416c88908c3318645648a3085f7070417d47bb91220c7444b473785c21cda2eecc0f17f60874605421384261772062c2cf018a156a3dacaaf03f627c2343c5850d0d1eb6066802c8f570a7c150802c8f370a943cd46c580920254362479b854e00b2399c2e110ed1b4636882e10e651e5607882c88f07156416546018c021dce1708abe8edf2c442c4476d865a0cbc5f2476b863a1e523a9c2df1109193e3de843f0f6517c632785f1162d1c062f882e90ea51bfe37f82d505ae1d8a37fc78f05ce223a37ac2eb05b20ba43aa46ef88661bd205fc0bf0182156a368c89513191b3621c838c8d131a2444246c5808e0c9c16446738ade299222bc67308ae220a339c2e110e111a65608ace889f293c3ec83f514d10fe616c8790873f0e7c1f984010ed90e7e47f83fb0ed50aae2a580a884df242448883f50ee5051e07a83ec8247051c1708122828f048c155826f006a10cc0ff86590c8a157c33a868504c2054c4a9841f12e1048e01a83b104de))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc200877a8f67238c1f983fb0f51115622a8a5d08061eca22ac3f708a91e062158780940b05844f349df819e00b23d8c3b90f6103be15380ee9363164454f4851905610ac428494f85360c0c04b491d817a0392282c71518f501de1b6807688231004208443188621452281c5030a0a026a0b8cc25182e300c5fd8171183504065d5810117cd17d603385f4838319840e08b2e8c170f0430545fd811a05aa11dc28f047502b611e8241015a0a3a023c0470bf9181e02386068f13011c3c4490f808e2b3a0d3c047034d188e023862286bf011c1af47ad808e243a3d5c0471409116602384588dab011c36a4605808e1812305c0470c151e6e0238a588a03011c28044e7808e139a39cc04713bd0f9602383e48e5b011c3d5471b808e1e6a17cc04705f10d8e0238362804b011c01244e1808e1382163c047058d02ae02380aa8607011c181409b808e026a1d2c047074900b6023802c8e2b011c613451589ee2a3220bc59b069a105c1e5448988520d3424484178a5e14c42e4824c87972aec20b401f803e0744129824b03f211ac096438b89ee01d412041d38b86074c28a433f804e0f2a118c30715e9016e2c88593067e08c41c5805a8de3156c026c04700991bb606483ad808e0eb2363c13502c91b1602380dd0f591ad6296853708211aae1dc83e08adb13f457244f589f62b9204ac593129d012603a84f70485011e39c82d90de2011c02482c9012a13d43558047009218b448e873905d215b436286ed01a6036c04086c70e2a10ac35a46c78d6a0c4c0c787150e361b1c1f981ab0a461cb2376c6ed0e712476023891c8e7326c439c46ab93621aac17587389363012402389b109861bc416a86c6936318b44d8883f0d892bd62af868e83d30c2c186880281f7027407d826703d121ee132818886a30a9c20a401b8052006c1a883728327064c43d4af39976000a578c48b064d2b9e16c88648bfb16141f685fd0aa215643034ae384e609e449847418abe158451f46878ae21d02339ca6b04f222ba303c6730d0d09163038244955b13f4466488b8ae22ab240fc81f137e0ba4445481f85b20b5446044dd89ba0b54174881e89bb1f8416c87ec868b0d1426e4ae187e60ff4455473d85d21cf256fc8cf04ee21b24d6c0bb018d02960f580a4934b16b424749198b26107c347439d90820e741e948938cc613322a2c2e10a89203e2ca89f0841301fc0fb41bb89d61204104812c822304440dd82ca8f1f203c418478988fe120431143698ad20da2108c211110a0654648465b912610ac2148838838725ac1f98960806700cc0e1878f07e61e220e1c3f5080226b2019c78713360fec4d24009838600cc00445eb8ac617ac09943e38cb6109c1f142c388520d34161891882630c4c098491184121204488418d84120632568c3350a31250e2c985951285126e2af849a8b6f157c2db4ac382ee066a496c58507da09a634a82690c590d7e048879b06bd069e0ce81a700590d7e2c28c9f14b1027e04f835e91030bac3bc480f863a20823c0c423101d17ce2f9878105d6204a3c0c2df0be51d863c0876105be22023c0c2dd05ce1e02439c2e110e515161758780831315342a285530ab20622311c0cb01b200b21cac63315850dd60708374824712140914073846601ca029ccbd00a50e061ca838089b30e7426c431f8b0e188a012c025063d09fe278827e8c1f1584307440988521022108c2ad04211a96352892c8dff1bd437f4acf807a31ca566c0bd02760212316c54b0c5904861348120891310941a683fd09112b26212845c947309c428c46a188da28e43508918958700d427b8ac28cdf07340c643e18ac20f8207bc65101ed07fe21781fe8233108408c866e957710a455d47b18ac21ec255fc58107820f9a169c4cb05a52af65548ab109fa2aba487c0d713bd08b618c8067085a30dc11648e3944e10043d948db81f60274133850c816302c40b6477187da02ec0a345e5859a0b3c134818486570cac04b44a788da24621f2c29b0bc9065e1f28abf1216130c1f883ff032e236c25384b90ee1236e25c890e894f21bc0cb84a70972236a253c8e306e62af4253887e91c712e416a88e2832f21bc564819709620ffc56682d511c92b361b9887f0ee92b261f88912832f108c288828910de065c470463389d22b0a0cbc30f055a12140cb863303662cda319c1970ac2054434c81d10c1a2bfc3194ac1879a31021f2c3e5157f114449143e584f20f9255eca0315730dcc06b800a955b0fdc13d4a3987e228e23fac311060e1fd2551c319061a23ca31dc5610c75005600a802701c92a4e04681648937165424d4a91890a1312512c6990a6a093236ac0c10da905262d68148917b0c341f18610807300e445e4a21817a02123dec27704e62342392c02b023a042c13385088e47009c00981b48b6313bc2d88c3488b30a6c04b8443035a03cc01642e38a6214b43d841c98ae215bc2b9856d14ae26cc53e845912e21c8c3de80f105c622dc0e483ec8e471164172897088b31c942b78a7d0ae626cc2b88a570e4615b422c8a0581e2280c0e68373140a0f1c1f64a05807a277a501c29b06011ec621583e08cbb0a6c49f46078c0e1974200840314411e7e5018a048cbb181c52d860707fe2892122c2450f8e1e9c1f887b0848b1974122879e8cbb0ff432e46958a96) (q (ReplayFast.packedGroup 6 0x2f140828ba08f1b157c41243698f9a0b643c640778b2e01dc1b44085810a12fa555c44b0c9e308a551c28d14352a862de84cd154d285656583e084a30944266834d142928ae2c986b5145529d65368a9714a60fc453a4a8195562ad45504919869a2462115ca87143e08ac431470b8e161c4c39483f10e311d2623f8a2f160a04b227cc11d0259059e1d384f902cd1886310842b083a1d2253acaaf143e294c2048aa494e713943034a3d88fe028c62f850c945f0db41b540a188fe02820acc159126908ae2c9822a8beb1f4c52383ff15150c6651e85ff14e905664318159143e0c642fa47d184f613343e849e58b2a279221fca97150e10fc53648839106068436241e983d22a8c4174a09990e1e0a4dac06306da0eb2143c615014506f60de81de825b0a1c096426784ce0472051c12d0146018c026416788c2059a15ec2bd03c207945d442bd974e07b45ff42bb85760af415c8bca85770aec60149ab94120f424cec029002e039208dc22f023505663ee8a9702b2218a0fdc1fb12112546215841d1099253604b803d18a116062c0814707da025c1e48950858711b41614845945e108442248f7884a2b62458c849084228ca404c809085a25323fbc7f7085a107c3fe47f78fee108447b481d8fd210743f346ed94ee107452045b78fd6108445842e385c60f42265c0f10b0a1c040e2827f8daa0fb20c4c18905b2271a0c4c4cb097620d203cc18900f209fa265c2d90b6e1bb440e84cb13560b6406d89a68ddb26d42654343868626722dbc2d91382132c539859105b211bc37685b7156a063c4d38097052624ec58884b5106924ee2ae8ac107a11bb637684ca8553162415486848ddb0b644d580d312761bb2539c9ab01b6132a537c53107c124ee2c3831301a61bdc49d84dc94bf15c41fb83d08ae715cc1e849b581a626aa4d0c9b5134122f634285430cc622f251dc06100ba022c0488a39851e08fa4aac24d0a760b02489c3b907ad23e6030805d04811fee48583f312251f1618983110fe60fcc3fd472d94820fcc53044f18f8a13c231ec72d0c7a107453748099012107c40645b1947625541fb8958840f035447c82070c4513c62b584f112760694141893f0b62035c121818900f10aa6233870c840f0aa41038a3594420c12512c18f11cd26ae16c82eb0f210a1611a8640831313c40468285031208f2473ca39009102fe05f80e490f70c1c18888e6902f15340a347f386260c443fc46f786260c1c40b46ed86260c443f944778e2a081c12b40b7816e1bdc23b4563853a1bb205cc563017112261fe8488814b00c405247418aba1d0217fc2ff10f50f5e21183d68233165408c43df8b220f7a3d5c5810f5522f62af8a248a57165445e42e38a560b8a3d1c29b150116d62c885b486771e8c19d4875853621d24a6c4211299209e18388268ed323a42008311060e1da2474c311060e23a24d4c31112091cfe18883130e7e0fec3fd485986220c4c3fb482386260c1c411434786262162038c4f700e20d1a08fc38b009209f408f47c58aa624fa3dcc7b908361f124d1c09115e1266e42c842114ed2076215841d10391cb631e8a3480670b6c01943ad8e5a0eb24b3c2d90065219e16c899a8f0f0b643c3431588320c543f1c0a90786277a185c30b0fc60c64433482d861e259a203c307062620b2032c065080d25d64ba842312b50eb639c80270759267e2d2823c8f170f042c087708f0f1e2c1fe84030f0d266e4cd89a9133d266e1fe83f7133525264d183f31355214e4a484230856214a4a4ca37084e210a405c949101610a44044949885610b44a44a3b87fa0fcc4b149f7947a0fcc52f469f861e1a7a4dec5ff0e1a295a4d4c3f3135115e651d83fd0af123be188830711dd265656389f7083e28aa2b9c5310ae615bc58d8995158a26f2504c56f14111e2e3c58401133d26ee52084010f9d1f5652484010fa91f7e18983110fbd20061898311100126de16c89b68f4329cc3d0431d93aa10a44cc831d139d2646441819f0d89051e2ac82a1028d22664dd83fd134d220e04b80dd0e592146188888290772144424842910752146215842d13f91d0e17582d90f0e10ac3a1481b863a27541fe89e0877b0a7404083bd0111206640c8991085a206a40cc42b085220623f2c89908561f92415c82b10a228d2504c5710ae626aa475c2d9132920de57f823c8c17182c41b841f1095182e2168421141115a62b4860a815f02bc475499d933a107c4c84b138a6e0952185c30d06161f7a476c307062223b2587c17b02492b4e1708ad284bb0ad412e47818f02202c21389588bcb155c2f24899913210b43f347e588521f92585c12d06420a1a23bc47508ee277a584c59111990976092825d04792c16046809907692b8613b8c3a913f2b8444f488185c22202581c3130fdd2c0607985e4947728ec1fb8a2695ff23ac11f4a23811e05aa05fcc69017d1ffe18883130ffd1e8e57f8a2307f61e8a57fc40107e61eba57cc41b084628b23dfc40307ee1eba3d0c7bf07fa1e823e0c2eb0f812b3e17587d4953f0bac3d1496585c2259252ec02b002e06d2172c98305ca1f520c2c6950309296642c892700ce284a451c22910f1209e1898826913f227c1fb88a2804b005c01249df81c6277a471c43501521fd61e186228ef70c4c3fa47798ef61de41fd89548ef7) (ReplayFast.packedGroup 6 0xa42838291031612cc192886b0b66013c2fd418b990e0e144448782820723f4081830713ad061e046808f0a1905de283804d09ae134c0488a3c82cf13040b3405b971e016c5c341678732059a0b8c24f0b2e0d6a0b3cb05096a1432081ca0114ae289c53083bb158903ee0b18112810b0e7c520407f841a28ba03ec10307a101e61888313100501a613b822c8067164c4d9400980660024245856300520a740424051921629444fe8ae11465002603e8491098601441d38008806f2fac19a8c108013014403e893f053e06940198009050613c446c8205095e286a004c07d034a086c192803301fe0ab40ed80090312059a004c03300a201f40d280db127e155c2a682930aa6156406b856b03b613ac2ce8079075a049c07d84b500fe07dc138883b00122ac428c8aa50cf2218c24d89f0801301fc19c8451064a03fc1a4845f09b20f9c0b88009182a2fe460089b918310026192806911fa1d040bb8c0500120e4c24b89f708da00da034c4cf07e6209a01bcb1111fa0c94034893b006d00265d68c1f07ba0e3c004417785b2252207dc8fd05261e3c534831d096a0c4c0c54079923e08f2028c4c10066035c03e807909ee16741d6893f053e155c2a98559034a086c19280ff055a076c2d9851502ee062407d886b096a2af402841778aae15644da834881f713dc0df824107060d2203cc03300fa069449f829f04360c9406b80ff055a076c07d818900f2059e43584b5157a141c028cbfd175a00c402885c702ee066c0ef8173180e01fc60640fb80fa069407d828311b212bc10440fb806601f427580db127e154c2d9843b151901f607d83a700f9053e4a88a310842211a03ec4bb098601f40eb8aa480fb00cc06d883b096a00cc06b807d01b61dec19284c3029e063c0c382b300d3157c34c823718ba1e34266852f0a7a01a41e8816705f9061e4358a7108da1e342ca82d9131d053e2618033096a157c06d877b012e0a4c47e8699046e31ac133814f12aa059e1e6834d02ce1744475806882cf28640348577132d053e2618167134d00de2af8487006e31041ed84050c86061c32985cb00a22e7c0a7840d0881099e2b98a530bfe2a1a0c5c55f0d3208dc4358a7113aa2c44236893b0bf1059e16c8a5281f7130c0b3877b01f6063c0d5874104ce06242dc874b10d6062c34c82370b7a2aba133c369006603ec0d4819f136a13a4133847f08f21ce406480610122130451e418b93c626fc54e829903150da607d81670356063c1b4877b096a203c3a08aa510661a6411b8c5d099a01a21b4c16701f606ac192893d06d20acc3bd836b096a0e4416c89a0872320cc2b9436b82ce03ec0d58325127a0da41598833031e1dec1b584b50e821a6411b84cd136e0ff4524436b90660e7a1b4c167106603ec0d5818f0ef629a41b4859513aa273c24489e086d329a43a08699046e12d42668a70856716545778831139e019c47a426789d20dac133809c81f7130419282b301f621ac04b829f021612d455e850705b71ed460640fb856621ac0b38033012e155c2a685530ab2035c19280fb00fa0da4225843f18462f044918a1f00ce218a159c167006612ec3a080970aae15342a9855901ae1dec0c480fb106601f415982db10ce0da604b829f0a9a156425a86ad07cd0b6e47e877b0d3231ac1928bbf14b223f417e863b0bfe0d3416c899285670acc40d8898856712ec47e874102a61a142f484b514e1062e4f1818b124903ee2b589b509d203ea0b3c0db0067059c019808103521682115c22b1269055e3ff8859082e1fca081c523145500ce26183f90986040c49f8325006621ac0ab421781f204120abc2a101ea0412019c15702ce130c08183a7127e1244192881701f20414534831d0f6612d40198a71099e0b0c41141038982040c1fc412b94da294c3d888628207059c19281030256063c0d5821706d2007408242178ef61e3c534886b0f660e7c210842b146504ae0b381030356063c19282b30b0204ac08241078312141c55e8c25020e2f32095c7410ef629a44358a710ade13340e882db0e86054410b85370821040e1fc8167002a04ac1928157072203e4343810282572a4c23281f7096a04aa343c77b074e0c74019c4b510d61a1c019853708222752019c03313550e4600a80190b02098c54984651435055e261815686d3006408142b3929a02ec40b80ec82af0e440d481ab034a059c25a81f10b42063c3bd86a90ed60c940ab83690d6a1e44159894d05751ad63a286b508da1e3421387c88d6b1e7c3e946a982d20acc4a686a882af05a40ab8b2887f30fe43ee46ad889a318c04c8aa28d530c9408182eb10d50b8e35a82e286471c54263416786461ab40d481ab034a067c25a84c3098207fc07c816704c6131c38a874903121aa23a4c55509ca1c520b3c56b098e15442aa871509ca059a191c4c10645193e236878c86471ab40d481a5033e0acc0678085019e05a4192832313be1c543a480ed0896098c3b5864f02ae2fa23a4c0a90b5231ec3c58771160a152408e83490e9227ba356c0970ab2131c1c8c0970102205c07c84c302d20c94131876b0896193c5558be908aa0e440ad87c686470c9419145a1853a247425f4341882e208a087c597068104160878bcb020a2eaa087c107021e2e6a191c32302d21ab42d08103904a04240818b9a904b))) (q (ReplayFast.packedGroup 6 0x29cc499804c80a315ac004829b00fa165c083848b0102067c0d4818f01a6158c23f8607156607e402884e9136a048e284839911b501463e2855d0e5a01441f98a651402246452b41078b2e01f4004829b0ad6048c3d980f5031e067c0d48a7308d611fc47e810702ce2644382870310a21e32083c56b001201f409187b30536165c07a819f035229cc23f810709d2004c00b41078ef623f403e8107026b1f542ae8699046e0bac4dd8799094e1ea2009c01301e6110c1af83268247165c004829b0ad6035c07a819f019202542228a731346013204ac0f501a601f42bc83a7031e041c3bd88fd0e5a157434c8237099a02541288a44812b15740a98679183a1fea03ec4b5001201f4070829b024616642458081031e067c0d480cf02862acc026807703f2179c18f85890d0a198c10f81a5012a182c12987f6812b16242a1855d0a460252095c29b077a071c168412380fa002407a819f035204d40c78123037e03840cd812a826b063c070829b0b2e036c06781bf026a179c026808b0122268c0b2828d0ed904d618f85890d16170c34286631336043c266846b026a277c080860b183a1fda09ac6b108421c7a095c2eb0f6e10843a6410f821e092a091c0db00f9043e0e8868b02da162207ac3730011021606281c50e2901f625a8009053601f404b819f031e0374066856b0256122c362810f024607d4342846701ea1bb4042410f8b0e16640268607063e1624342868b08ce170c087831901ea02144ca81df09ea1422087c6630496133429a853b026a10640bb810f06da13a42d983a311b504d623382bf026904ae004829b00fa025c0c780d30256075c0b381c90dd9059e1d3816683eb17a454d419b83361624342866305d61f42095c12b11da02120efc905083a245a0e4c1df0ade072420e8a9e83bf162413d86850cc6133453c841d1485075e0df8177107a26520dfc12b11da27941e8856f0f9504ae095852f0a5a15bc477878c8257162429186850cc604aa0bbc9f9083a10a4503416d8ade15c417587ae825723b426688ee80fb12d40b681d70102063c0bb807d0a5a15bc40081be80fb1624095807c83af05b43bd88fd02ee06fe2ae869907a231ac2b78a7d0bfe29220cdc56f159d05de175862082db12d400480d7033602040cf818f0916158c2cc829b0ad62acc0a181f908fe181c18f85890d0a198c10f81a500fa05b41298176810b01f4042852d14dd06963ff84cd1001066e25a810711fa1dec004855d02de0f4410a8533063e15bc0e4844513d2216c18d82588317143c15f8843145a27445268a36820f22c4215810682ef2114215841d109505b60b6842b084224020b3c43902ce066a0b6c7f9083a1ff203bc48b01c6277c274807681db217407683e3151d05662c98a86828f2b6c0ac414394422bb20a0c74f084e1f1a086c10d0c6502565098a77124e0c4404a413b8f321ea424487c8826b26bc483412b8d0a1ffc44988008187030c25f411f959a12fa08eca6d0fba294c1fa8863062604aa086c3a70b65041e20e884e81130ca4044410384ee113a07ec4cf0682101a076c31310b901ee188807a81472b0c2e34017890201340bb806101450026260801700120a7406980190cbe130c13183f8802f002406980170312130c4358325096a141c55e8c250fba041c086801d17d5005e26180090206038406680970356034c49f84b5002e047407683a701fa0c940f88105023e1f7207ec86b162203f208ec0090206033404b80d3127e165c00b83a7086615ac24a811d07d2118c504845e823b030c2c740fd90d627543b5840101f9040e00480d3098612ec00484b5002e0e9c07082a1023a03b4192810310d604d2081c9670ede1a14234810308ce1c3433589a6826b04143ee411f92ce23f4192818b05760d0a08ec00901a6205a085ca87083a294a07ec589037e1a12050c3070f250276527841d1505005e26084c3002e02040fa8009053a24fc01a848b1322027428480d301c202841228b05065203f409a876c8143005c040848b053a002407080d3132224fc01a809d03ea006408580a1138a0fa4631816d0652098c0a1876c821700641cd83e881eb26a42ff83a0813b130c00b8009053a24fc01a829d0b3215ac26085b3066203f4044813b09aa16aa00bc00901ea005c4c88061002200840b385a90b3a028c0c48061064a130425a84c3157a21ac16d407b860e23ca00bc4c1013a005c004802b01ea142403d8725096a062419284c3157a0b6a059ca4b03f6274a04ec0f5002e14240c484c310d501ee0d2811e802f130c00480f5002e062443580e100560c9425a8abd00f624fc069854d184a051c122407b831221ac55e832502160b6a00bc017005200ac07a800908fe02cc04e80a10b5213ac08e808d00f605020a1c7870fb905066438889028502ce26180090b660dbc2cb80b3034a13ac54681410a36090a0dfc46714d2275455d85ff1419062e588876f07a21a1447688e9157621ea059c009096a0dbc23f802900560e0458283b509f202cc504416781a6089207ac3250012059c0c5800301ea13bc28f85fa81eb130c07a419b932211fc080c725145d03d6192818b0012059c21c856b0b66043c0c48507052221ac00480d300120384112816d132200a423d890301ea09145e581011555062e0b384c10012018c4c8836d0312) (q (ReplayFast.packedGroup 6 0x11b411b8247093e1332149c1990d6d0a462ae8717159214b42e041c1869a0702146c97b12c212244a94287917a25841a6895285070b8c40a427b801221d2137c00910fd074e23e81d280ff11fc03f426788fe28ba12cc3c318f5094e18b85ea84a30c4c1f1424b87ea1ec208cc30d023108c62ca8230848321cc44d414590820e740a2423b89d6082c1e98503025908ae45488bf09122272113c2e10efd02b6056825c841319c4104422585d21c7210fc2e1101106360e2818c838315740e086850b1214b429341c188ce070210ac2e10ef108360d4877284130f442c888ca83ff15c42b7896483f70b8440541f585d2227a0efc4bb0352075e2c386d083ab15542a785e483a70a9433741cb8cca21dc16541c98b2a225a025c04b013d07065898152815b0ad40e580ac837f002445483f3115d06a61b981a88357002443441a9801220d20d2c2e90fc9067e2cb86f082ef068436283450d9905b6174875e82cf2b8c56f414f8952002a091c05d011628e208ec06100ba022c048823a822300242b58352821b2c1434641078012174a081c1c10b7903d6147883681e70a7451a40b783a60542059c59300f9027604e884d083e20e204ec42d0842282a04ac1950f1901f61a6868e80f70efc2e84077812e06844ef405180a2100c1fb875880a322ac1fd875c808f106c3f4401b903a108421588a080271c8c1434009896a130c04a856b00261664245829d001219741b9819f0352011c30380510036013432c40518026122c00483730352067c2b5829d0b32011c30386d50fe2025402884830e8e0d744ce405180120dcc02880478982004c004865d012a15ac023810d0cb1011e009800906e6067c32e829d0286004c00480470fe219741b981a9033e063c14e848b012a13a403b807b0ac626d423f812280f71d0403c891d060a07e40ac814f126a05dc0818c388053082c51a401789fa0f7a009c4c1008e005c009800906e6063c32e87f100521d0403d880f00fa027420e80b280fb1a645408237154201f2009c013001219740b3809480fb278c54c892500fa2a72059ca7b13ba246c53f807d84ee089a014c16d13a5005e07080138982002432e877b0536011c40780130a0e2af40148585022201f405980f5031e06ac0a7801680fb03cc014c0470026002432e877b00fa03d40c781ab0e82053c014407d81ea063c04a807d008e004c004865d074e2af4283877b15f6112c21f8b95005101f60d580b68053203c00bc699046e2a84552401380120a6c04a84e900fa00a400b80f50352267400980e482030c9c16640178b2e0a6c2f380cf01c6005a03ec09509d2002432e804700fa041c06480d7002e139408083ac820f203c08e407d812a002432e80db019e038c083807c82db242451f8a4f05ea292a095c4210a5503ce1ae8095898602540b680cd010206a40cf829d01a624fc24589910b3215ac00480f30c0e11fc01a812b06420e92079c09502da038404081ab008e0a7449f818f01a60564326874101e609bc19d831102a207442668aa481e719340bb831101e505de3a0817682db130c04a8009008e03841b9818f0fe219740b6417782a228540e88a47099a28fa0b6c07b11fa19340bb40958986011c04a8081035605b43a0829d127e28d40fc818f045505b60238095053a24fc040819f127a06a4245814781b6051a04ac09502da002414d8301088a071c193416d801202542c2816d034a07c407a41a580120a6c4a682ce816715840598b6482db002404a83c103fe0596625837c812b130c004865d0ef623f40b680f50356011c32d8095154a063c0d2865b02c905b60238095001219740b689f501b6038c0e441658ef623f4552855f02c9025626180950012197425d88fd0ef6011c32d80f5031e05de3a0815103a22a940bb819a812b011c004865d0ad60a6c06d80e3019e025402681bf0afe27d40e4c0f5033e051e1918169028d06fe2cb80c50ab607143a441a58c9e29520cdc15f02a207640e882f30a7611b41608a468317298c52383f1151505de2668a5482db1cd435986fd0d9e1c24383872082cb316c17984ff08da2a9a09ac313060e20ba079c8fb125224241618924808f011c32e8008808f12ec02340c781c6141205fc55d02be0f440ea81d90a6215bc0c5405183e2014203ec09500c901460d4819f0b2e0a6c2b5858514e60b3c165847f01e6268c1b14029888a280c02889a3038e00a42b1832680cb0134080802c80a3035c2cb829b0ad6111450189a3038a01343034047898212d4004804700a20f0414d81ff0152168c2f38c4b0d3901460288009053603d40328021134607c41684065817e03d40d4819f031e01f4028804701c21cfc38a8c7b160e019205fc04701ea06a40cf874900fa01442638454812b268c27280c712290196263831500ca1e3423687bf0f81014606d8047896a01f4004856b00a2011c3d98585012a166424580810c6a06a405f8321074a00d204ac00900fa011c028829b012e063c04a8135074e1e8209ac00900fa0144023829b012e063c3ea84cd05d6198c3eb87750fb619e42b640958ed223fc04a899502690256234864f0fa9011e02880090536034c0238081033e050a023c00901ae15ac04a8445140603c44d181c5008d041e0cf837280a301f4004829b0ad6165c083848b0102067c0d480510f66) (ReplayFast.packedGroup 6 0x6fe133820505f101460478050815713dc024838b015602b417f8300815710543ca82a504b901564f380510bfa288c02a80ab048505c617e815305c22ba2077c29b0042268c4ec40c18b060a6c2b587a3129a03044c282cd0946128465d82c4804f165c2758345072d000e07781ab02e2000c1b9826f088a268c3d5400382e2000c0138485044a06fc07885c504d21b4c22380fb013506fe2c381b7876213120b8c003074e03bc0138373031e036c069813b10760e7c1748b0282c70a6c26285830596073c1d2413b85d206fa04bc5850536025c0d0899d129a116433e82ce81eb0f040b2400381de06ac077829b012e000c07a84ad04dd03d600184ad01e9043e2b882e9115d03d607780db01a6009c18f850f03ea031e2c4868508ce26f417488a880a303c416d803d0f361c6c33e83008007009c2c38485098a000c02880f5018e043c01080630f461b3404580930769043e02880f506e606b40d080fd8daa0592063cc4b157d0146028837301e901460018027090a161c26280f500a20914063806d01fa10e40bb84f7126d03f609d82ed0455031e14d856b0b0625343d1898501821284036855a80a303d40d08003004e014427b8435126e031a028c18f01c20a4414f88f705d20144189839e81eb000c01385f08007009c2428587098a000c3a880f10da61d1c49683c9078e18b40e680f501fa13dc47c82f881fb0dcc08740f5807a317c226400380060dcc077c02703ad023e0118011036d000e01384850b0e131400184f71476009c2428587098a000c04780ef01a6063c07a8ab304060be207ac50f03ea0b641cf40ef83ea161c39986810e6e15c41dc83d70b11023e01384850b0e1314001825918f6036c06c85550ab206dc10381cd0289000e2c3818f01de043c06985b31066000c11a81f51566121407e839e800728ec06481ad01a60a6c2b585830606181421d85ab100e05140e78c8d01ea023c6458171000505162c182cb18fa1292087c58704821a04244873681df036c2c3818f090a090416d87330d02222c1fb8425073e192423c814501aa1952074c2e10ce901d636e86af0dc21b5c0a586de804f01d40748027096a00242c380ef0c0213dc21c80d1126e058a077c0090b0e03bc502860081df00242c380ef001203440b186d905c2043c37282c30db5058e078892d0b0a132c1f683270d29043e37083fd0db501d60748027096a130400480750b0e07fc440854505ca08541e5858908da043c3bb868b031e170c473407581d2009c25a84c1001201d40e183a703fe02142c486850d16198c2e182e112ea058c2668423031e239c4bb41c380ea0024013818385c219fc4b0407580ea0e9c00482e1096a07fc01381c30b121a14233896107961c344a540758012130417084b503fe03fc074802703b6086c2af80850b121a1434585430cc6170c146837900ea058c0c18699031a20b44898976831b0ccc28c418395ee012c56a416392ba256c51284cc80e3058c03840e9831a060c01380090b0e03a4300816389ee279c0b180df03e607c40e3824300ba140206fc0df0e021e5465a81f681d306340c180270012161c300807189ee00244f38711144608240f981f1048608f403880e909c20d42104c9e701be1e5416381f6831b060c1d3818c83830b840e1418d801212d401384c1010a07fc2c486850cc606340c781fb041207040f98609044d07060c7800903f607dc13e828103820d94151841304761a6c4a24227838207ee17087808383195404283d105c2250a0c6c4cd0d3e214c1cf4183804e02cc0f880b30012161c0c180df0c01060e00481fb0ce2094c17081c081df22043bb8489044d037e2c2800901de18a2042c2e10b61009e0c1808501aa0dd406f843709ce0aac1f78027054a07144ab418380120c1c2c38601015313dc21a89370152096406585550ab21fd40d381c5031a07dc0c1840a860f021425a80090ce202cc0c78ad3156a232c18382a300510c1e2af88fd0f1a1a6429e846d0c1a0ac44c142fd8b261502042c0090b0e0e9c263854b0aa215542ac83c507860bf406a80df0d4a021217ec009096a02cc10f818f034e0d9436586550f1a11b4495404987160124102868c85eb2adc31b895885d713a421c89370d9a0db444142e38a8e0f5216dc02b0e4d083610685d0808f16dc213804685b30c4c183883085830c4c42d42b38626215a0efc593116d02ce15981df0166185a0b6c2eb02d90ace059800903be161c1b9881e8543071418040b3848e0dcc33881a901650a4617582e90ead02ce059825385c2254a106c2af0f1902ce059820d15a61094216800905d21faa106c24706e602cc170820d04a60a441fb896a85230b844bd425381660b8410682e904a60a443998a5f0b2621e2148c2e10542164c406815b05210a861e884b503fd094e4b1857107a2164c4b6420d848e08343a880b305c20a32059c0b3085a10a4129862501b62122129c587035617ca059c24701660a8417080db0b0e157436884b501b6260c260898b12e2164c0a9867904a6144c4c340b3848e02cc1b981d681670b8405941c192c2070c0e040b3801212d42ae896112e202cc4c142a18b0e06ac300429f85d61cf2129c4c1085e02a41d9854b0aaa15641e184e50c4607140c681f706ee0b2a123c2471069019e0338252848f161c00482d2846f)))) (q (q (ReplayFast.packedGroup 6 0x7c463411781d215fc04e8c6d0b3e003c2b2848501c6042e06f80c906e629743d6833f121d038e00780e281d3027425e800f051212c424280db036603a4108826102160b741398b370f1a11b44c1410b82162cdc13b88d082171e3407d846d10f903a600780db01c71cc4470401f803e2b92062c8a30452065446b409d813a031425884bd001e03a417388bf11a2038c43740e98eea1f243ed80e38622038c3318521099a2be2071c6791839005614d80cb002903764ab867d13b1032e14d837301ba03340058956818b15fc007848518da167c2d380b905360dcc07187e30016060406240b981720b9c16e87848173003c3a9876481670b9c16e8766813b063c00783730421005600a8085810a21c43418956810b26b4166407d8afe15940c282c880f70a9c49740718f4a108c3e1400f8986003a034c55f085201f2007c009001e180200dc7c708461e9a007c01b0012003c00184c3061e1baa00dc01b0ca2003c00184b50abe0d9437e859500d21c844f38a0502aa04ac35940698e5e002437587190aea01a438983b9016a0bec1d3870880d315d400486eb01aa1c8435983bf084202d200dc4c3001e000c25a872f00121bac1b286fd02e21c643948595052e1c842ba841b00f5003e00180090036003c32880688037006c00784b50ca2000c03883a714a62aa431380d880e31944085400f8982000c0078009098601a6187898c801f130c00740678a421782007c4b500ce027400d80ff0012000c15b80b300d2279c04281550e9601c405c8a5302b2055c007897903322482007c34f069600240ed855f02ae032c0cc81910dd20bbc37388130c2604c4007811712dd032e40181970cd902e60048989087a03a42c98a828167006c25a80090006032c05989791516296c1dc8575070e056405ac46d041902ce00181590846157c0af81d90006132453640678986006c004800302961a5c25a80b50bf219a40ec80b90166166c18780670bee25a20a5c003152e006c04e8003096a294c0c1814b031a01c6034808500e106360018aa90bf22bd4334853703b209541f88a6c8297002400d800314a6060c0a580d91301052e30780090abe03642dd814a8307000c58c41538c7614d429b85c905e5052e29c819a81b311b42af824d0d1e19a429b8690813b006c261809d000600e2065c00314a502a62af815f0f1a125c0fe82af066a116c62083db09c5027600184c3096a002404e80a9016a17e43318679031902d6187898081670c3c4af40a9861e262204ec4c3003612d400188f1013a056457a409d80062aa2033c9790cae257a01cca1f069a294a00dc4c1003600e406c8323033a071405984c68073006c1d380030036036406a865100122c7425a8323038a019c04e81590071019e00d80d90646071405a837705e2131a01cc00902a607da00dc4c101aa006c05484c300061d4456d80090d2e12d401c8abd00ce2acc0fc85b5155d019e56d855f0b721a4c3238abd01da0bdc0a580668073130c56d800909d61e2406583c30692056401c836f02ae146c4ed414b86c22a1a065c0cb01b2188c0d3871b122103b6407880501d902ce23b80b28037006c06a8009093a000c63d84c10986036425a815915f6052c0a9c18f02ad052e38a81c503ee0bc405a837680cf27fc50789cd1072052c505401b8986130400180d50012127456d84b513ea019c2af815f03fa05442e181570ea210fc0a9801a82af157c0a881d1099a03a44c0415383322632033cadb02a6218c54b898d126a287c0c7815b00cd054e431898d126a0a4c50f40b3838a095c66182f08037248447d842512622b4422d4003890a000c00d80110046054c0da837302a602cc2f841538166006c2c380090d4902ce00d80110046000c24280b3036a0dcc11240b3890a000c00d8011004600240dc81530b1a0e9c05941538012006c38781530d920ff400d80090e1e054c364842302ae28440b8c0f10b0a024c048806100be0d9c226869507d5055e2b882a882a7006c38784850006004401181b906ea02cc0a9868502e20fdc0ab41718b1215c40abc35d1421054e001849d0abe05c207dc19901d3157c4f5409b844622fa00dc01b0356026a05dc9850176255a04dc7730037006c00184850136037e50180d180122ae204dc1d700361d4406880e901e203ec06f81c70136111c36940e981a2000c00d8751093a0b840fd896101d20ff44bd40e985060dfa068c01b017301a4042c0f10b0a034413f4069854a0a8200dc069010a04ec00d401f89f6007a00dc00300d2002406982e90fbe043c05c806905d202140698009003502e61e8839f0b2a063c0408896810b036c034c069074e02e4001855f010a03a434282fd04c2084c0a940b980d20ea42c38485017213140348c7b0a96238c1528003017212140d981cd03a60b2c13282f88173000c06a849d00d2238c63d82a5038a0edc2aa82f1096a07fc1d5837703ee063c0be8157146a0e9c465846f0b7a2ad43308ae9017220a20abc4df04da0be2034c00300d2060c0698009034a04ec059818f090a055c1cf418380d2000c0c181c101d21a141708961050e2aec46a4183830601a606d8003090a035405981b30982121400180d50166070c059818f093a157c10f82fd04a61a643c6860d0a7a11b415888dd102201a44bf41c3896a06ca087c009021d) (q (ReplayFast.packedGroup 6 0x234c02280470086006c01180c51452102453f402387a6104c083851d02720cf200dc01b101e008c17380a0808f15ac1aa40458006003c000801f11a609141b9829b035a063c48e804508260c1430f82b5057901160018001001e234c00d8027901e04d4023400b801e007c1b98001000603840ac800b004e0b9c189874e804f0c4c3f6400b91a6002c0c7802680870b9c3cb4039800e12b4000801f004a034c001800f00b6036c2428a5d031e00e43d6817d01e500e603c874b101e1e342368aa8804f1e3423682e70fa5008e3c6853b08da008a00dc2e700350096000800f0006004646982e70fb9002e1738140800f007c14d80010ad6003c00184850022009c01280e106e600f4024800b053615ac0668373007a161444183c7033e0ce40d083d9056e2a4424983af1166072c003806b008a18ac652804300b2073c01c868d001900e613885db13de2bca005c18f090a002c0da81810b0a0b2c0b385b3152227b427d826d0c360c9c1ca80388093233c17387d8804f03c406f894f06e60f1c2e2826e804b004400f800f004a009c07a80c0804f03d404b40258022007c14d8001001e000c242816705122a4402d8723007a1e8c00685688023007c14d8001001e000c242801101a603841b9818f004a220c2628051089610fc03784a302ee009c53a402581a6032c2c184c48023000400f85b30536000c02e8373004a036c0088599146a08d41018a8d05f210ea008c619087e157c0088862804b012400f805d053600042b5800f0006014402f8599004a01dc060405f826a0dcc0d0818f0abe030425189df004e2bec55a80ec80bb000400f856b001e000c24281670512016c52e87230092160c02e80db001a04aa02ec583001e1214391801f0536255c01e800a80b70dcc00f40518b0602ea024c00f00022a42023c55f0f1a1a6429d846d18d6291c0c582be804717d41f08a46803f000400786d0802327c408c8a86800315fc0348011000201242bf800f090a31b414d809100c215fc2d28855024603441654011897a008c0248011090a003c04786510afe047463685a5021612c400f80e2804701240008047001e008c35f40478ca205c2011c049001e194436080110d7a0fc425e8485001e0124047809101160174030828f043a1ae2008c485001e012404780010ca20244045855f18ee16b4301875106ca0dd414783090d960044055815f03c60b7403a4011890a023c35d86b9008e03ea000c049012200842bf80010536122c008863f01ee0402008c02300420044072857f12e631b2011c57f091a024c011844d0c95008e2bf80ee800315fc24680490022008407380510092024c007848500b600040a4844d00cd0006007804900b60144242808b01260244031802300be15fc2b285ef0892000403384ab024a075403e862d107e0c9a033c08f0122022c031805d00c204743b0828f016616fc29f8275112a103c5fb40518092003c35d82df0d4501262bf848d0091005614d8015010a06841b94049897a019c028804900e2034c287407180ce014404e8373031e0124007850f13e6026c17387b904f2146433c866305d616f403840678092014404e8373007a068438a80e118f62b5a028c0a9001e014202dc06700b502a60248423015203f40248423001e22a2054c00f009202e405480d5009202ae16e8ae88153109c20d80d50fd1019e16e82e70ef9016e3ad82df10f1012600780e9009202a402d8373031e034c45f8a95056609e403340a98afe01a62d68c6c80b703a4024809d129e00ac06d80d3053615fc2b2806918da167c12784b104f629241608a6507720fc402d83e080d30dcc0c7894f0056036c069800f092609ec034886114d629440ad83f1099231bc4474069899a19a433181fd0cf2146419a82790ce6117402ac3f111510126007804900a317544bd40498afe03a463685a5096212f404e80a9016a012416e8982809302d40078485016e012402a8051015a02ac380895309b601a44a34049931609e4007896b07e215d435089530262045c26d86710092141c4c384fd051607ac5d74049854625ac1e78413009219f408a8b0d12e203ac16741318b2625c208bc55f092d02de16e80b5801e23240078485110a0c3c05a88af00aa014405680ab0e02227444b80698b2a01a205ac3b90aea077c05a40a9896202a416e8983013a03a405482dd097a03f44c58279016e035433840b78afe12f44c58c6d0b4a157c0988947022e191405b89868263262c2af8595092d02a6007888501d2003c0548751115102a6258800f1192003c07488af013a22a4187857f18da169425e800f0abe23440548897022e233458480b789fa02da054c30f0aea11b42ca80a8822f15fc63685a5096212f41058add0f1204b207ec2dd12c103a600780b9013a15fc1b981a1035a0a6c25880fd0109031617387a8813b027407480c501a6036c28740c581d2003c062809b02170b7417a40c5813a12f407480e3001e031424281b305121d4408b827305ba2fd4085897a822f045c13b8bf5021622fa08bc8bb083622d2085c45318aa2fda062c4850326106c06240e98afe0274636859f0b4a12c425e8565001e121407481170216007a095cc57121d007e144848503660844130801f0f7a2cda00fc5210cf22ad42af81510f1a11b409582dd130e007c4bf412b918a) (ReplayFast.packedGroup 6 0x562158561064a099413684bf022a005458486ab04a222bc31f88be802b11cc02684df1186005444e4027906a12f446940258972041a011c639064a1a24040800b053a0084007801904c60af43b2400b84b6002a010c021004612c409040238042008c0138137004a1a2415686410f762fec2ee802910ca0b5c0188baa8053267c1954025804a008601381370056142c094826b004227ec0c488d28043009c09b8457004219043dd802b02ea303c0948c0b005208845df803b029d00ae013813708ae008432087bb003603fc2768039175600ac018c031181605cc60785dd014600fa014cae710d9009e0138457005205d4015c79d029900a609b802708ae00843208029025200e40f3802a805304dc013845700421904014802b03ce00e425680348073115c5fd81a910d500d609b802708ae0084320850b04d62eac4358189111a27ec13a8a66805704dc22b80210c82303c123886a805304dc0138457004219040f68c0f05d221aa013c023004e2ea40f380251749009e0f681eb00462fd4012c4b10251008e258862e80430c946478080802f11c400b401f853a0222005c29d0015006e00086fe802b0d340a940138002091a008c17d0372002430a400f8d8e12fa006c2390511002e044825f0c81001e2d784308007157c2b088a48003000c00580070002268c22240018016001c069800309160024000800d0ca2003c1ab85d70df61dec39d8011074e036c0d2804707e60ba435e401185d21afa006c003000e0024000800d002212a40074011896200360018093000e268c00580d305360024048808b000217b416585cd0afe139406d848b0012003c2eb800c801f1b0c174872a801b1bec385801b0e161c64389874b03d21aaa005c00b001a12a414d80090006024c048808b004217b44d182d0801b000c35284b90017000c00086a705be0b9c37180090d85000e003800b0006003c2cc801109520032008c4451406073c193400f800612a40058007053615ac00183af001e003600380110007001c00180450012004c25b8289001a0cb419a804f00ae04f40294013800e000c0058043001200f40d1802907c9000e005800700120004001859f06e609bc24780388007002c00380130006001c0048001097a00e2001c00b000e000c009c27b0056003e4a780de8007000400380090072002c2c2848f06e600f431f829b01ea2c540078027059603940018883078e0592001c5a50b0a002430a81b5022206041db863d00062c2c01a40038ac2000c0ec82bf15120ffc3e74003800623b40af400f86e600f40048b0f02f6026436a844d06f9002e00584a9000e0024000800f002900460008009096200e2007c4b10017003c003800b01a606aa007c0070012002c06983730536033406e857f0021002e003800b001e004c18f813b001206940634013800e003c06d81aa801f004c25b800700260114011800b008624f40d881a3028e196c004804502ce0a2403c81a30536007c2838abd02862dcc007401f808a00240c781590cb6059c03c8a53126a158400f8c3903f22a1428b400b800e010c00981b10346011414d800900b2002c0d580c9074e1eb40fa8049028601fc17c401b91fa143c18f855d0b12150c1748050801701640098007008606c40d1818f004601140048159001603241d384b70e960a2403c8167126a006c225843f15662dbc012401b80ca141c55e844b087e304a005c04502b2002425b828900f2059c005801b074e09143a58169152e1aac0ae8be480b3004c2798007008606c40d180230536002406d8323086a021425b85b305c50146185869880931dec03288ff0a1e02fa023c10f07a101160d78372804712e4009c0070012004c011404386e6001a011c001002b230c1748aa4802712f400380150ca2000406d882b0afe0024009894f06e600ac63685a5008a043458280af024a08fc011810713622a2453083470085011600380150afe004c1b98651129e15ac14d8c6d0b3e093c2d3800101b620ac0df838d05f226c41198add080e2a2453080438b9e2902009c0150ca2000406d882b0afe0a6c00487ff18da16942cf837301a2035c0da8615059604440c083b70086004c136812c80870a244d88043151229841f88a4080870f8415e88a4802b00240008015007305b446082e70f99005614d80090afe005406780dd06e500a62b385550a9e11d42c2871b160200b2013c58500f5007e498885f045a2872003c007003e1b42012c1f91871007e25d801f0002185a00fc4bb003d003e55787b5001e2aa200fc00700022a92007c47107bd001e25c84c300021be44be40038b2629da000c0070006000439d4007804e12b40078001003e001c01280270052034c14d8039146a080c1d24039890a253c23d829b028a073c19381628053009c012801f0002003c001805b095a12143918a5d01a6160c14d856b02ce0a2406887ad001a243c0c08145010e05fa013c0070002003c24281b680470a6c486400b8ec6002c3f6401b85ce1e9a005c8ad0496229a003c01f0ad600e41b981ad0342001c36a8025129e1114501826f116632ba003c00b095a001a005c01f00720dcc0c780010536000c00580d301b61d2c00d8029155e2ad4189886280371d2c0c780268017007c01c83730342063c003829b0002003c0018485010a151c2a4800b048a))) (q (ReplayFast.packedGroup 5 0xc94246854d023d005e2708028801f004c000863f0012005c07c83250c7200bc14e800e802f0004009863f0012085c00b403b802616bc19540398986004a017c263002d00a614e8a16804f004c01480010afa036c0174013800e004c0048026800b002400240138026234a00cc019049d00ce00c85aa8057001c14a87648053130c0114021800e1eea00cc5650ad6009a00bc0070ec900360b48262800f0b5400382e90031001e0038001097a2722003c001097227046418017000200ec00687910962270c06d89a70ac200fc0108999005231d447286790cf6001c11b82130ccd005e000803b0a2200343c884b11386036c4d3803f0042266427d80170a1212e44e0846d0076000437980390066107404a88e503761eb2010c001005600ec25c837901b612c401080410002269c4e189c1069a0362020c03b000200fa010c001042620640b08020807f0c4c069882080770b74000894080730b5400082dd007224e201ac039006a25c201cc001001222dc16a89b2806b000446f4031846a0042017c3c10ee100ae0068790805318c42ec8b26804f0004169402380021a22010c63f0ca219da00ecaad11a1006e2cc8a8c803300044e5401580020b9c443400d80020b7c173894100122242002c023002a008400687bb16f6300c5d58019003a00140828c0f0036009a00cc023001a1eec00a8bab00422f9c084802701a61d5400c82ba804f0054011800d0f762eac00a8021004600343dd8c03004e303c002876c804f008c00687bb002a0084138802702aa00741c482bb17962f6437b87e10eaa010419b80db0bc6187444385cb043210ac04f8132804f00540108023001a1eec60182ad17ce00a401580270b0e1bd426e8113010604ba015cbbf0512049c10d812f005d009e00680230f760054156802118062f9c0148bbf013e172c0bc802705760bba013c083004e26941ac40298bbe2bf45fd821b037a0292002c0a7049200741c48bcb000a2f6200dc0d3027e006c014828901621bbc2d78239065500a62928498801b008415e82e70046005401088b900521dac069832f005601b40188ba703d600345f6403180da07740f28ba5001b0dc429485fd001a1182015cbe303ca2e8a014cc0303ca2eaa013c01509ba21ac0974023802a1904040803d0046046c117820f096e0a22011c0150042008c6078bff0572224401082bc80470054010832d0eda300c00e81e10576224200ac3250d12008431c808100160af400a40179392270c27e89c6802b1a24192802301920a7406980db010200f40c789a3106a1fbc58188a911a61584215802711a2005400f81f90962232400b80251199) (q (ReplayFast.packedGroup 4 0x84c25c84b101a6224444b88a91186232416c8577053217441e6823080170094013800700060024002800b01a61d9401583ff05ae0052005c29d000e000c004800b0eca030c006400b8026009425884bd001212e42478081007a001c00c80ff0016023431c8187003e003c00d80730022007410d8c19175a2f0c610837b0095002e00984b1097a00240408003000e006400580170c8205ac00d8507003a00da00bc0c915d6005a012c0250012001c010876501b6001402a88ae804b00240038003117d0086003800905ae224200dc0250025006600080090042004c25c8013097a0c6c0408641031e07e408384b1000e002400e88c302062332007c013010219040be848b03de02f401e802d053a16642c580188007004c2d7803b0002000c18d84b918da15340078641007a00c408f801a801f002400080210007004c014800f09721234069857b01b600ec2d78007000600cc01a8009007e00ba019c01301a6151c00484d10fbe0a14019403f883a10843f3402f8b2600240c788c30c9e2322001c013000e003c25c848d000218fc33b80130a9a00d42c984190012036c00180d30002055408f84d102de08043f78611112d0076004801d119100a60098001064a003c246803b097200f42a385af005e00cc01880d3019200a2017c0130002) (ReplayFast.packedGroup 0 0x39004600040098005000e002401280210eca002c0e48003004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22395 : (runProg 6 (evenMask 217) (s22395,get4 s22395 0) p22395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22395 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4932,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R (R Z5724 u63 63) u127 127),Z1049,Z1049⟩,⟨Z2258,(R Z7597 u98 98),Z2258,Z2258⟩,Z3521⟩,⟨⟨(R u7 Z304 7),Z5085,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1220,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1220,Z1220⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨Z551,(R Z5269 u109 109),Z551,Z551⟩,⟨(R Z1495 u94 94),Z6192,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2850 u63 63),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5410,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1954 104),(R Z6620 u98 98),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z3058 121),Z4796⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4965 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5754,Z1079,Z1079⟩,⟨(R u62 Z2358 62),Z7786,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3620⟩,⟨⟨(R u7 Z336 7),(R Z5149 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5860,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2643 116),Z3881⟩,⟨⟨Z625,Z5296,Z625,Z625⟩,⟨Z1590,Z6292,Z1590,Z1590⟩,(R u104 Z2914 104),(R Z4644 u109 109)⟩,⟨⟨Z895,Z5467,Z895,Z895⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6784 u68 68),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 Z3197 126),Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5778 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2423,Z3719⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5181,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1358,Z5942,Z1358,Z1358⟩,(R u116 (R u100 Z2711 100) 116),Z4164⟩,⟨⟨(R u74 Z696 74),(R (R Z5326 u63 63) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u1 Z1674 1),Z6392,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2949 121),Z4735⟩,⟨⟨Z942,(R (R Z5498 u63 63) u127 127),Z942,Z942⟩,⟨(R u121 Z2112 121),Z7006,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3333,Z4884⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5806 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u104 Z2488 104),Z3775⟩,⟨⟨(R u74 Z485 74),(R (R Z5207 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6043,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2770,Z4288⟩,⟨⟨Z797,(R (R Z5381 u63 63) u127 127),Z797,Z797⟩,⟨Z1879,(R Z6480 u108 108),Z1879,Z1879⟩,(R u62 (R u57 Z2971 57) 62),Z4765⟩,⟨⟨(R u28 Z975 28),(R (R Z5571 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2206,Z7396,Z2206,Z2206⟩,Z3422,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4941,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R Z5729 u109 109),Z1056,Z1056⟩,⟨Z2299,(R Z7639 u108 108),Z2299,Z2299⟩,Z3534⟩,⟨⟨(R u7 Z317 7),Z5095,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1230 u96 96),(R (R Z5842 u63 63) u127 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2581 u52 52) u54 54),Z3861⟩,⟨⟨(R u28 Z563 28),Z5275,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1507 62),Z6232,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2873 u127 127),Z4548⟩,⟨⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R (R Z6640 u99 99) u108 108),Z1977,Z1977⟩,(R (R Z3092 u52 52) u64 64),Z4804⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4971 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u54 54),(R Z5761 u109 109),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u62 Z2365 62),Z7841,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3645⟩,⟨⟨(R u7 Z342 7),(R (R Z5156 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u116 (R u100 Z2695 100) 116),Z4044⟩,⟨⟨(R Z650 u109 109),Z5305,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6315,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u116 (R u104 Z2923 104) 116),Z4668⟩,⟨⟨Z904,Z5474,Z904,Z904⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z6835 u68 68) u108 108),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u126 Z3207 126),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5020 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2449 u79 79) u109 109),Z3735⟩,⟨⟨(R u74 Z469 74),(R (R Z5186 u63 63) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1388 u92 92),(R Z5980 u68 68),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2732,Z4192⟩,⟨⟨(R u7 Z713 7),Z5363,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1706 u98 98) u99 99),Z6416,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,(R u121 Z2955 121),(R Z4743 u109 109)⟩,⟨⟨Z952,(R (R Z5507 u63 63) u127 127),Z952,Z952⟩,⟨(R u121 Z2125 121),(R Z7223 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5065 u109 109),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5814,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2503 u108 108),Z3782⟩,⟨⟨(R u74 Z491 74),Z5225,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6052,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u126 Z2806 126),Z4307⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5388,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1895,Z6500,Z1895,Z1895⟩,(R u126 (R u121 Z2997 121) 126),Z4770⟩,⟨⟨Z982,(R (R Z5580 u63 63) u127 127),Z982,Z982⟩,⟨(R (R Z2237 u99 99) u108 108),Z7458,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3452,(R Z4913 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4947,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R Z5737 u63 63) u127 127),Z1070,Z1070⟩,⟨Z2313,Z7704,Z2313,Z2313⟩,Z3570⟩,⟨⟨(R u71 Z325 71),(R (R Z5101 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1234 u96 96),(R (R Z5849 u63 63) u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2611 u98 98),Z3868⟩,⟨⟨(R u74 Z573 74),Z5283,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6248,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2878,Z4568⟩,⟨⟨Z871,Z5454,Z871,Z871⟩,⟨(R u7 Z1996 7),Z6664,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4978 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5766 u109 109),Z1105,Z1105⟩,(R u126 Z2388 126),Z3665⟩,⟨⟨(R u71 Z368 71),(R Z5165 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1313 u10 10),(R (R Z5872 u63 63) u127 127),(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R u116 (R u100 Z2700 100) 116),Z4104⟩,⟨⟨(R Z675 u10 10),Z5310,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u32 Z1614 32),Z6348,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2940 57),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z910,(R Z5481 u109 109),Z910,Z910⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6918,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 Z3304 126),Z4874⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5036,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u7 Z1143 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2454,Z3741⟩,⟨⟨(R u74 Z477 74),(R (R Z5191 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R Z1392 u92 92),(R (R Z6004 u68 68) u99 99),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2744 u54 54),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5371,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u36 36),(R Z6436 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2959 121),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z964,Z5546,Z964,Z964⟩,⟨(R Z2159 u10 10),Z7308,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3373,Z4894⟩⟩,⟨⟨⟨Z289,Z5073,Z289,Z289⟩,⟨Z1182,(R Z5821 u109 109),Z1182,Z1182⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨Z529,Z5231,Z529,Z529⟩,⟨Z1450,Z6068,Z1450,Z1450⟩,(R u126 Z2813 126),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u109 109),Z6524,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3021 57),Z4778⟩,⟨⟨(R u116 Z1000 116),(R (R Z5586 u63 63) u127 127),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2243,(R Z7508 u108 108),Z2243,Z2243⟩,Z3469,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R (R Z5746 u63 63) u127 127),Z1075,Z1075⟩,⟨Z2348,(R Z7775 u98 98),Z2348,Z2348⟩,Z3596⟩,⟨⟨(R u71 Z332 71),Z5138,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5855,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2630,Z3876⟩,⟨⟨Z609,(R Z5287 u109 109),Z609,Z609⟩,⟨(R u62 Z1520 62),(R Z6268 u99 99),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z4616⟩,⟨⟨Z882,(R (R Z5463 u63 63) u127 127),Z882,Z882⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6749 u68 68),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5010,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1115,Z5772,Z1115,Z1115⟩,(R u126 Z2394 126),Z3708⟩,⟨⟨(R u1 Z398 1),Z5172,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1346 28),Z5906,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u116 (R u100 Z2706 100) 116),Z4124⟩,⟨⟨(R u74 Z683 74),(R Z5319 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1659,Z6360,Z1659,Z1659⟩,(R u57 Z2944 57),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z915,Z5491,Z915,Z915⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3320,(R Z4880 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5796,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2477 u64 64),Z3759⟩,⟨⟨(R u74 Z481 74),Z5201,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z6020 u68 68),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2761,Z4272⟩,⟨⟨Z771,Z5375,Z771,Z771⟩,⟨(R Z1789 u36 36),Z6460,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2963 121),Z4759⟩,⟨⟨Z969,(R Z5559 u109 109),Z969,Z969⟩,⟨Z2189,(R Z7366 u108 108),Z2189,Z2189⟩,Z3385,Z4901⟩⟩,⟨⟨⟨Z295,(R Z5080 u109 109),Z295,Z295⟩,⟨(R u32 Z1200 32),(R Z5828 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 Z2544 121),Z3827⟩,⟨⟨Z543,Z5261,Z543,Z543⟩,⟨Z1464,Z6092,Z1464,Z1464⟩,Z2821,Z4402⟩,⟨⟨(R u1 Z827 1),Z5401,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,(R u57 Z3034 57),Z4789⟩,⟨⟨Z1023,Z5712,Z1023,Z1023⟩,⟨Z2249,(R Z7531 u98 98),Z2249,Z2249⟩,Z3500,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4935,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1051,(R Z5725 u109 109),Z1051,Z1051⟩,⟨Z2261,(R Z7601 u108 108),Z2261,Z2261⟩,Z3527⟩,⟨⟨(R u7 Z306 7),Z5086,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1221,(R Z5835 u109 109),Z1221,Z1221⟩,Z2556,Z3854⟩,⟨⟨(R u28 Z552 28),Z5270,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1496 u94 94),Z6200,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2863,Z4516⟩,⟨⟨(R u65 Z849 65),(R (R Z5411 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1959,(R Z6628 u98 98),Z1959,Z1959⟩,(R u121 Z3059 121),Z4797⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4968,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5756,Z1082,Z1082⟩,⟨(R u62 Z2360 62),(R Z7791 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3632⟩,⟨⟨(R u7 Z337 7),Z5150,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5861 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u116 Z2646 116),Z3980⟩,⟨⟨Z631,(R (R Z5297 u63 63) u127 127),Z631,Z631⟩,⟨(R (R Z1600 u79 79) u96 96),Z6300,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u116 (R u104 Z2916 104) 116),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z899,Z5468,Z899,Z899⟩,⟨(R u104 Z2058 104),(R (R Z6789 u68 68) u108 108),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 Z3198 126),Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5779,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2425 u63 63),Z3725⟩,⟨⟨(R u65 Z424 65),(R (R Z5182 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R Z5956 u68 68),Z1359,Z1359⟩,(R u116 (R u100 Z2712 100) 116),Z4168⟩,⟨⟨(R Z702 u94 94),(R Z5332 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1675 1),Z6400,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2950 121),Z4736⟩,⟨⟨Z943,(R (R Z5502 u63 63) u127 127),Z943,Z943⟩,⟨(R u121 Z2117 121),Z7008,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335,Z4885⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5809,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u104 Z2489 104),Z3776⟩,⟨⟨(R u74 Z486 74),Z5216,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u28 Z1409 28),Z6044,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2771,Z4292⟩,⟨⟨Z802,Z5383,Z802,Z802⟩,⟨Z1888,Z6484,Z1888,Z1888⟩,(R u62 (R u57 Z2972 57) 62),Z4766⟩,⟨⟨Z976,Z5575,Z976,Z976⟩,⟨Z2207,(R Z7419 u108 108),Z2207,Z2207⟩,Z3427,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4942,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R Z5730 u109 109),Z1058,Z1058⟩,⟨Z2304,(R Z7656 u108 108),Z2304,Z2304⟩,Z3546⟩,⟨⟨(R u71 Z318 71),Z5096,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1231,Z5845,Z1231,Z1231⟩,(R (R Z2582 u52 52) u54 54),Z3862⟩,⟨⟨Z564,(R (R Z5276 u63 63) u127 127),Z564,Z564⟩,⟨(R u62 Z1509 62),Z6236,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2875 u127 127),Z4556⟩,⟨⟨(R u65 Z856 65),(R (R Z5416 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),(R Z6644 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3102 116),Z4806⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4972,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u54 54),(R Z5762 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u62 Z2367 62),Z3649⟩,⟨⟨(R u71 Z362 71),Z5158,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u116 Z2697 116),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5306 u63 63) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6316,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u57 Z2933 57),Z4688⟩,⟨⟨Z905,Z5476,Z905,Z905⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z6852 u68 68) u108 108),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 (R Z3210 u94 94) 126),Z4869⟩⟩,⟨⟨⟨Z162,(R Z5033 u109 109),Z162,Z162⟩,⟨(R u7 Z1137 7),Z5784,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3737⟩,⟨⟨(R u74 Z470 74),Z5188,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1389 u92 92),(R Z5984 u68 68),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2735,Z4200⟩,⟨⟨(R u7 Z716 7),Z5364,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z6420 u98 98),Z1720,Z1720⟩,(R u121 Z2956 121),Z4744⟩,⟨⟨Z954,(R (R Z5508 u63 63) u127 127),Z954,Z954⟩,⟨(R Z2131 u109 109),(R Z7261 u108 108),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3355,Z4889⟩⟩,⟨⟨⟨Z269,Z5066,Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z5815 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2507,Z3783⟩,⟨⟨Z493,(R Z5227 u109 109),Z493,Z493⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6056,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u126 Z2807 126),Z4308⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5389 u63 63) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1897,(R Z6508 u99 99),Z1897,Z1897⟩,(R u126 (R u121 Z2998 121) 126),Z4774⟩,⟨⟨(R u28 Z984 28),Z5582,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2238 u108 108),Z7460,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3454,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z5742 u63 63) u127 127),Z1072,Z1072⟩,⟨Z2316,Z7731,Z2316,Z2316⟩,Z3582⟩,⟨⟨(R u71 Z326 71),Z5110,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5850,Z1235,Z1235⟩,Z2613,Z3873⟩,⟨⟨(R (R (R Z597 u68 68) u92 92) u108 108),(R (R Z5284 u63 63) u127 127),(R (R (R Z597 u68 68) u92 92) u108 108),(R (R (R Z597 u68 68) u92 92) u108 108)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6252,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z4584⟩,⟨⟨Z875,(R Z5456 u109 109),Z875,Z875⟩,⟨(R u7 Z1997 7),Z6672,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1108,Z1108⟩,(R u126 Z2390 126),Z3668⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5167 u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u74 Z1322 74),Z5878,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u116 Z2701 116),Z4116⟩,⟨⟨(R Z678 u10 10),(R (R Z5311 u63 63) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6352,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u57 Z2941 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z912,(R (R (R Z5487 u63 63) u109 109) u127 127),Z912,Z912⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6920,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R (R Z3315 u96 96) u127 127),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5037,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1145 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2455,Z3750⟩,⟨⟨(R u74 Z478 74),(R (R Z5192 u63 63) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6008 u68 68),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2746,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5372 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),Z6440,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2960 121),Z4752⟩,⟨⟨Z966,Z5549,Z966,Z966⟩,⟨(R Z2161 u10 10),Z7309,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3375,Z4896⟩⟩,⟨⟨⟨Z291,Z5077,Z291,Z291⟩,⟨(R u32 Z1193 32),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u121 Z2538 121),Z3806⟩,⟨⟨Z535,Z5233,Z535,Z535⟩,⟨Z1455,(R Z6076 u99 99),Z1455,Z1455⟩,(R u126 Z2815 126),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u109 109),Z6529,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z3022 57),Z4782⟩,⟨⟨(R u116 Z1003 116),(R Z5709 u109 109),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2245,Z7516,Z2245,Z2245⟩,Z3489,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4956,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5748,Z1076,Z1076⟩,⟨(R u62 Z2351 62),(R (R Z7778 u99 99) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3610⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5146,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1265 121),(R (R Z5856 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2631,Z3877⟩,⟨⟨Z615,(R Z5290 u109 109),Z615,Z615⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,(R u116 (R u104 Z2910 104) 116),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z885,Z5464,Z885,Z885⟩,⟨(R u71 Z2018 71),(R Z6755 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3193 62),Z4859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5011 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2396 u109 109),Z3710⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5175,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u28 Z1347 28),Z5918,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u116 (R u100 Z2708 100) 116),Z4128⟩,⟨⟨(R u74 Z685 74),Z5320,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1663 1),Z6368,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2945 57),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z916,(R (R Z5493 u63 63) u127 127),Z916,Z916⟩,⟨(R u57 Z2089 57),(R Z6978 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322,(R Z4881 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5800,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2478 u40 40) u64 64),Z3760⟩,⟨⟨(R u74 Z482 74),Z5202,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u28 Z1404 28),(R Z6028 u68 68),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2766,Z4276⟩,⟨⟨(R u32 Z774 32),Z5377,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1790 u36 36),(R Z6464 u98 98),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2964 121),(R Z4760 u109 109)⟩,⟨⟨Z970,(R Z5561 u109 109),Z970,Z970⟩,⟨Z2190,Z7367,Z2190,Z2190⟩,Z3386,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨Z296,Z5081,Z296,Z296⟩,⟨Z1205,(R Z5830 u109 109),Z1205,Z1205⟩,(R u121 Z2547 121),Z3828⟩,⟨⟨(R Z544 u79 79),Z5266,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1469,Z6100,Z1469,Z1469⟩,Z2825,Z4408⟩,⟨⟨(R u65 Z840 65),(R (R Z5402 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6588 u108 108),Z1931,Z1931⟩,(R u121 Z3046 121),Z4790⟩,⟨⟨Z1032,Z5715,Z1032,Z1032⟩,⟨Z2252,(R Z7535 u108 108),Z2252,Z2252⟩,Z3501,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4936 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,(R Z5726 u109 109),Z1053,Z1053⟩,⟨(R Z2264 u36 36),Z7602,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3528⟩,⟨⟨(R u7 Z314 7),(R (R Z5087 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1224,Z1224⟩,Z2560,Z3859⟩,⟨⟨(R u28 Z554 28),Z5271,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1498 u94 94),Z6212,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2864,(R Z4524 u109 109)⟩,⟨⟨(R u65 Z851 65),Z5413,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1960,(R Z6632 u99 99),Z1960,Z1960⟩,(R u121 Z3060 121),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4969,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5759,Z1088,Z1088⟩,⟨(R u62 Z2362 62),(R Z7793 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3642⟩,⟨⟨(R u7 Z339 7),Z5151,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2665 u99 99),Z3988⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5301,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6304,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u116 Z2917 116),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z901,Z5471,Z901,Z901⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6802 u68 68) u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 Z3201 126),Z4864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5780,Z1129,Z1129⟩,(R Z2427 u63 63),Z3729⟩,⟨⟨(R u65 Z428 65),Z5183,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5968 u68 68),Z1378,Z1378⟩,(R u116 Z2714 116),Z4171⟩,⟨⟨(R u7 Z707 7),Z5336,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6404,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2953 121),Z4741⟩,⟨⟨Z945,Z5504,Z945,Z945⟩,⟨(R u121 Z2119 121),Z7193,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351,Z4886⟩⟩,⟨⟨⟨Z247,Z5058,Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5810 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u104 Z2495 104),Z3778⟩,⟨⟨(R u74 Z488 74),(R (R Z5221 u63 63) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u28 Z1410 28),Z6047,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u126 Z2800 126),Z4296⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5385,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1893,Z6489,Z1893,Z1893⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u28 Z978 28),(R (R Z5576 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2212,(R Z7440 u108 108),Z2212,Z2212⟩,Z3428,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4944 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1064,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1064,Z1064⟩,⟨Z2308,Z7659,Z2308,Z2308⟩,Z3566⟩,⟨⟨(R u71 Z321 71),Z5099,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u96 96),(R (R Z5846 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2585 u54 54),Z3863⟩,⟨⟨(R u28 Z565 28),Z5278,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1510 62),Z6240,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2876 u127 127),(R Z4560 u109 109)⟩,⟨⟨Z859,(R (R Z5417 u63 63) u127 127),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z6652 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u92 92) u108 108),Z4807⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4973,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u54 54),(R Z5763 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u62 Z2368 62),Z3651⟩,⟨⟨(R u71 Z363 71),Z5163,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R (R Z5870 u63 63) u127 127),Z1288,Z1288⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z652,Z5308,Z652,Z652⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6324 u99 99),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2938 57),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z907,Z5479,Z907,Z907⟩,⟨(R u104 Z2070 104),(R Z6855 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3301 126),Z4870⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5034 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1139 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3738⟩,⟨⟨(R u74 Z472 74),(R (R Z5189 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1390 u92 92),(R Z5988 u68 68),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2740 u54 54),Z4240⟩,⟨⟨(R u7 Z719 7),(R Z5365 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z6424 u99 99),Z1729,Z1729⟩,(R u121 Z2957 121),Z4745⟩,⟨⟨Z958,Z5540,Z958,Z958⟩,⟨Z2138,Z7264,Z2138,Z2138⟩,Z3357,Z4892⟩⟩,⟨⟨⟨Z270,Z5071,Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5816 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2509 57),Z3787⟩,⟨⟨Z514,Z5229,Z514,Z514⟩,⟨(R u28 Z1414 28),Z6060,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u126 Z2809 126),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5390 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1903,Z6512,Z1903,Z1903⟩,Z3018,Z4775⟩,⟨⟨(R u28 Z987 28),(R (R Z5583 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7497 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3456,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4951 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,Z5744,Z1073,Z1073⟩,⟨Z2318,(R (R Z7769 u98 98) u99 99),Z2318,Z2318⟩,Z3585⟩,⟨⟨(R u71 Z328 71),Z5111,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5851 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2625,Z3874⟩,⟨⟨Z599,(R Z5285 u109 109),Z599,Z599⟩,⟨(R u62 Z1518 62),Z6260,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z877,Z5459,Z877,Z877⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6705,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5005,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z5768,Z1109,Z1109⟩,(R u126 Z2391 126),Z3677⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5169 u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5890,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u116 (R u100 Z2702 100) 116),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u74 Z679 74),(R (R Z5312 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6356,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u57 Z2942 57),Z4716⟩,⟨⟨Z913,Z5488,Z913,Z913⟩,⟨(R u104 Z2080 104),Z6953,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3318,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5794 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2461,Z3754⟩,⟨⟨(R u74 Z479 74),Z5197,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z6015 u68 68) u108 108),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2749,Z4256⟩,⟨⟨Z758,Z5373,Z758,Z758⟩,⟨(R Z1787 u36 36),Z6448,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2961 121),Z4753⟩,⟨⟨Z967,(R (R Z5550 u63 63) u127 127),Z967,Z967⟩,⟨(R Z2162 u10 10),Z7334,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3382,(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5078,Z293,Z293⟩,⟨Z1195,(R Z5825 u109 109),Z1195,Z1195⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨(R Z540 u79 79),(R (R Z5234 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1459,Z6080,Z1459,Z1459⟩,(R u126 Z2816 126),(R Z4390 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5398,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u109 109),Z6532,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z3032 57),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u116 Z1009 116),Z5710,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2246,(R Z7518 u108 108),Z2246,Z2246⟩,Z3495,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4958 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5750,Z1077,Z1077⟩,⟨(R u62 Z2354 62),(R Z7779 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3615⟩,⟨⟨Z334,(R (R Z5147 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5858,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2632,Z3878⟩,⟨⟨Z620,(R (R (R Z5291 u63 63) u109 109) u127 127),Z620,Z620⟩,⟨(R u32 Z1554 32),(R Z6280 u108 108),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u116 Z2911 116),(R Z4624 u109 109)⟩,⟨⟨Z891,(R Z5465 u109 109),Z891,Z891⟩,⟨(R u71 Z2019 71),(R (R Z6760 u68 68) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z4860 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5013 u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1124 u94 94),Z5776,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2401,Z3712⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5176,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u28 Z1349 28),(R Z5926 u99 99),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u116 (R u100 Z2709 100) 116),Z4152⟩,⟨⟨(R u74 Z689 74),Z5323,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1666 1),(R Z6376 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),Z4733⟩,⟨⟨Z938,Z5494,Z938,Z938⟩,⟨(R u57 Z2093 57),(R Z6988 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5052,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5801 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2480 u40 40) u64 64),Z3762⟩,⟨⟨(R u74 Z483 74),Z5203,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6040,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2767,Z4280⟩,⟨⟨(R u32 Z777 32),Z5379,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1791,(R Z6468 u99 99),Z1791,Z1791⟩,(R u62 (R u57 Z2966 57) 62),Z4761⟩,⟨⟨(R u28 Z972 28),(R Z5564 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2194,Z7369,Z2194,Z2194⟩,Z3388,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨Z298,Z5083,Z298,Z298⟩,⟨Z1209,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1209,Z1209⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨(R Z545 u79 79),(R (R Z5267 u63 63) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1470,Z6172,Z1470,Z1470⟩,Z2826,Z4416⟩,⟨⟨(R u65 Z843 65),(R (R Z5407 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u40 40) u54 54),Z6592,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u121 Z3047 121),(R Z4791 u109 109)⟩,⟨⟨Z1044,(R (R Z5716 u63 63) u127 127),Z1044,Z1044⟩,⟨Z2254,Z7538,Z2254,Z2254⟩,Z3505,(R Z4929 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4938,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,(R Z5727 u109 109),Z1054,Z1054⟩,⟨Z2297,Z7604,Z2297,Z2297⟩,Z3531⟩,⟨⟨(R u7 Z315 7),Z5092,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u96 96),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2570,Z3860⟩,⟨⟨(R u28 Z556 28),Z5272,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6224,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R Z2872 u127 127),Z4528⟩,⟨⟨(R u65 Z853 65),(R (R Z5414 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1975 u98 98),(R (R Z6639 u99 99) u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3071,Z4803⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4970,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u54 54),(R (R Z5760 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u62 Z2364 62),Z7795,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3644⟩,⟨⟨(R u7 Z340 7),Z5155,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5864,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2694 116),Z4028⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5302 u63 63) u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6308,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u116 (R u104 Z2921 104) 116),Z4660⟩,⟨⟨Z902,(R (R Z5472 u63 63) u127 127),Z902,Z902⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z6814 u68 68) u108 108),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3202 126),Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5781,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2432,Z3733⟩,⟨⟨(R u65 Z431 65),Z5184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5972 u68 68),Z1384,Z1384⟩,Z2731,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5339 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6408,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2954 121),Z4742⟩,⟨⟨Z948,(R (R Z5505 u63 63) u127 127),Z948,Z948⟩,⟨(R u121 Z2123 121),(R Z7198 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,Z4887⟩⟩,⟨⟨⟨Z267,Z5059,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z5813 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u104 Z2500 104),Z3780⟩,⟨⟨(R u74 Z490 74),Z5224,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6048,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u126 Z2803 126),Z4305⟩,⟨⟨(R Z806 u79 79),Z5387,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,(R u126 (R u121 Z2996 121) 126),Z4768⟩,⟨⟨(R u28 Z981 28),Z5577,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7457 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3443,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4945,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,Z5736,Z1067,Z1067⟩,⟨Z2310,(R Z7701 u108 108),Z2310,Z2310⟩,Z3569⟩,⟨⟨(R u71 Z322 71),Z5100,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u96 96),Z5848,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2586 u52 52) u54 54),Z3866⟩,⟨⟨(R u28 Z566 28),Z5279,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6244,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R Z2877 u127 127),Z4564⟩,⟨⟨Z864,(R (R Z5430 u63 63) u127 127),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z6659 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3124,Z4811⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4977,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5765 u109 109),Z1103,Z1103⟩,(R u126 Z2386 126),Z3663⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5164 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u28 Z1290 28),(R (R Z5871 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u116 Z2699 116),Z4060⟩,⟨⟨Z654,(R (R Z5309 u63 63) u127 127),Z654,Z654⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6328,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2939 57),Z4704⟩,⟨⟨Z908,(R (R Z5480 u63 63) u127 127),Z908,Z908⟩,⟨(R u104 Z2072 104),(R (R Z6880 u68 68) u108 108),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 Z3302 126),Z4871⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1141 7),Z5786,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3739⟩,⟨⟨(R u74 Z476 74),Z5190,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1391 u92 92),(R Z5996 u68 68),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2741 u54 54),Z4248⟩,⟨⟨(R u7 Z720 7),Z5366,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z6428,Z1732,Z1732⟩,(R u121 Z2958 121),Z4749⟩,⟨⟨Z961,(R (R Z5541 u63 63) u127 127),Z961,Z961⟩,⟨Z2157,Z7298,Z2157,Z2157⟩,Z3372,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,(R (R Z5072 u63 63) u127 127),Z271,Z271⟩,⟨Z1177,(R Z5817 u109 109),Z1177,Z1177⟩,(R u57 Z2512 57),Z3801⟩,⟨⟨Z522,Z5230,Z522,Z522⟩,⟨(R u28 Z1418 28),Z6067,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u126 Z2812 126),Z4364⟩,⟨⟨Z811,(R Z5395 u109 109),Z811,Z811⟩,⟨Z1909,Z6521,Z1909,Z1909⟩,(R u57 Z3020 57),Z4777⟩,⟨⟨Z997,(R (R Z5585 u63 63) u127 127),Z997,Z997⟩,⟨(R (R Z2240 u99 99) u108 108),Z7506,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3458,(R (R Z4920 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4952,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z5745,Z1074,Z1074⟩,⟨Z2320,(R (R Z7772 u98 98) u108 108),Z2320,Z2320⟩,Z3589⟩,⟨⟨(R u71 Z329 71),(R (R Z5114 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5852 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2626,Z3875⟩,⟨⟨Z606,(R Z5286 u109 109),Z606,Z606⟩,⟨(R u62 Z1519 62),(R Z6264 u98 98),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4596⟩,⟨⟨Z879,Z5462,Z879,Z879⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6708,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z3155 121) 126),Z4857⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5009,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5769,Z1114,Z1114⟩,(R u126 Z2393 126),Z3707⟩,⟨⟨Z387,(R (R (R Z5171 u63 63) u109 109) u127 127),Z387,Z387⟩,⟨Z1341,Z5902,Z1341,Z1341⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z680,Z5317,Z680,Z680⟩,⟨(R (R u32 Z1630 32) u64 64),Z6359,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u57 Z2943 57),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z914,Z5489,Z914,Z914⟩,⟨Z2083,(R Z6955 u108 108),Z2083,Z2083⟩,Z3319,(R Z4877 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2475 u40 40) u64 64),Z3756⟩,⟨⟨(R u74 Z480 74),(R Z5200 u109 109),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z6016 u68 68) u108 108),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2758,Z4260⟩,⟨⟨(R u32 Z770 32),(R Z5374 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1788 u36 36),Z6452,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2962 121),Z4757⟩,⟨⟨Z968,(R (R Z5558 u63 63) u127 127),Z968,Z968⟩,⟨(R (R Z2183 u98 98) u108 108),Z7364,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3384,(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨Z294,Z5079,Z294,Z294⟩,⟨(R u32 Z1197 32),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 Z2542 121),Z3824⟩,⟨⟨(R Z541 u79 79),(R Z5260 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1461,(R Z6087 u108 108),Z1461,Z1461⟩,(R u126 Z2818 126),(R Z4392 u109 109)⟩,⟨⟨(R u1 Z825 1),Z5400,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u109 109),(R Z6576 u99 99),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z3033 57),Z4788⟩,⟨⟨(R (R Z1017 u68 68) u92 92),Z5711,(R (R Z1017 u68 68) u92 92),(R (R Z1017 u68 68) u92 92)⟩,⟨Z2248,Z7519,Z2248,Z2248⟩,Z3498,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4964,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,(R (R Z5752 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u62 Z2356 62),(R Z7781 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3619⟩,⟨⟨(R u7 Z335 7),Z5148,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R Z5859 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2635 u52 52),Z3879⟩,⟨⟨Z623,Z5292,Z623,Z623⟩,⟨(R Z1579 u63 63),Z6284,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u104 Z2912 104),(R Z4632 u109 109)⟩,⟨⟨Z892,Z5466,Z892,Z892⟩,⟨(R u71 Z2023 71),(R Z6770 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3195 126),Z4861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5014,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z5777,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2402,Z3713⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5177 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1352,Z5930,Z1352,Z1352⟩,(R u116 Z2710 116),Z4156⟩,⟨⟨(R u74 Z691 74),Z5325,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u1 Z1672 1),Z6380,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2948 57),Z4734⟩,⟨⟨Z940,Z5497,Z940,Z940⟩,⟨(R u57 Z2095 57),(R Z7005 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328,Z4883⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5054,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5804,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u104 Z2482 104),Z3763⟩,⟨⟨(R u74 Z484 74),Z5206,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6041,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2769,(R Z4284 u109 109)⟩,⟨⟨Z780,Z5380,Z780,Z780⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,(R u62 (R u57 Z2970 57) 62),Z4762⟩,⟨⟨Z973,(R (R (R Z5565 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨Z2200,Z7387,Z2200,Z2200⟩,Z3390,Z4904⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5084,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1212,(R Z5833 u109 109),Z1212,Z1212⟩,(R u121 Z2550 121),Z3830⟩,⟨⟨Z546,Z5268,Z546,Z546⟩,⟨Z1484,Z6176,Z1484,Z1484⟩,Z2837,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5409,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u54 54),Z6600,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u121 Z3048 121),Z4792⟩,⟨⟨Z1046,Z5723,Z1046,Z1046⟩,⟨Z2255,(R Z7584 u108 108),Z2255,Z2255⟩,Z3519,Z4931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22395 ok22395)
