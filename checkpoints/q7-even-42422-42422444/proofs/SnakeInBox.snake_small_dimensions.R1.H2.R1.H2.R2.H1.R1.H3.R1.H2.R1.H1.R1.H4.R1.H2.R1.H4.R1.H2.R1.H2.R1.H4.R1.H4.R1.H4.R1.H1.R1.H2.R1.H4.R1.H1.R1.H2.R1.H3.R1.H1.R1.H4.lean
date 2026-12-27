import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080990364607578214) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 8486529212276024311894) (lf 1417261) (lf 1417261)) (node (lf 123709622509781) (lf 7010501420816051503126) (lf 123709622509781) (lf 123709622509781)) (lf 3252619)) (node (node (lf 2214731785) (lf 918833291573428268) (lf 2214731785) (lf 2214731785)) (node (lf 11584825526706189451290) (lf 1130485979237498892) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9445746397716005191888) (lf 8560226107782356140102) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440973)) (node (node (lf 10404368996933625331722) (lf 1008922876843917396) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14430036163) (lf 1130514567882424352) (lf 14430036163) (lf 14430036163)) (lf 16175145189) (lf 3359103)) (node (node (lf 15235063971) (lf 8855473085556978401338) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 1130531063778312272) (lf 5436465223) (lf 5436465223)) (lf 2056437) (lf 954857689203769388))) (node (node (node (lf 2483101701) (lf 98966516219932) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 136354743484506) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 8560289131788860375062) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 1220629) (lf 918828888023990316) (lf 1220629) (lf 1220629)) (node (lf 17248542897) (lf 1130534357749841932) (lf 17248542897) (lf 17248542897)) (lf 15504007363) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 12080463962) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564237449) (lf 1130511269750145062) (lf 14564237449) (lf 14564237449)) (lf 7584194637) (lf 16644243463)) (node (node (lf 1026919682631049378) (lf 136353132789836) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12396716473473078755344) (lf 5903651732698609958920) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 958565) (lf 16644472984))) (node (node (node (lf 13221798021) (lf 8265060165114212745244) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1117024664016519264) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 8560036937906308562980) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 117110136283269) (lf 8486466138791496826924) (lf 117110136283269) (lf 117110136283269)) (node (lf 15235342531) (lf 1130494776001740822) (lf 15235342531) (lf 15235342531)) (lf 9003074085041038983332) (lf 3539301)) (node (node (lf 1319063) (lf 16644472938) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 1130514568553513002) (lf 58829979639883) (lf 58829979639883)) (lf 7449960551) (lf 12080463883)) (node (node (lf 2617548809) (lf 8486466160781729382484) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 8560081958509419560968) (lf 14430134419) (lf 14430134419)) (lf 1153058410180968664) (lf 112160387448908))) (node (node (node (lf 80999653353768227677749252) (lf 1035913683048022044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 516147) (lf 1130485978969063432) (lf 516147) (lf 516147)) (node (lf 6510338139) (lf 8560199068592405823526) (lf 6510338139) (lf 6510338139)) (lf 3473723)) (node (node (lf 88520954912905) (lf 963872586918969402) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182403) (lf 1130500273828397082) (lf 125908377182403) (lf 125908377182403)) (lf 9076843046387410583718) (lf 3457393)) (node (node (lf 1319069) (lf 8265105217603160948794) (lf 1319069) (lf 1319069)) (node (lf 100344827939109294114947084) (lf 1130522266477199422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107185) (lf 1035953265466703883)) (node (node (lf 1400875) (lf 1026937270387376212) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 8560036924712169029644) (lf 48934106488855) (lf 48934106488855)) (lf 25636487262) (lf 123155503644762)))) (node (node (node (node (lf 548883) (lf 136355549216880) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 1035945569153761366) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101272279) (lf 8191102048734865047574) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 5436088337) (lf 1008905284121002028) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 1130493675819008012) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746397715736690848) (lf 8191327257303536304202) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244369)) (node (node (lf 102814874558611) (lf 1080980470881976404) (lf 102814874558611) (lf 102814874558611)) (node (lf 126458200121538) (lf 1130534359092019232) (lf 126458200121538) (lf 126458200121538)) (lf 61030076604459) (lf 3473791)) (node (node (lf 12013887651) (lf 1117024661466382394) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 1071978764957499486) (lf 6375989323) (lf 6375989323)) (lf 2056439) (lf 1080958478770372652))) (node (node (node (lf 4630618117) (lf 98966516351004) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 131948912394330) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133398212635) (lf 8191102050933888303130) (lf 51133398212635) (lf 51133398212635)) (lf 3277077)) (node (node (lf 99516339626131) (lf 8855355984270085161004) (lf 99516339626131) (lf 99516339626131)) (node (lf 17181425824) (lf 1130493676355878932) (lf 17181425824) (lf 17181425824)) (lf 107598678076773038304280644) (lf 3539291)) (node (node (lf 121506840682651) (lf 1035951071677956192) (lf 121506840682651) (lf 121506840682651)) (node (lf 15638077577) (lf 1130522264866586662) (lf 15638077577) (lf 15638077577)) (lf 7315497005) (lf 98967589584907)) (node (node (lf 1368103) (lf 1026932872340865100) (lf 1368103) (lf 1368103)) (node (lf 16175079633) (lf 6493992579054663139336) (lf 16175079633) (lf 16175079633)) (lf 2007253) (lf 102264782667834))) (node (node (node (lf 581639) (lf 954848888949997596) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 136354743533668) (lf 1466419) (lf 1466419)) (node (lf 6241820749) (lf 8191327236412815376420) (lf 6241820749) (lf 6241820749)) (lf 3408169)) (node (node (lf 7822230220957683957892) (lf 136350985306156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 3457383)) (node (node (lf 1564827) (lf 8412634134196832010298) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918090) (lf 1130534359763107882) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16108085478) (lf 1035930175722176523)) (node (node (lf 319497) (lf 1008922871206723668) (lf 319497) (lf 319497)) (node (lf 102762974726248130400632852) (lf 8781650052977196253192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 761917) (lf 1008922874964869204))) (node (node (node (lf 112711552966797) (lf 8486511165991677591580) (lf 112711552966797) (lf 112711552966797)) (node (lf 319511) (lf 747672312786239496) (lf 319511) (lf 319511)) (node (lf 15034212566) (lf 8781587019075087368230) (lf 15034212566) (lf 15034212566)) (lf 3547567)) (node (node (lf 720660063086346376) (lf 1035930180957028410) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295801989) (lf 1130514567479771162) (lf 14295801989) (lf 14295801989)) (lf 62129454243941) (lf 3424627)) (node (node (lf 10805813401) (lf 1008908577555562554) (lf 10805813401) (lf 10805813401)) (node (lf 121509793849541) (lf 1130534361507938372) (lf 121509793849541) (lf 121509793849541)) (lf 132507057856689) (lf 136354877718539)) (node (node (lf 58827831877675) (lf 8855473099850629562452) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415255) (lf 8191264172823892541452) (lf 135804250415255) (lf 135804250415255)) (lf 210014103650366) (lf 131951596798042)))) (node (node (node (node (lf 1335429) (lf 774704903854850076) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 136353804009558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564384921) (lf 7969849206241004863510) (lf 14564384921) (lf 14564384921)) (lf 3227913)) (node (node (lf 5570224147) (lf 1080962878159061036) (lf 5570224147) (lf 5570224147)) (node (lf 1126002723126591642) (lf 1130500272888872972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181475939) (lf 8781695128555888640080) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 18143888236557) (lf 1026938374865059926) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335815) (lf 1130512369127571492) (lf 14564335815) (lf 14564335815)) (lf 13355929156955920744490) (lf 12080840715)) (node (node (lf 99517413499043) (lf 8412670172889455689804) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (lf 2056419) (lf 116560313385044))) (node (node (node (lf 10000343173) (lf 7822257242551085383708) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1026943867457142880) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287955625000986) (lf 8781397864592202580000) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162395)) (node (node (lf 99516339658901) (lf 8265096202707324796972) (lf 99516339658901) (lf 99516339658901)) (node (lf 4765294659) (lf 1130512368053829652) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304034852) (lf 3440993)) (node (node (lf 88521223348365) (lf 1035953270701211748) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 1103509463195516966) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 15906676941) (lf 112162266251275)) (node (node (lf 6912598055) (lf 8855473095452583051340) (lf 6912598055) (lf 6912598055)) (node (lf 6107603027) (lf 6272640657369000624136) (lf 6107603027) (lf 6107603027)) (lf 16577781975) (lf 102264782798906))) (node (node (node (lf 10201669764) (lf 8855392004271011168284) (lf 10201669764) (lf 10201669764)) (node (lf 12148170915) (lf 1117024664419172454) (lf 12148170915) (lf 12148170915)) (node (lf 15101305037) (lf 7969849215037097885734) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 118207768879251) (lf 8855464070661142249516) (lf 118207768879251) (lf 118207768879251)) (node (lf 55530505150469) (lf 1044917584774627350) (lf 55530505150469) (lf 55530505150469)) (lf 13208364209916567142438) (lf 3441003)) (node (node (lf 1827007) (lf 7896161328929044070458) (lf 1827007) (lf 1827007)) (node (lf 1663170) (lf 1130517867491098672) (lf 1663170) (lf 1663170)) (lf 1958118) (lf 1035944469373550603)) (node (node (lf 303113) (lf 1080980466318393428) (lf 303113) (lf 303113)) (node (lf 9003002018649834406084) (lf 8191029985643268849676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056413) (lf 1080980469002928212))) (node (node (node (lf 112161730035853) (lf 1117018062383251484) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228177943) (lf 1130511267736879112) (lf 4228177943) (lf 4228177943)) (node (lf 53332689952801) (lf 8781650069469870669862) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 972865490711134344) (lf 963882482523619404) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125907840311429) (lf 1130534358689366042) (lf 125907840311429) (lf 125907840311429)) (lf 1621357445551800420) (lf 3187075)) (node (node (lf 1335331) (lf 136351924830266) (lf 1335331) (lf 1335331)) (node (lf 121510062301325) (lf 1130531063107223622) (lf 121510062301325) (lf 121510062301325)) (lf 9445818464107209818288) (lf 954848893110747164)) (node (node (lf 90068884532267570048622602) (lf 1117024663211212884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8191327264458147414166) (lf 6125039689778361270292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248952545) (lf 123155503726688)))) (node (node (node (node (lf 1597603) (lf 837768497206870044) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 123152416637018) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709622493337) (lf 8560181045397803286550) (lf 123709622493337) (lf 123709622493337)) (lf 3260685)) (node (node (lf 14161191059) (lf 837764094731173932) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1130517865075179532) (lf 1564735) (lf 1564735)) (lf 6913024035) (lf 3424599)) (node (node (lf 33537051025429) (lf 136353804615766) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564335813) (lf 1130534359360454692) (lf 14564335813) (lf 14564335813)) (lf 7315742821) (lf 117657945423883)) (node (node (lf 125906229502117) (lf 8265105227498765598796) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395921) (lf 5903624711100845686792) (lf 53331750395921) (lf 53331750395921)) (lf 1859763) (lf 125356406407268))) (node (node (node (lf 11074117765) (lf 8486340029205837201436) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 8855473106447699329120) (lf 7449468971) (lf 7449468971)) (node (lf 1810525) (lf 8781695102167609573408) (lf 1810525) (lf 1810525)) (lf 3293467)) (node (node (lf 117110136316053) (lf 1117009267363840044) (lf 117110136316053) (lf 117110136316053)) (node (lf 6644392003) (lf 1130488178931875862) (lf 6644392003) (lf 6644392003)) (lf 9003074085041039229124) (lf 3391845)) (node (node (lf 990879889489084556) (lf 126455917658214) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1130500274902138922) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 123157382692875)) (node (node (lf 1884327) (lf 1117024662674341964) (lf 1884327) (lf 1884327)) (node (lf 14430150867) (lf 8191102041038283653128) (lf 14430150867) (lf 14430150867)) (lf 9445854497302812360920) (lf 112160387317836))) (node (node (node (lf 614411) (lf 8486466129995403804700) (lf 614411) (lf 614411)) (node (lf 134152566751396) (lf 138000521404464) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832738461) (lf 8560172046994641551398) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 84122774184073) (lf 136350985437228) (lf 84122774184073) (lf 84122774184073)) (node (lf 14295802051) (lf 1130491477735243802) (lf 14295802051) (lf 14295802051)) (lf 131407143297191) (lf 3285391)) (node (node (lf 1297089471455658000) (lf 8486457139288823463994) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 42336231399437) (lf 1130534360165761072) (lf 42336231399437) (lf 42336231399437)) (lf 13577312605488510992464) (lf 126450683035659)) (node (node (lf 860209) (lf 1008922871877861460) (lf 860209) (lf 860209)) (node (lf 9003002018649834291348) (lf 6125039685380314759180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007261) (lf 1026938372986011734))) (node (node (node (lf 9961593105863934033926) (lf 1080949679992946716) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638576050203) (lf 1130525561388253192) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600452128) (lf 8781695118660283990078) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195211)) (node (node (lf 50029725442067) (lf 1035940076561678412) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027664488512300269574) (lf 1130500274231050272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136905372803303) (lf 3416479)) (node (node (lf 6644129827) (lf 8855446063959214129210) (lf 6644129827) (lf 6644129827)) (node (lf 8707854109071898132620) (lf 1130531063375659082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059) (lf 1035913686403563548)) (node (node (lf 11544125602) (lf 8412724221582542372950) (lf 11544125602) (lf 11544125602)) (node (lf 9076798001593970114710) (lf 8191264177221939052564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075) (lf 125354526982244))))) (node (node (node (node (node (lf 286725) (lf 136354878128230) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1026938369899003990) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564384981) (lf 8560027923010472411158) (lf 14564384981) (lf 14564384981)) (lf 3260675)) (node (node (lf 3288473609) (lf 954862088592457772) (lf 3288473609) (lf 3288473609)) (node (lf 11584834533905444192282) (lf 1130488178260787212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8302034753247350751392) (lf 8781587036667273412678) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457357)) (node (node (lf 10404369013426366930954) (lf 1026937275353432148) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15503777987) (lf 1130517866417356832) (lf 15503777987) (lf 15503777987)) (lf 16712016101) (lf 3383707)) (node (node (lf 11476983971) (lf 1117019163908161594) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 1130534362313244752) (lf 6376005711) (lf 6376005711)) (lf 2007267) (lf 963864888458526764))) (node (node (node (lf 4630585349) (lf 1008905283047260188) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 126450951569498) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272217) (lf 8781695096670051434518) (lf 15101272217) (lf 15101272217)) (lf 3326223)) (node (node (lf 1243008891726479364) (lf 8265060173910305767468) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 17248428193) (lf 1130485979774369812) (lf 17248428193) (lf 17248428193)) (lf 15504007331) (lf 3440987)) (node (node (lf 85837127663781805736230924) (lf 131953475846234) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15637979273) (lf 1130512369261789222) (lf 15637979273) (lf 15637979273)) (lf 7584194605) (lf 16644243467)) (node (node (lf 1026915284114751620) (lf 1008918473831350348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206733) (lf 6125012661583527231496) (lf 15101206733) (lf 15101206733)) (lf 958549) (lf 918836588766134330))) (node (node (node (lf 73735) (lf 8412634117704157593628) (lf 73735) (lf 73735)) (node (lf 7583703085) (lf 8855473108646722584676) (lf 7583703085) (lf 7583703085)) (node (lf 6510321749) (lf 8781397866791225835556) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 6641530511650192507012) (lf 1117010366875484204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 14161633475) (lf 1130496975025029142) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 3359079)) (node (node (lf 1564833) (lf 136355549446256) (lf 1564833) (lf 1564833)) (node (lf 58829979607107) (lf 1130517867088445482) (lf 58829979607107) (lf 58829979607107)) (lf 61030076833839) (lf 131953475846155)) (node (node (lf 7046750245) (lf 963886875604074580) (lf 7046750245) (lf 7046750245)) (node (lf 1744981) (lf 8560145008904202862600) (lf 1744981) (lf 1744981)) (lf 2056379) (lf 1080976070956417100))) (node (node (node (lf 81000833945388945089052676) (lf 85769021243420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417815) (lf 1130488177992351752) (lf 417815) (lf 417815)) (node (lf 6510338135) (lf 8781559997477323096102) (lf 6510338135) (lf 6510338135)) (lf 3506491)) (node (node (lf 119307817394325) (lf 102266661716026) (lf 119307817394325) (lf 119307817394325)) (node (lf 14295867589) (lf 1130507970409906202) (lf 14295867589) (lf 14295867589)) (lf 9076870068535266164902) (lf 3482023)) (node (node (lf 15100813469) (lf 8412679170193105797178) (lf 15100813469) (lf 15100813469)) (node (lf 100344827939107644646129676) (lf 1130525565012131902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192074449) (lf 136354743484427)) (node (node (lf 32438747504683) (lf 8855464092651374805076) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232641372183) (lf 8781397853597086302220) (lf 52232641372183) (lf 52232641372183)) (lf 25636487230) (lf 125354526933082)))) (node (node (node (node (lf 548899) (lf 810742501396021276) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 8855473100950141190230) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930391) (lf 8560036930209727168534) (lf 136904298930391) (lf 136904298930391)) (lf 3482023)) (node (node (lf 1543675923) (lf 1026919682630516780) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 747674511809495052) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746396616225063072) (lf 8560289160376162697290) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342673)) (node (node (lf 102265051635858) (lf 136353670398036) (lf 102265051635858) (lf 102265051635858)) (node (lf 14027382981) (lf 1130494776941264932) (lf 14027382981) (lf 14027382981)) (lf 13355938164705535475786) (lf 3506559)) (node (node (lf 15235113123) (lf 7896161338824648720460) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1130534363252768862) (lf 7449731147) (lf 7449731147)) (lf 2023651) (lf 136350985814060))) (node (node (node (lf 4630683653) (lf 1080962877085319196) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 16643866714) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 8560036932408750424090) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 117108525670547) (lf 1117004869317263404) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750240481440) (lf 1130496974890811412) (lf 140750240481440) (lf 140750240481440)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 86322065875085) (lf 123157382774880) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143113) (lf 1103503965637296166) (lf 15638143113) (lf 15638143113)) (lf 16175177957) (lf 94564040146951)) (node (node (lf 385063) (lf 8855464088253328293964) (lf 385063) (lf 385063)) (node (lf 131956429430988) (lf 8191093033839028895752) (lf 131956429430988) (lf 131956429430988)) (lf 2007221) (lf 1008908581313708090))) (node (node (node (lf 1122313) (lf 8265096193911231774748) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1117024664284954724) (lf 483379) (lf 483379)) (node (lf 6241820701) (lf 8781695104366632828964) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 1237015) (lf 1008900881645305900) (lf 1237015) (lf 1237015)) (node (lf 55530505150531) (lf 1130514567211335702) (lf 55530505150531) (lf 55530505150531)) (lf 61029808136231) (lf 3211625)) (node (node (lf 1826971) (lf 8486421110491804434490) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1130507971886301232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16108085478) (lf 136351924568075)) (node (node (lf 860199) (lf 1026937269984641108) (lf 860199) (lf 860199)) (node (lf 102762974726246480931749908) (lf 8781695088973470040072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1711431637323710524) (lf 1026937273474383956))) (node (node (node (lf 94568470126724) (lf 8855446047466539712540) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228276263) (lf 1130494775062216712) (lf 4228276263) (lf 4228276263)) (node (lf 1843297) (lf 8191327237512327004198) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 7969714099905612644488) (lf 102266661847098) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15369543813) (lf 1130517866014703642) (lf 15369543813) (lf 15369543813)) (lf 7047274597) (lf 3473779)) (node (node (lf 123705863938201) (lf 1035930175722438714) (lf 123705863938201) (lf 123705863938201)) (node (lf 112713566560397) (lf 1130514570432561222) (lf 112713566560397) (lf 112713566560397)) (lf 132506789224625) (lf 16643866635)) (node (node (lf 58827831894059) (lf 1117019165652992084) (lf 58827831894059) (lf 58827831894059)) (node (lf 122609976533143) (lf 8781650055176219508748) (lf 122609976533143) (lf 122609976533143)) (lf 17249018097) (lf 16644243546)))) (node (node (node (node (lf 1597573) (lf 8264916049926136627228) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 1117024663345430614) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 136903762043033) (lf 8191210135125922136086) (lf 136903762043033) (lf 136903762043033)) (lf 3178765)) (node (node (lf 10134659219) (lf 136351522848812) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 1130507969470382092) (lf 4094124077) (lf 4094124077)) (node (lf 6778806307) (lf 8560289168072744091736) (lf 6778806307) (lf 6778806307)) (lf 3473749)) (node (node (lf 33537319477275) (lf 1035945574119817302) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027382921) (lf 1130514568150859812) (lf 14027382921) (lf 14027382921)) (lf 13355938164155175485482) (lf 102264782405639)) (node (node (lf 125905692565667) (lf 8486457149184428113996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (lf 2056403) (lf 117659825012822))) (node (node (node (lf 11074084997) (lf 7896044218846057807900) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 8855464099248444571744) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287955624935450) (lf 8560145022098342395936) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195163)) (node (node (lf 117108525703317) (lf 8412670155297269645356) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033730115) (lf 1130514567077117972) (lf 5033730115) (lf 5033730115)) (lf 128108474425509) (lf 3490145)) (node (node (lf 121506572181645) (lf 125356406030436) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044953874094915720) (lf 1130531060959739942) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 15906676909) (lf 116560312827915)) (node (node (lf 1368226) (lf 1117019165116121164) (lf 1368226) (lf 1368226)) (node (lf 6107619411) (lf 6494001586253917896712) (lf 6107619411) (lf 6107619411)) (lf 136356019618006) (lf 1080966175351767098))) (node (node (node (lf 106507) (lf 1117009266290098204) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 136355548889194) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 8191210143922015158310) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 14429659287) (lf 1117018063456993324) (lf 14429659287) (lf 14429659287)) (node (lf 55531042021381) (lf 1103509462121775126) (lf 55531042021381) (lf 55531042021381)) (lf 128108608643271) (lf 3457387)) (node (node (lf 999903581619568790) (lf 954865381624414266) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1679437) (lf 999895882152001584) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 136353669611531)) (node (node (lf 860197) (lf 136353669660756) (lf 860197) (lf 860197)) (node (lf 9003002018649834406036) (lf 8559964867118130970636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105589) (lf 136353670168660))) (node (node (node (lf 918828892453707908) (lf 1035913683316555804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1396149972701069334) (lf 1130512367248523272) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 53332287299617) (lf 8781695105466144456742) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 972865490711117960) (lf 112162266366028) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125908377182341) (lf 1130493677161185312) (lf 125908377182341) (lf 125908377182341)) (lf 132506789404901) (lf 3219847)) (node (node (lf 2885984291) (lf 8412724206189379584058) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132676) (lf 1130534361642156102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818463007429755056) (lf 963856092365504540)) (node (node (lf 90068884532267569981440010) (lf 1026938369496268886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9076798002144061571222) (lf 8560027921910960783380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585) (lf 1080987066072694880)))) (node (node (node (node (lf 106663500726404) (lf 918833290499686428) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292645) (lf 1080987063388209242) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711885013) (lf 8191264178321450680342) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 12013723795) (lf 8264979109117012951084) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 999876090942701580) (lf 516155) (lf 516155)) (lf 15504023779) (lf 3490135)) (node (node (lf 18143888187405) (lf 123157382692954) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638077637) (lf 1130496976098770982) (lf 15638077637) (lf 15638077637)) (lf 7315742797) (lf 10201284619)) (node (node (lf 125905692565637) (lf 1008918473160212556) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396644407632502292496) (lf 6124994647185017716744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1728691) (lf 126455918035046))) (node (node (node (lf 13221601413) (lf 837755299711893532) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117019166458298464) (lf 4228243495) (lf 4228243495)) (node (lf 6510321755) (lf 6494001601647080685604) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 99516339626117) (lf 963864884297777196) (lf 99516339626117) (lf 99516339626117)) (node (lf 13356277955) (lf 1130491477466808342) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 990878240020267148) (lf 1080990366486626406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 1130507971483648042) (lf 50033081294923) (lf 50033081294923)) (lf 62129856929895) (lf 125356405981195)) (node (node (lf 15436406946) (lf 963886874530332756) (lf 15436406946) (lf 15436406946)) (node (lf 14295916739) (lf 8560036922513145774088) (lf 14295916739) (lf 14295916739)) (lf 1153058410315284712) (lf 1008918476918358092))) (node (node (node (lf 1155085) (lf 8855401011470265925660) (lf 1155085) (lf 1155085)) (node (lf 134152566751380) (lf 138001460928574) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008927826794610844) (lf 7453376409769309945894) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359035)) (node (node (lf 119307280507029) (lf 1117024660526858284) (lf 119307280507029) (lf 119307280507029)) (node (lf 15369543875) (lf 1130493676758532122) (lf 15369543875) (lf 15369543875)) (lf 9076870068535266394310) (lf 3375473)) (node (node (lf 1297089471455658000) (lf 8855392020763685584954) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 51132727140421) (lf 1130512370872401982) (lf 51132727140421) (lf 51132727140421)) (lf 13577312605488510992432) (lf 16643735563)) (node (node (lf 7046832137) (lf 8855446078252865290324) (lf 7046832137) (lf 7046832137)) (node (lf 1761367) (lf 7231844329804901122060) (lf 1761367) (lf 1761367)) (lf 1941725) (lf 1035945572240769110))) (node (node (node (lf 1140957193) (lf 136349911695388) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 1130531058946473992) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890896033) (lf 8781650085962545086532) (lf 123709890896033) (lf 123709890896033)) (lf 3260747)) (node (node (lf 50031738724379) (lf 112162266497100) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736546106338197510) (lf 1130507970812559392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191) (lf 3441021)) (node (node (lf 11208532131) (lf 1117015865373229114) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 1130534361910591562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987) (lf 1080949682677350428)) (node (node (lf 12483657899) (lf 1008923971389489238) (lf 12483657899) (lf 12483657899)) (node (lf 1777753) (lf 8781695095570539806740) (lf 1777753) (lf 1777753)) (lf 3195139) (lf 1080989265095950436))))) (node (node (node (node (node (lf 548869) (lf 131951596798058) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 8855464093750886432854) (lf 33538393350187) (lf 33538393350187)) (node (lf 136903762043093) (lf 6494001593950499291158) (lf 136903762043093) (lf 136903762043093)) (lf 3285391)) (node (node (lf 5435957257) (lf 963869287847215148) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 1130491476795719692) (lf 105015911276715) (lf 105015911276715)) (node (lf 9445746397716005191840) (lf 8781650087062056714310) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490125)) (node (node (lf 10404369013426299748362) (lf 1035944474608189524) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15503909063) (lf 1130525562998865952) (lf 15503909063) (lf 15503909063)) (lf 16712081641) (lf 3408255)) (node (node (lf 12013854883) (lf 1080966172667363386) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 1130534362850115672) (lf 7449747535) (lf 7449747535)) (lf 2007251) (lf 1008900884732313644))) (node (node (node (lf 1409392645) (lf 1026919681556774940) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 1080990361923141722) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930329) (lf 6125039693076896153626) (lf 136904298930329) (lf 136904298930329)) (lf 3195157)) (node (node (lf 99516071190675) (lf 8412634126500250615852) (lf 99516071190675) (lf 99516071190675)) (node (lf 12752126112) (lf 1130488178797658132) (lf 12752126112) (lf 12752126112)) (lf 1876069) (lf 3473755)) (node (node (lf 88521223397525) (lf 16644472922) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638143185) (lf 1130514568285077542) (lf 15638143185) (lf 15638143185)) (lf 7315693645) (lf 1035913683047514123)) (node (node (lf 1026919682161262724) (lf 1117015866581188684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16174948557) (lf 6125039683181291503624) (lf 16174948557) (lf 16174948557)) (lf 2040053) (lf 954865385785163834))) (node (node (node (lf 188423) (lf 1117004868243521564) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 1117019166726733924) (lf 16174686381) (lf 16174686381)) (node (lf 6510321741) (lf 8560081973902582349860) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 7822122132367603810436) (lf 1008900880974168108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15235375299) (lf 1130500273559961622) (lf 15235375299) (lf 15235375299)) (lf 61029942616135) (lf 3408231)) (node (node (lf 1826977) (lf 918836584605384762) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 1130525563669954602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960527) (lf 16644472839)) (node (node (lf 401447) (lf 8855401042256591503444) (lf 401447) (lf 401447)) (node (lf 48933972254741) (lf 7674755336560062316552) (lf 48933972254741) (lf 48933972254741)) (lf 958525) (lf 136353133297740))) (node (node (node (lf 81000834017446539126980612) (lf 136349911564316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516135) (lf 1130491476527284232) (lf 516135) (lf 516135)) (node (lf 6376087639) (lf 8191291208715307974694) (lf 6376087639) (lf 6376087639)) (lf 3522875)) (node (node (lf 119307280490633) (lf 1008908583192756282) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369609413) (lf 1130511268944838682) (lf 15369609413) (lf 15369609413)) (lf 9076870067985174806694) (lf 3359091)) (node (node (lf 1319065) (lf 8486466146488078221370) (lf 1319065) (lf 1319065)) (node (lf 121510062301387) (lf 1130531062570352702) (lf 121510062301387) (lf 121510062301387)) (lf 132507192074417) (lf 126450951569419)) (node (node (lf 58827026571307) (lf 1117018066141347924) (lf 58827026571307) (lf 58827026571307)) (node (lf 12617996333166656897094) (lf 8560145011103226118156) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 25636356158) (lf 126454038577242)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 1117019165787209814) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709622509721) (lf 8781397859094644441110) (lf 123709622509721) (lf 123709622509721)) (lf 3178761)) (node (node (lf 1812111379) (lf 1035926881885274156) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 1130494775330652172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 8781695125257353756746) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 1286173) (lf 117659824504918) (lf 1286173) (lf 1286173)) (node (lf 15637995717) (lf 1130496975964553252) (lf 15637995717) (lf 15637995717)) (lf 13355938164705535475754) (lf 3539327)) (node (node (lf 1351717) (lf 954875277229064268) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1130534363923857512) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 102266662223930))) (node (node (node (lf 4630814725) (lf 136351522717724) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 136355548889178) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 8560027928508030550048) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 117110136283283) (lf 7896161321232462676012) (lf 117110136283283) (lf 117110136283283)) (node (lf 17181311136) (lf 1130500273425743892) (lf 17181311136) (lf 17181311136)) (lf 107598678058756990325784612) (lf 3375457)) (node (node (lf 121506572230805) (lf 1080987067951743072) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044953874766020804) (lf 1130525563401519142) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16175177933) (lf 1035922479140667403)) (node (node (lf 6912598055) (lf 1117018065604477004) (lf 6912598055) (lf 6912598055)) (node (lf 1728595) (lf 8560027915313891016712) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 1026922979823222842))) (node (node (node (lf 1188959098322862084) (lf 8412670146501176623132) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 417827) (lf 1080990361923174502) (lf 417827) (lf 417827)) (node (lf 6241755165) (lf 8191147093527231856678) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 5838659603) (lf 1117015864433705004) (lf 5838659603) (lf 5838659603)) (node (lf 55531042021443) (lf 1130517865746268182) (lf 55531042021443) (lf 55531042021443)) (lf 13208364209916567371814) (lf 3359083)) (node (node (lf 1564823) (lf 918836585679126586) (lf 1564823) (lf 1564823)) (node (lf 1671371) (lf 1130512369932877872) (lf 1671371) (lf 1671371)) (lf 1966319) (lf 1035940071326973963)) (node (node (lf 7046750217) (lf 1035944469373599828) (lf 7046750217) (lf 7046750217)) (node (lf 119311307415701) (lf 6124985642184786214924) (lf 119311307415701) (lf 119311307415701)) (lf 2105595) (lf 1035944472729141332))) (node (node (node (lf 112160656171140) (lf 1117015863359963164) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228276247) (lf 1130496974085505032) (lf 4228276247) (lf 4228276247)) (node (lf 53332690018385) (lf 8560262118987189125158) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 972865490711134356) (lf 1080966177230815290) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377247941) (lf 1130525562596212762) (lf 125908377247941) (lf 125908377247941)) (lf 7584161895) (lf 3252619)) (node (node (lf 15100813469) (lf 102261695660090) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849485) (lf 1130517868967493702) (lf 121509793849485) (lf 121509793849485)) (lf 9445818464107210014928) (lf 136355548889099)) (node (node (lf 90067113590792198824411146) (lf 1080980466318524500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804116066455) (lf 8781695091172493295628) (lf 135804116066455) (lf 135804116066455)) (lf 17249018081) (lf 1026943870544150624)))) (node (node (node (node (lf 1335443) (lf 8486276978811053899804) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1026943867054456922) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101272277) (lf 8560145016600784257046) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 10403094675) (lf 7822257251347178405932) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 1130512367516958732) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 8781695132953935151192) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 51129505521691) (lf 117659824635990) (lf 51129505521691) (lf 51129505521691)) (node (lf 14564253833) (lf 1130525563267301412) (lf 14564253833) (lf 14564253833)) (lf 1941613) (lf 102264782405643)) (node (node (lf 125906229436579) (lf 954875278302806092) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750412365) (lf 6124949611188743929864) (lf 53331750412365) (lf 53331750412365)) (lf 2056371) (lf 12080840794))) (node (node (node (lf 13221568645) (lf 837755298638151708) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1117018066946654304) (lf 3154468903) (lf 3154468903)) (node (lf 12765561280206010400794) (lf 8560181050895361425440) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244315)) (node (node (lf 99516071190661) (lf 8486457131592242069548) (lf 99516071190661) (lf 99516071190661)) (node (lf 5033746499) (lf 1130525562193559572) (lf 5033746499) (lf 5033746499)) (lf 130307766132901) (lf 3514795)) (node (node (lf 720662262378037388) (lf 1080989266974998628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1044953874766020744) (lf 1071947978631921702) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 15906480301) (lf 117659824472075)) (node (node (lf 15436406946) (lf 1080976068272013388) (lf 15436406946) (lf 15436406946)) (node (lf 5839151123) (lf 7010510420318724866056) (lf 5839151123) (lf 5839151123)) (lf 136905775456473) (lf 136351925338170))) (node (node (node (lf 221195) (lf 963856088204754972) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 137998105485324) (lf 12550824099) (lf 12550824099)) (node (lf 14832804045) (lf 8560145025396877279270) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 117657945956498) (lf 1117019162968637484) (lf 117657945956498) (lf 117657945956498)) (node (lf 11953940561512599404548) (lf 1130531059885998102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 135805726957799) (lf 3506539)) (node (node (lf 1318945) (lf 8265096210403906191418) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 1130525564072607792) (lf 44535388921925) (lf 44535388921925)) (lf 62129856913489) (lf 1035945568885194763)) (node (node (lf 7046733833) (lf 8412724220483030745172) (lf 7046733833) (lf 7046733833)) (node (lf 9002984002601856041108) (lf 6125012663782550487052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105581) (lf 117657945456726))) (node (node (node (lf 385041) (lf 8855473069064303984668) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 1130514566271811592) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 8560145030894435418160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743)) (node (node (lf 1269787) (lf 1008918478797406284) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 1130494776672829472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835916005) (lf 3375485)) (node (node (lf 2886000675) (lf 8486511182484352008250) (lf 2886000675) (lf 2886000675)) (node (lf 8117504253868195217548) (lf 1130517869235929162) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958563) (lf 1008892088639291420)) (node (node (lf 102815948431523) (lf 117654858448982) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076770979996205891734) (lf 8560036929110215540756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105569) (lf 136354475475040)))) (node (node (node (node (lf 872488965) (lf 954862087518715932) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 136354475016282) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368537) (lf 8191327228716233981974) (lf 14564368537) (lf 14564368537)) (lf 3162383)) (node (node (lf 14161207443) (lf 8486340038001930223660) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1130525561656688652) (lf 1564859) (lf 1564859)) (lf 15369789635) (lf 3342681)) (node (node (lf 85837127537679366701088780) (lf 125356405981274) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14027366537) (lf 1130500274633703462) (lf 14027366537) (lf 14027366537)) (lf 7315742765) (lf 123155503644683)) (node (node (lf 125906229436549) (lf 1026932871938129996) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396716465226540220432) (lf 6493929528659879837704) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 9224480056518695862450) (lf 12080840810))) (node (node (node (lf 11074183301) (lf 1116994972638724124) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1080987063388291168) (lf 7449468967) (lf 7449468967)) (node (lf 6241869909) (lf 7010510435711887654948) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 117108525670533) (lf 8265105209906579554348) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 1130493676490096662) (lf 13624713411) (lf 13624713411)) (lf 9003056068993060733092) (lf 3457381)) (node (node (lf 990879889489035404) (lf 136354878357606) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 50032947060803) (lf 1130511270018580522) (lf 50032947060803) (lf 50032947060803)) (lf 7584211051) (lf 126455917625355)) (node (node (lf 3288653861) (lf 8265105231896812109908) (lf 3288653861) (lf 3288653861)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (lf 1153058410315284696) (lf 1026932875427872844))) (node (node (node (lf 42334217674757) (lf 1117010365801742364) (lf 42334217674757) (lf 42334217674757)) (node (lf 1098977826827436180) (lf 138003608412254) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 8191246172719034187814) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 88520954929289) (lf 918836590645182522) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747289283) (lf 1130494776270176282) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266394278) (lf 3408241)) (node (node (lf 158336117121040) (lf 1117009268303364154) (lf 158336117121040) (lf 158336117121040)) (node (lf 44535388872717) (lf 1130514569895690302) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510795824) (lf 1035951066443415563)) (node (node (lf 860169) (lf 1117015867118059604) (lf 860169) (lf 860169)) (node (lf 52232775721031) (lf 8560027917512914272268) (lf 52232775721031) (lf 52232775721031)) (lf 1153058959936815324) (lf 1080981568514555990))) (node (node (node (lf 2214731789) (lf 1117024659453116444) (lf 2214731789) (lf 2214731789)) (node (lf 11584834534455804051498) (lf 1130534357481406472) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622460577) (lf 8560199086184591867974) (lf 123709622460577) (lf 123709622460577)) (lf 3293515)) (node (node (lf 50031738707987) (lf 136353133527116) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736550504854511622) (lf 1130511269347491872) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16712016103) (lf 3473789)) (node (node (lf 11476967587) (lf 1117018064396517434) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898083468) (lf 999913474338046032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1666395640378834994) (lf 136349912072220)) (node (node (lf 102266125508770) (lf 8855446079352376918102) (lf 102266125508770) (lf 102266125508770)) (node (lf 53332287348821) (lf 8560009908611962896406) (lf 53332287348821) (lf 53332287348821)) (lf 3219847) (lf 136354743910500))))) (node (node (node (node (node (lf 286739) (lf 16644243562) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 1117018066275565654) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441764505) (lf 7969741119849947774998) (lf 119311441764505) (lf 119311441764505)) (lf 3293443)) (node (node (lf 3288604689) (lf 98967589961772) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 738667312554737676) (lf 105015911276699) (lf 105015911276699)) (node (lf 9445746397716005126304) (lf 8781695123058330501190) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178833)) (node (node (lf 12550643867) (lf 116560313008212) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044291) (lf 1130531060557086752) (lf 127008023044291) (lf 127008023044291)) (lf 1117024664621465828) (lf 3441023)) (node (node (lf 15235080355) (lf 136351924961338) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1130531064717836382) (lf 5302214727) (lf 5302214727)) (lf 2007219) (lf 1026915283241828396))) (node (node (node (lf 2483134469) (lf 1035926880811532316) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 136354877718618) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711884953) (lf 7231844337501482516506) (lf 16711884953) (lf 16711884953)) (lf 3227925)) (node (node (lf 117108257235091) (lf 918828889097732140) (lf 117108257235091) (lf 117108257235091)) (node (lf 17181425840) (lf 1130491477332590612) (lf 17181425840) (lf 17181425840)) (lf 57731139018789) (lf 3490139)) (node (node (lf 88521223397517) (lf 1026943872423198816) (lf 88521223397517) (lf 88521223397517)) (node (lf 14564335753) (lf 1130517866820010022) (lf 14564335753) (lf 14564335753)) (lf 7315693613) (lf 136349911056395)) (node (node (lf 1026919682631049348) (lf 8486529206778466173004) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 132506252353741) (lf 6125057697579801018376) (lf 132506252353741) (lf 132506252353741)) (lf 2007269) (lf 963872585039921210))) (node (node (node (lf 319495) (lf 7896161312436369653788) (lf 319495) (lf 319495)) (node (lf 16107577516) (lf 1080989262411546724) (lf 16107577516) (lf 16107577516)) (node (lf 6510321693) (lf 8191264186018032074788) (lf 6510321693) (lf 6510321693)) (lf 3326241)) (node (node (lf 7822230218758660702340) (lf 94565114265644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8338874188302428700867) (lf 1130507970141470742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616103) (lf 3424615)) (node (node (lf 1269911) (lf 8265060181606887161914) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 1130531061228175402) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960495) (lf 16644472843)) (node (node (lf 3288653833) (lf 1117010369559838804) (lf 3288653833) (lf 3288653833)) (node (lf 102762974726248130400632900) (lf 8781587002582412951560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 892989) (lf 116558433828948))) (node (node (node (lf 112710479093893) (lf 8412724189696705167388) (lf 112710479093893) (lf 112710479093893)) (node (lf 516119) (lf 1130493675550572552) (lf 516119) (lf 516119)) (node (lf 15101321431) (lf 8560226090190170095654) (lf 15101321431) (lf 15101321431)) (lf 3350935)) (node (node (lf 119307817394313) (lf 1026922981702271034) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369674949) (lf 1130512368456482842) (lf 15369674949) (lf 15369674949)) (lf 1908841) (lf 3391859)) (node (node (lf 1843361) (lf 8855401027962940342330) (lf 1843361) (lf 1843361)) (node (lf 114912724082829) (lf 1130534361105285182) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809) (lf 1080990361923141643)) (node (node (lf 58826892337187) (lf 1035944469642133588) (lf 58826892337187) (lf 58826892337187)) (node (lf 12617996333166656897046) (lf 8560172032700990390284) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 210014103650366) (lf 10201415770)))) (node (node (node (node (lf 1204357) (lf 7895981168451274506268) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 1080981565830152278) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711885015) (lf 8560081966206000955414) (lf 16711885015) (lf 16711885015)) (lf 3211529)) (node (node (lf 1812127763) (lf 98967590092844) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998013082) (lf 1130496974353940492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6913040483) (lf 8781650092559614853200) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 18143888236565) (lf 1008923976355545174) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277897) (lf 1130507971080994852) (lf 13356277897) (lf 13356277897)) (lf 13355938164705535279146) (lf 12080840711)) (node (node (lf 6778363941) (lf 8265096220299510841420) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 2023603) (lf 112162266873932))) (node (node (node (lf 9463472261) (lf 7527109337371195686940) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 8486529217773582450784) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955625001034) (lf 8560036935707285307424) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326231)) (node (node (lf 86321931657349) (lf 954857685043019820) (lf 86321931657349) (lf 86321931657349)) (node (lf 1597507) (lf 1130507970007253012) (lf 1597507) (lf 1597507)) (lf 107598678076771388835266596) (lf 3408225)) (node (node (lf 121506572230797) (lf 136354475704416) (lf 121506572230797) (lf 121506572230797)) (node (lf 972891882010476680) (lf 1044926380867649574) (lf 972891882010476680) (lf 972891882010476680)) (lf 16175177901) (lf 136350984929291)) (node (node (lf 843815) (lf 1035940071595622476) (lf 843815) (lf 843815)) (node (lf 5839167571) (lf 8781388844198808289288) (lf 5839167571) (lf 5839167571)) (lf 16712130775) (lf 1035930179077980218))) (node (node (node (lf 10268778629) (lf 8486457122796149047324) (lf 10268778629) (lf 10268778629)) (node (lf 12550840499) (lf 136354877751398) (lf 12550840499) (lf 12550840499)) (node (lf 15101305045) (lf 8560081975002093977638) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 1252047976952643590) (lf 1026915280154820652) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 55531042086981) (lf 1130525562327777302) (lf 55531042086981) (lf 55531042086981)) (lf 13208337187768711561254) (lf 3391851)) (node (node (lf 1826967) (lf 1117004870256787514) (lf 1826967) (lf 1826967)) (node (lf 13691871426) (lf 1130514568956166192) (lf 13691871426) (lf 13691871426)) (lf 16108085478) (lf 136353132675083)) (node (node (lf 401445) (lf 116555346821204) (lf 401445) (lf 401445)) (node (lf 121510330671253) (lf 6124994649384040972300) (lf 121510330671253) (lf 121510330671253)) (lf 2056429) (lf 116558433960020))) (node (node (node (lf 112161729912964) (lf 8486529180390187106332) (lf 112161729912964) (lf 112161729912964)) (node (lf 3422871575) (lf 1130507969201946632) (lf 3422871575) (lf 3422871575)) (node (lf 53332690018337) (lf 8560289140584953397286) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 972861642219094152) (lf 136351925567546) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 1130531060154433562) (lf 117111747289221) (lf 117111747289221)) (lf 7584161893) (lf 3449251)) (node (node (lf 15100813465) (lf 1080966172667232314) (lf 15100813465) (lf 15100813465)) (node (lf 114912724033677) (lf 1130525565549002822) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014896) (lf 98966516727836)) (node (node (lf 90068884478223274941366282) (lf 136353669791828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571270) (lf 6125012668180596998164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593) (lf 1035951069798908000)))) (node (node (node (node (lf 1597587) (lf 1116987276057215004) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1035951066443415642) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 136904298930389) (lf 8781505945485701529622) (lf 136904298930389) (lf 136904298930389)) (lf 3244301)) (node (node (lf 12013707411) (lf 7896044227642150830124) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 1130514566540247052) (lf 4094009373) (lf 4094009373)) (lf 6913024067) (lf 3359063)) (node (node (lf 15944730714125) (lf 1080981570393604182) (lf 15944730714125) (lf 15944730714125)) (node (lf 15637995657) (lf 1130531060825522212) (lf 15637995657) (lf 15637995657)) (lf 7584194667) (lf 116558433779723)) (node (node (lf 99517413499013) (lf 1117009269511323724) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 5682263782215928414216) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 123157383151712))) (node (node (node (lf 10000375941) (lf 8264979100320919928860) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1035951066711900256) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287405265141786) (lf 8191264183819008819232) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083)) (node (node (lf 117108257235077) (lf 954857686116761644) (lf 117108257235077) (lf 117108257235077)) (node (lf 5570650179) (lf 1130534358286712852) (lf 5570650179) (lf 5570650179)) (lf 128108474179749) (lf 3375461)) (node (node (lf 990879889489084564) (lf 136354744139876) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874766004360) (lf 1130534359494672422) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1080994217999302828) (lf 12080332811)) (node (node (lf 15436406946) (lf 136353132920908) (lf 15436406946) (lf 15436406946)) (node (lf 6107586579) (lf 7674593206973476683784) (lf 6107586579) (lf 6107586579)) (lf 141303956185305) (lf 954875281389813836))) (node (node (node (lf 352267) (lf 8412679153700431380508) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 137999716098084) (lf 12550824083) (lf 12550824083)) (node (lf 14832803997) (lf 8191237165519779430438) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 88520954929301) (lf 1080958476085968940) (lf 88520954929301) (lf 88520954929301)) (node (lf 13758931139) (lf 1130534358420930582) (lf 13758931139) (lf 13758931139)) (lf 131407277777063) (lf 3539307)) (node (node (lf 158331889221648) (lf 8412670162993851039802) (lf 158331889221648) (lf 158331889221648)) (node (lf 44535388921869) (lf 1130531061630828592) (lf 44535388921869) (lf 44535388921869)) (lf 62129856716849) (lf 136353803845643)) (node (node (lf 401417) (lf 8486511196778003169364) (lf 401417) (lf 401417)) (node (lf 9003002017000365523092) (lf 7231817308207136849932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105565) (lf 1008923974476496982))) (node (node (node (lf 647215) (lf 1117019161894895644) (lf 647215) (lf 647215)) (node (lf 33539064422427) (lf 1130517864806744072) (lf 33539064422427) (lf 33539064422427)) (node (lf 12986944728738600517664) (lf 8191327250706466537534) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342663)) (node (node (lf 32437539397651) (lf 1026932877306921036) (lf 32437539397651) (lf 32437539397651)) (node (lf 1630279) (lf 1130496975696117792) (lf 1630279) (lf 1630279)) (lf 15638257893) (lf 3391869)) (node (node (lf 3422904355) (lf 1008908578226700346) (lf 3422904355) (lf 3422904355)) (node (lf 8707800064226900869260) (lf 1130525565817438282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091) (lf 1026906487148806172)) (node (node (lf 102266125508770) (lf 136353803878486) (lf 102266125508770) (lf 102266125508770)) (node (lf 9076798002144061472918) (lf 8560145015501272629268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371) (lf 1035953268822163556)))) (node (node (node (node (lf 1409359877) (lf 963869286773473308) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 1035953265466703962) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762026649) (lf 8560262110191096102934) (lf 136903762026649) (lf 136903762026649)) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 1116994973712465964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243169) (lf 1044912087216488460) (lf 12819243169) (lf 12819243169)) (lf 15369789603) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 126455917625434) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638143173) (lf 1130507971215212582) (lf 15638143173) (lf 15638143173)) (lf 7584194661) (lf 126454038577163)) (node (node (lf 810742502000967812) (lf 112157300310092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12396716473473078771728) (lf 8559964864919107715080) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007157) (lf 131953476173936))) (node (node (node (lf 13221666949) (lf 918820091930968092) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 136354475098208) (lf 7449600047) (lf 7449600047)) (node (lf 6241869901) (lf 8191102056431446442020) (lf 6241869901) (lf 6241869901)) (lf 3178785)) (node (node (lf 117110136348821) (lf 8412679162496524402732) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624729795) (lf 1103473178237517846) (lf 13624729795) (lf 13624729795)) (lf 9003074083391570215076) (lf 3506533)) (node (node (lf 1319067) (lf 131953475846250) (lf 1319067) (lf 1319067)) (node (lf 58829979623499) (lf 1130512369530224682) (lf 58829979623499) (lf 58829979623499)) (lf 7584211047) (lf 12080463879)) (node (node (lf 319525) (lf 8412679184486756958292) (lf 319525) (lf 319525)) (node (lf 14430134467) (lf 7674611221371986198536) (lf 14430134467) (lf 14430134467)) (lf 1121531563521933528) (lf 1035940074682630220))) (node (node (node (lf 42334217805837) (lf 1008892084881145884) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152566636692) (lf 1130480481410842632) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690034775) (lf 8191264187117543702566) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 119307280507017) (lf 954865387664212026) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907840311491) (lf 1130496975293464602) (lf 125907840311491) (lf 125907840311491)) (lf 8781695141208057757862) (lf 3441009)) (node (node (lf 10805813401) (lf 963872580879171642) (lf 10805813401) (lf 10805813401)) (node (lf 51132727140365) (lf 1130517868430622782) (lf 51132727140365) (lf 51132727140365)) (lf 13577312604388730732592) (lf 136354475016203)) (node (node (lf 10920940892388130586632) (lf 8486529211176512684116) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 52232775720983) (lf 8191102043237306908684) (lf 52232775720983) (lf 52232775720983)) (lf 7449862207) (lf 136353804386390))) (node (node (node (lf 5435957261) (lf 837768498280611884) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051482) (lf 1130484879725854732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 141302345375905) (lf 8781560015069509140550) (lf 141302345375905) (lf 141302345375905)) (lf 3375437)) (node (node (lf 10404224881745549475850) (lf 116560312877140) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98531217821735768159698950) (lf 1130512368859136032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136905372803301) (lf 3506557)) (node (node (lf 12013838499) (lf 1035930175990972474) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 1130525566220091472) (lf 5436465227) (lf 5436465227)) (lf 2023669) (lf 98967590469676)) (node (node (lf 12483649698) (lf 1117015867252277334) (lf 12483649698) (lf 12483649698)) (node (lf 189122443157590) (lf 6125057705276382412822) (lf 189122443157590) (lf 189122443157590)) (lf 3227907) (lf 126454038610022))))))
set_option maxRecDepth 524288 in
private def p24931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaaa6c0c5670a9920ee6be85c30b7a0a642e681471b0220ec085814b027e003c04a8acf05562aec55185df02362b5c540854d048a01aa6c0c1471afa170c4b685bd053217442e68d81024a0aac0a58acf0bbe118456b89771b0715342b384869b03170c2c0859504b623aa6bfc30507f135f613385bd8b7a17346be8ae3027e0aa26bec149029a2ae41348d1715b916f62c0859504b216042c485cd0f3a24844a085bd0826109448a892b076611946b88ca11af71c14350c6f90d4135e614c82a88d371a6c35a870a8d1f1be43474d778b9a0aa26bac35116b935ce0ff8b3a9ae3118c2f24d6f96ba0e2c5b34d6d8b9a0a9a6b5c24b053609fa6afcadf0a122ba265cccb914c52a9e1c683891abd2a965538aa514fe043c5414aa5823604445524aa7954e2b6408b8a849ad313ec2b94d6783de01e40f5864a9acb2d0466c8b3e9ac70d341b38353003a018a6b0c6ed0c2129ce53a8cd914e5356e02a8d5a9abb357402280cf07b60574235846908c62cb26afcb2519b22c8a6aec08f1ab5196e381865a9ab7052456e436799b20d3454a836716d935661ef89f48c2b1bcc30a4d5795ba2ba42658cd915cd32be2be85cb195e1b926aac5e50e03172c65787009aa7327c35b4d518956348e2be8d230d6d353e01c806a9a9b05b41564d4b822201e40318d498c3a1bc43094d47805e01aa6a2c5c30a7a25fa6a1c5d1005e00c409d4d4187160e3c5b54d3f8cee182603c86090c4534f637686729a77011c0248b229a730ad41f182fe9a6f132c17d4d3587160e3c5a78cd9169934ce28482b508560d2a698ccd916dd34be047814915bd34b601880509a5717341584d298dda18aa693c3e313e9343e2848aca917b015402b8ade826304c468e4605808a22f22fec6050c190ac60a182ac83c7173c2e181e30bfa19ec158822716d3060c0ff402d82e6015c1b7836716d22dec01682b30019180626182fe856317f433d829f16122c640e981d1171a29f41948323062e0cac5c18b6916e62e140448381056211cc02481b90986057417d86010c7d19ee33d85fd8bfa078c10f8b591a2e343a06ec0dd00a118de2e682ac8bfb2a840f1866f053e2c2403e80531a4e2d2431b8151029a05245c58ad715e204440228d1b0bfa01e411a81b3166d18de55081e30cde0a7c584814915e204446938b490b9e08ac0bd8b37046a011c00c807d00a605440a6835117162b5c5bd8d1b011e10ac31b4d2783c619bc2e1821b03fe060c33dcb37037e2c62337c5cf0b8608a4116817d03fd1806378866e8bf30e0402480790c3a18842fc86010d0e19cc1cd845f05f118de08080790c6607ae379861e83c7050c0f58d211692015c5848151029a05245c58ad715e2346c55b808f03c601f40408089154229f45c1802f00de0d4c1b3836f16f62da421582b302020d1431b86d90cf5078e047804500ae170c2fe807903c6079407f896d0c6211842fc863f02b117f604780450bf93496302863e917b023c03c85fd8c3a187c31085f90bfa180431f86330c560564080845f019d1cae0ab80a30c821896379862483d722f43958d211692164c2c48151029a05240a18b8b15ae2bc404781eb16f633645b983f907c622ea691c7030dc934862e181fa9a3f0d9c1a648bd8ba217342c9858902a205340a4814317162bc4584846508c210ac55b8b7b19b20d341fc880f117a04e41b3848691331c14367c6f90d9d069e04481568343068400881a68c4f185c300862701451816378861c83d72bc45848ab71a3601542e885c30856231c44c81eb1022040409c81370c6618dc01b806f0bfa18141a9861f0cf60d1403c82b301122da41b78b82956f04340878111156e2a8468ec03700d5346e1c683891a332dcc66c8b7a9a2f05ec0d94d158e121b862ad860b8c161b82689c5cf0b2216040198035097d34462e885930b020b9c1e84d0f838a2cda686c5a905c611541e84d0b8b5210142de4187830a061c2ce4d098b4a106c27e85b89a07340c23b4cf38b4a17ac67946b188ee168c1d786b10d220f22683c0b10b4a093c12d4d058a0a15b2681c68f0df21aba680c0b3026d33fe2d483b9080e115c05983d299fb16bc2078cfb8bde33e62d285bc8dd31ba42be46918dde1a4267bc5a509f216b42dd46638d4e1ad43314cf58d1a1a7e381869e99e713e42dc4cf18b4a14142dc4cef82da122a676c3e50d1a1a5e381869699d7170c146828f04aa07e2674c5910b0632ca673c5e10ab2339638087030db5338e2d384b90bb60f42670c17f02fa0a4266fc29119bb05f40fc4cdb82860a9a66cc2bf06a1335e2d5825899ab035c04980c299a726b44dc84e9136517062f685c08523170c1484cd1849e0962667c5a1096233362e586bb0dde1bea665c17f03021672664c5af08d1331e2288378998b17bc2e04cc38b5a16fa660c45106f932fe21085c0997b16942e04cbb8de21a1a23fc0a507ef064400d43f187ee16341f8447b88fe11ec2ee4cb994ea10ac53c430b86160fc265bc3bf0782166c2c28259196b06740ca801a996711642ee4cb1887e0cfc28d842f0b961a7c657c7030de932b628d833f0a1d1ae637c86b899570844654c5cb0caa1b8c37e4ca78b26161429a8ca588a21772651c43f067e10d2650c43b0861327e3818700993b0eec1de801a9937060c0dd4c998876117c64bc3b3085d) (q (ReplayFast.packedGroup 6 0x50431b8d2b15f2177c1338ace95f32c240a08da315ad2bb60218b7719b20d445b782af05f50e466cb8391071e0514698423d99b22dda103c207195d06ee11e80790c421bb433981ba95b304545b48b3b1b6a22f4021802102e600340f782af0a1235d2553cd4116e60e1c5bd460996c6053c56345638c3a01e2118cd1f16b9071e6db8233167504562e68d5b029a05041558d5b0282071c57a80811b6a2b7402a82310086373c5968aa700f218743788687022a15342a98567073e2c9a0e3c563022a373c0e381cd16aa36345c345f98106021457c85671605158e2fc81150a9a14e46ad81411b9e36d40e381c1039a2c5c58e8ad916ae02042b1860907062d42304cdb5022a2c7402a8d5b028214e42a68b170462010c3048aec963b2b846c68aee962f366457c4aed822a15342a98d5b0282373c56c8b570ac60e7c5a84ad98a9a15442e885910b1217342e18d8d0ace138458b8487170233640fe847116f22d1c215827912d117e608a8d5b029a071c2fc423d87120e345ae8cd916b508c608a8d5b029a08f411d82310bf32d2c6c681cd16c908f608a8d5b029a2c7c11b823316362c746c681fd1666075458541159ab6053408a817582ea08f411f8b1e82eb2cdc11d8b66822b2b646ad8141029a373c2e18115166e2c245b38b8b02ea2d240ff817d03822c620bacdb515e201540218d1b00f2187c379864b0c6609e40ba81ed04022adc07f8103001200042158b7b19b20d345b983531a962a8468f85f91705045656c8d5b029a373c6da8115165a2d8c5768b21168a09e469b838b071e34c66988b769a6f2c845a281751b6a2bb402a804300f2187c31086f30dda192c33981f30a122ddc66c835116de0abc69b4b218b8607fc0be81c1162904566ad8141029a173408a82aa873710ac5a7411587222b646da8043022a16f456e839b117a2b7c6af80790a1233641a886211aae35f4573439b9b6a07f40e08ada822b356c0a0814d022a177c57d411587222b64021805500f2045430e86f10c26356c0a685df00aa170c59d81fb1b1e08046df8a92822b0e4456c804300aa01e431086ed0ce6187c37986790c9618cc30e86f10c26356c0a0814d022a33641a6835106a60abc1cd82bd0726347c6b98b211bae2a540888d62964301545908a8d004604440314dd7808634da6b9c0431ae50e6e6ad814d02820e44021805500f2187c37986330c9619e408a8351055e336431086ed0ce60e6c6b9caf51a6e2bfa1cdcd5b028205341c8804300aa01e430f86f30c66192c33c8115069a0d4c30e86f10d0e177c5af84710735045602a83910b86374c2ef8b1f1ae6296c5ae842b0a1225b40f78349069609dc13d81149ba7170c6e98afa9bab14244b64ad99ab605040a68dcf1b6a170c040808300f6021456c8afb160a2c2457c8a851606363c68f8af71ba72c0413c8509085625b26e8c083010a2b142b38acc9ab7356c0e48ac0822b14a400482b7057232bc08a81009b9f356c0a78ac1035e356c0a78ac1038e2b140e68ad51b1a36d455c8151158e070455e81fd158609e46e780550476051455d80810086374456b85910b12170c0f9897f0c9613943798cd90c3e2b2c1c580789ba3053c6ad8ac1038e2b140e68ad51b1a2b5c6da8ab902a22b1c0e08abd03fa2b0c02a823b028a2aec04080430a121514565807919b20d443108ac91afb0abc6be4dcf8b8605c40ba81ff158537360b08d4e9b2f0e2c1c78d969ab707246ad4dcb828a054457d46e78df21b9c2be4dc796c6050c5824dc1840207b26aecaed028a2b626adcd5b15ea050c6e04d5b808602046e3815103922cb455386371b962cdc6ad8b1b03fa07445854d5b9ab608e403c861d0c421bc4376863f0c5635726e5c54d0aca0774599463782aa18da6e4c2011a39371e1348dc09b8b023c02a863501fd35ce2e1817102ea35ca31ac6350c661bb4379862b0c82033c6e1c15907b611ac2344dc184ce2c7a6dfc01d022201826dec55116b136ee021804c9b73369c5b54db7846e08bc5a54db5827e05246bb4db3870e0e2c5b78b8b1b6313642a84daf8a122dda6d6c64102ad36ae11f8b489b53099c5ae4da7874a0d32300c043162633641a88b11055e0f8c17c41bb96ba33641a88b5b00320abc1f18601037536961338b3a9b47099c5b34da189b2367458881d516e1367e26181b4873f11c41cf4d9d89ae15426cdc3911a35366658385651611365e5808cd915fd15ae2b582469a4b01e4692815c83d7003403c81eb0bf536562b2854a9b27364c57841fd82fa07f26c9c279169136461a88b4e8cef188c17e86670ced363e2e1821d03f536362b2854c9a93352403c4d8b8de6187c03c4cbb80f20e7c65d861c9b132ce413c8b4a955b0b6c65a41fd8b86086c0fe4aa984f203fa53fc04300f6362200fc01d003e2aa453f8d4f15593626030804d1ac2185a6c3c27903d9361621d83b308be10c25b4c5c316d1197637c865c9a5334a43214d838c5a1b6433a82fc9afb1bb433982fa8c371a2c333861a9a9f087c6a74b2982d204da304c6090d1527ee0aa82a88c0f193c00686ab0c0d20ee56785df15ad16f641d829b0b7917f603c85fd009925de2e685d1090a16242c983f315822bd45968b2907be11bc4fd483b8b7a0a642e1896d1afa20ec55c8141029e2bb42ef846115e225dc2e885cd1b06) (ReplayFast.packedGroup 6 0x45788adf068608e403c40018006076c08a8b690b8603dc000820b12da0bf40a88b3b16ce06ec2a3c50916b90bf607b80010b86082c4b6883b03b60bdc6da85910b12054c0f185410a7a25ac4b784fb09b5082e07b80011076000c02182fd041605446e58dc5158d082e07b883b04ee076c6da811516d222f4021815303c6082c03c82390c5a13660478ac284170bf407b84d9011e082a17ec0f7107609dc0ed80f905fa054431685fa81ef20ec00181db05ee04545b485890b2605540a18145045e2cec5b381bb158e0fe41f18b5d0a1210ac4fa400181ee20ec001827703b636d408a8b69117a010c576800100f22b6417b85890b260fe40a9854703c500066da811516d222f4021861d0c3e1bc4379860d0c660404000804c95db03dc41d800304ee076c6da811516d222f402180fd09b201e43168ad982a219d659d823916cd18b608a8b691b6a010c0a981e304722b0c5a283e308562be45a0862d06a21b64157867505f12b163048dc315f1136631086ed0c561874378863f1076000c0ab84d8841720ec13b8115159e10ac1058aca9077000c13b81db1b6a04545b488bd0086032c0a6860916762d9c11c80790c3e1bcc33c81bb1a662d720ddcdb5022a2da445e82770086000c0ed8b67167608e4105807881ef000c0ed82f71b6a04545b488bd008616242c980fb01ee20ec0aa8141028605141178ac707f22cec5b383e3047227d428481ba90770bf40a881db05fa078c0a682f7022a2da42c4859307f217ec2a3c23915862d141f1854713e917ee17e814d038e0454086800304ee36d45b488bd008601e431086ed0c56136408885fb15f20f8c54e8d4f03a22c522fdca811a9e074455e44d9808608bc55d83e3019d0bf6086800304ee076c0e38db5022a2da445e804316762d9c57d8239021e044403c8aaf1526187c6a78d1d0de62c3c10085fb0c962b62001c27703b636d408a8b69117a010c1c480790c3e1bcc3198343000605040a282fd117a1364082808f107513666c9827909b118062e885cf00d601c4009803b06a20dca17fcdb5022a2da445e81ed03e205cc58c8b150a12180217ec11503b636d45b488bd04ee010c1c480790686000c0b38db5022a2da445e82770086076c1c480790c421bb433981b909860bf423282fe951313645a4434384ee076c08a863704170d0c1a840039b6a04545b488bd04ee010c0ed838900f21874378863f0006082c2fec15715ed082e0018db5022a2da445e82770086076c1c480790c3e1bcc3198279041603fa00fc3530699000e0018db5022a2da445e82770086076c1c480790c3e1bcc319801f04f20414105c0091589007e0868db5022a2da445e82770086076c1c480790c3a1bc430681c715ee04445478d4f161a00840264003821a36d408a8b69117a09dc02181db071201e430f86f30c96071c12080fb15da082c2fe80030042007c5868a891b9207b22fecdb5022a2da445e82770086076c1c485fc962f2b0c5408abd1a3a2c1e0b98dc095f3010c067420b82222bdc5798173041607b2576cd1702292b166da811516d222f413b804303b60e2403c86210dda19cc17d84c3037129660bc81770cef14a46574637822a2da46da86238b7a357c578434b8a120d2a26cc5df16890e2611b8daa868718843768673055e00640218d9f05f509de0ed82f7022a2da46da8043071e0e341c08aa715e22d240f18b8b1706347c5b38145029e2a8413c8b0915ae04446e241db85ee071c08a804b0a9a36742b381db070e0e045ba8351057a0cc20edc1c70a9a159c2a98551098604546ce8db516d222f402181db03ba2d1c5c0823700f209dc310839d0dda0d4c339834d05f60ad45bc42ff80860bf417d83db056a11a457642778d121a2c37686670ce6188c17d8079055e0ad411b8351168108ce2388cba83b704546ce8db503b6077457741db8aa2130c08a8d9d03ba2d940a6815115aa076c5c3422f9b96371a0edc08f008608ba0e3c1c703b634ac5a5422f87c6360c06741db822a071c2e685cf03b634d45ac854d1b3a36c42b98b4d070e369c5a741db822a2da40e38b39046e36d4570827914b222f402185c300f2187c37986330c9619e40ed8b4d19b22d3c1038db116b214244b681f303e20d1c214842d000e05e40bb852901fe0a5c6574207846e09e4004800b020a0d0c0f941db9b6a04545b488bd038e2ce411b804300f21884376867303b62d5c10382fb055e0ad46c84207898613146de41db838e04546ce8b590bbe2d540a782671589071e6da811516d222f402182070aa215346ce84c309b2071c119822f0282051413b80790c421bb4339838903b62e1c56a8d3907c62de417f82af06a10e260ed8b7084ef17342e7857304ee2dbc1c48db884ef17342e78573071a0e1c6d38b76845f081c08a8d9d0c6e076c58341c7840e04542a884d9098618dc6da8b69117a010c6e581c715ee2bec57f8b05045e05341c68abb00f20f8c33b41c78c6e372c10381150aa213642618db516d222f4021814102862b1c0e38b5b16c60f8c1c68d3f05f9081e31b8db5022a2da445e80431a56071c57c8dcb15f62b8c52d8b6716762d8c0a08391158e01e4047861f03761bcc284842b0c66192c33c810502020d241a5827b04ee113400582b9056e081c0f74af99a56173457c82aa87230e2c1c84af9828a))) (q (ReplayFast.packedGroup 6 0x2bec6e98279160a053c55d808f0012345c5794009808600840b9860703e5001600080810bf21532000c1151b6a00040028ae719b236c431b40058002071c6da811516d222f4021801f000a05040a18145067608f403c861f0de618cc3258679009a36c4004810102061362004c04d19b200b4004820b011e041414a827904f6296c5ae850906960d2400582b70572113433b81ee80132b5c0048b66809b2b2459f8b5b0013023c13c8104800b007c0008db5022a2da445e80430b8600240a8814f0676013400280f919b201dc08186330de6187c03c83911ade09e44b683890a8a2c22081c1010206023c13c8ac680ef04540008151067636d45b488bd00860d0c0ae8078800b0134004814f02a2007c00085c303b6001403b8cd9072235bc13c896d0a8a368a03bcb7315fe2a9c1c2811106cd00160ed804d022a000400481510676053c00f81c71b6a2da445e804300f2187430f86f10de61834319864b0cf201dc0f68cd90416023c082827916ba00141a5420b958e2b2c103834a83db2d6c13c82fe83b700240a8814f05f9013608a80091b62082c07c4009803e00046da811516d222f40ed8009067605340f1823915ee2b0c697804d020218cc3798dac809b04545b4800903b6000419d81e304722bdc0e3810d068100260ed8115038e000411e801f1b6a2da445e804300f2187c37986330cf207b40a681e3009a0404004808f15922b0c66c834b159501363028cd9038e17f46da811516d222f402180790c3e1bcc33c861d0de2183400f8611160201341a5461199b204346da811516d222f402180790c3e1bcc33c861d0de2183400f81c7022201341a58a971a9e0744589404d80860016002804c8c0b043400081c715fe044454a8d4f03a22c422fec10d022a2da457b834182222a3c6a781d1161907b630f86f30cf2192c31988bd03da040c0808009005a09e45ad8b6719b20d2c5ae41ed821a00b403b81ed16b62bec66c810f02222d745578a930a1200dc1a4835300d907b62e1827905fe25b466c85df1b5d01de5848b67156e09e41008105000e07b2016ca891675007e00081c71b6a04545b488bd008600b40a08143028a03dc19d8003047a09e403c861f0de618cc3258679003e01dc66c80fd03760d0404780fe86830d042fdc5df16ed0d0622082790a1210ac216820703e207cc1a38a5d052e29620ddcacf08562b2a07ecb8b0856346203bcb730bbe2dba00fcdb5022a2da445e8001005a050c19d8043038e051411e80790c3a1bc4343854d1b62154c2b38b6f16da10ac1ce801f16d500b60008115037605440a7802d067603f41a080f919b236c46b7827907220e2403b439195ae0e2c56543898086371207cc14f02a200046da811516d222f40218aff159203e4047863486832da459f8db106850cee19d823704722d6c6d88b6686772da459d8b3f1b620e2207ec02d0376053c0a880011b6a04545b488bd008601e430f86f30c66192c07c8cd91b62057407e80ff000e023c0f98d0f15ad03f60dd802d02ba1884376862b0c3a1bc431f815108ba03f413c8ac515f5057630e86f10c7e04545b485fc81f32b2459f8b5b011e2aa2016c15d041600b403bc391161100b608a8b6900020d0c03b80fb021a071c6da88bd0086043c088802d070a0e2c1b38ab3152e353c68e8b13040200840b981ed0c9a1bb4308804c805b044403b80f901f6170c68c8ab715420dfc1a0833b0402087c5c1894d03e22c64016864d073f1bb42ff43439aca0e2c5a4415d8376054408a8b69041605741c4867482bb06ec0a8814f041603ec0868001038e36d408a8b69117a010c03c861d0c3e188437886f30dda18fc319864b0cf218ac17e82ff19b205745848dcb1602081c284834703e20d4c02f820100e22a120aec0f901f604340a781c71b6a04545b488bd021e04441a18af907b611a4235815c86872a8c5408d4f162d0bfe0868aff021e04445588a951a9e34745838b1085fb04545b482779b4a2b0a105c10d0002071c08a85511b622bfc0888a951a9e36820ddc001038e36d408a8b69117a010c001823d0376054c0ed81e3047201e430e86f10c7e082c13b8157160909de105811516d200040018db50376054c0ed81e30472071c11e88bd085609dc66c8b010c0a2b2a13bc0011b6a04545b488bd15fe1814564420b9b6a04545b488bd038e000411e8043000606ec0a981db03c608e403c861f0de6192c08680fb041609dc5b7420b81f604346da811516d222f40e38001047a010c00181bb02a6076c0f1823900f21884376862b0ce6187c379864b0856082c66c8b011596043c0888ab3152e353c68e820105fd082e07c8ac908ca2be20edc115000236746d881dd16e106ee08a81c7000208f45b480031b6a22f4021814d01ee09e411b80790416187430f86f10de61a1c319864b037603fc00381f303b62dbc5c58cd91b5d076e00081da847b0bf46cd8b6f1b6608f217ec54d1b62159c5b7838316d9082e086811516d20004001814d01ee08dc13c8db5117a010c03c861d0c3e1bc437986870c9606ec1058b6f171609de5828cd9021e04445bb8ab5153a142468e820103e1082e07b81db8856177c68c41bb8002071c08a854d1b62154c2b38b6f15fe0e7c5b640f796b62d8c66c842b16b9000e6b2842b168900066da811516d222f402181db04ee) (q (ReplayFast.packedGroup 6 0x2c9c57a801f1519010e2e18abb159a007c540402d868636040a9833b004315346c08161048a180200fc11106ae20ba003c00716ba0d2c58f807700122d6c26585890b2213942e880cb0282182457d842b03e6142459d81031b1e044409c8860800f01dc0ba800700ee34ec02a85c3068600840a2820b003e07840fe81fb03fe08040b8802d16462b0457a810516160ad40478111004e01f4006834100c100b6000827114c22af419481c315a9007e2c4859109ca170c1178329003e2c8c58d8b3304f214240214021868601dc2e180210706054c01681ff00220bf60b28050800f01dc0038175964a2dec0f8814f0bf5001e03b81750b1216442728aa71a7601542e183430712051417e805b1b1e082c00f8105164e2bd413c85090112001c4b6401f84e2007c13c8ac285fb16242c884e505fa082a1c4c34300ee00840168d8f0677099c19d43438b9a050415440838b9a173c2b6833b01060d0c13881ef164e155459942ff800229f41c58a6b008e0bfa17ec2fd04e22b34540829b01f10e0e0008a7d0bbe29e21a0c39f0c2d0cee2e785d106f2170c0dd8acd15020d5c14d894485ff00045358a7714ce297c11d802706ae01fc032cd4900c903de0008a6f05ee03dc17f41ed868607b42ef833a85fb099c560401f8b8609c45648ad70462007a117c00114d609c4530402184f216242c983f906820084117842b05fa2e2a1b3c30f06e50d2e58f834984d22b1a117c5c3045e05bc3d4422f838e08ba1a1c42b037609c45964341800229ac530827114dd0bfe1898b6315f617442e6848716be11c450c42b98752122a010c279057214242ef8020857316242c884e50ba217345b98b8b08560ae4194848705fe2e0a19ec50901f90cee1328b36800f362c00342ff8b8609e42ef896908e22c2217ec50900410ae62e182790bbe25ac59b84c917190ade5ba8089160109ee0008a65011229da11ac0d900a1081e1038237046a2c7a103c207167508f636c862884632b5c2848ac2845f2cb41388ace8417020c56b420784762c6a0f9cb1f001216442c484e516b6132c51141f184e22b2a0f7ca290a8228920f6c5c316de2d145c58cd904f237545bb41db9432118c4fa41c78b8625a4231895e82f32bd41c985d10b9a121c59684711432150450b4177848a07ea0aec6f30cf104561c1837f1a61041658d8d8f1519040e5498d8f167503f607e853f130903f62e18d45130103e62e885cf00b60d5c1bc85c3129a15044a540778b22162403b40078c66192c33c8006810709c459b400784f208dc02a842d0852081c284834703e607c41a98529000e05cc0bc8177040203fc086829700be32bc52a8a5700f700e403940778a9a15442b284e080eb2c6c1388ac2808713144bf4021965a2e2c2c885890b862dbc272801f899625fa005c53d0a7e351407d88728013078c5b3400580f2187437886870739000e0ff801906a100066da8001010601ec042800315c22a0c5758d1f1b0218da001c001010a01ec04181150b8600140a1814500120d9c001800b0042007c5b18b77171609e46ea401f8042000c000807b010a00241b380050286170c021896d003e177c2a3401f8006170c02181150002020c0428009001600140a08ad71706007c4af83df08c62e1423e8968803f045400281410002020c042800900162e0c5b98145003d010e01081150002020c04280090016000c03d8367000a05140a181410b12164c13c8ac716ce2d74284804307e635645b04043800a050c00080850012008413c8b5f06222d6a010c1150002020c0428009001600140a2814316d200b200fc5890b260c441f9400b8a9a36c45a6856716d9000e000807b010a00241b38005028a050c041811501ee002c07e85fb001200140a281150002020c03d8085001603f45b48003028603dc13c85c30a1205943d8400b8a9a36c40108b6c801300140a2814302820004042807b022a2da42c485c30b260bdc1fc800b001200b403a827912da257c03b85090086007a03bcb8b07c62b5a03ac5930b120bdc1fc8b63158e2d9c5af8a9307c6347c2a389f48013002c002814502860004042807b010601dc021801f085600245aa40438086177c54e8d1f16fd010e5508d1f1705007e2fd8b7a801304545b4800100f602140028145003e050c03b82790282010c047800b00ea36d445e82b508562e2c54e85090012373458a407796c62d7c549842b0461010e0dd8a811a3e2b3200fcb45151e2d0c2158d1f1681002e2c98005028a16240a082f707f2050c0008085010604545b485c30a9a3744005801f00ee159c6c4804316a901de2e18b5f16fe09e4021c3e312bd007e00080830a9a00140a2807b003e00862b38a9116aa347c1cd401f800a000408a8d9d028a0bdc042807b00962dfc54c842b16ea0d341b5833080172ce42b38b42800b0004042807b010204545b4804b15ee2a145818d1f160200145848509003e2bfc0058299029a08bc21587e7062203c2005c001010201ec54280851606347c580811516d22bdc0028b090a12170c57d800b04f20acc4b68afd067a0dbc4a6401f8002020403d8a85010a2c0c68f8b01022a2da457b8005161214242c4859305ee0ad40058299029a05441178abb07f210ac693400b8002020403d8a85010a2c0c68f8b01022a2da457b80051612142403a8db5117a) (ReplayFast.packedGroup 6 0xd1e02c834685f3012417c40cf808a033a031c05300c50f2e2d183ca8793168c1e443c78b460f1a258c5a1096112a62d084a889571684255404d8b4a01322a3c6ef0dd1151637786c689b31bbc34c44d78dde1962260c6ef0d750d9e37c8366897f1be432943418dda0d0225ec6f10ac50cf6378833c897719a433244b98cd2195a253c6690c7911f635a86b2885b1ad435344298d6a1a521f1c6b50d090f6635a863a87af1b8c36943d58dc61b221e9c6e30d050f4637186bc86871c0c1a1439f8e061b321cdc7030d850e46333869c8717199c34543898db219121c1c6f30cd90dfe37f85ca86cf1bdc2e543598dea172a1a5c6fd0b950d2637d85ca868b1bac2be43438dca15f2006c60300190d062ff800c867b17dc006433b8b5a3422189c5af1a150bfe2f58cf085fb16942e042b78b4a330a147c5a519890a362d384ba84bb16ac12e428b8b860a3213bc5a50b71097e2d483d284b7169c25c42598b4e130211dc5a7097908de2d384be846b16a41ec42338b520f52118c5a907a108be2d483d6841716ac12d42078b56097a0fec5a50b7507ce2d285be83e3170c14741ef8b860a2a005c339001500060008a7283db16b467941db8b5633420e3c00114f906ee0008a7882f3000453b4177800229d20bac00114e105c60008a6c82a70004533411580022992082c00114c104060008a5e81ff000453140f7800229ea073c6e30ca901e62fa8ca480ef14d4113404d881e16bc2dc4027805e0142010c5d7054d002e0038149000e0a7c02c85d1029a054401081fd1b1e348409c8201048a15340f1802701fe013400585bc809b001c0108d21048a153402c829f029a05440fe8d8f0402009c07f81e3009a039a013c001004e2982026c007004207f40a8814d01ee2b741348ab8804301dc0268079000e053407e8151053e00840f180ff144606bc4bb8179064e2c9a07fc5910b12137418b84e480f301dc07f85bc809b01dc2de800702a2053414f82990ba216242e685930272013407f8863154a041469680e507e612140ed404d800232e40264077800e053407e80790042078c118850904d22c6a010c02f0ba2173c6c080770a9a0c3c122802080f3090403c8add0c46072c58e40798ba2001c14f813901fe170c0a680fd02a20a642e680790a1219ec6c0854d090e0914080883503d22042080c5890b262a940828d2d020203941f9407980f22bda082cdc702222a72080c1c703d2231423188ba81ff001c0a8814d037610ac1348b2c81fb0004530826914d503de2158b2d037e2c52005c0f701fa03ec005887881fb170c07e40f783de14fc51140e78a7a07ba041c03300a100c6018823480f317442e78b1b151e04440e58b4706522d0c1bc8357107d01360008a650b7a174409c8a5f0222218a013c00114c6299465c8a6714be023c013811100fa018408086130de218c2016c5c303fd001e003813f1aed00861b9806e800f35b4010800716d2188c07c8aef1a2e074c56d40218042001c6bb800100f229ba010cd6d000e35dc010802d009a01e607f82fc809b09e40008a75000229f428485c30b02165468b825911d500b66bb800716d20004536802d005e01e2016c00716d22a3c0008a6d168235dc2e885810b2a173c68b825905fa00c46a1803515562cf41bd811706b2206a010cd77000e00040108a75020a00bc06e8da9159500860038db11b0235dc01680830042041401780dd00a203dc1a981b302e216242c98d7701ce0fd411b800716d222f40b7816908d2351c1008d870c9e1aac31c867d022a013415a8344822b099c0dd41059b0217442e7837901ee03fe00881b281ef16442c080f90b9e345c25d8db11b0217442c9805101ce03840d983d3065a006417a402184f2008407b40f989ae365207bc0011b0229dc2e885cf0b86297c1bc8357128a051465c40839b02001c6bb8b69000217442e78a6d1686020c0088031006600bc6a18d13006a06d45558b0d06f22a3c59e84d706ae045c5a384a71085020e0008b6914da01e606e827680eb0dfc1c58b8280870c141fa402d870e0dfc5b6401f885a10a465740079ada170c0038ae315d22b7402c80470476007c3118af103fa363c0fd838b15b62a0c1008027005a019403e85df1ab900b60008a6306b20d5c572831d15d5007e1208b1d03962b72003c001000e007c5378b1f005a2cec0fe8b0f062e070c5b2402d803e00b40048b1f16ba001c28483490282053c07b402d803e36345b281cb163d007e00f8b25068607c200fc0070686007c189822e803f170c03a81fb0402174401681451b1e04e40fe81e10b120d0c00f800700aa16042c885cd0b9e0bfc1bc831709ba12ec18a85b900f20a6c0218271164e03e408240798b9a173c2b68b8315422e341ab8cd280eb0d0c00f8007045e0c4c11785910b1217342e785c3062e15b426e807504f20cf4105402d8686007c00382f70b8607b40fe8d8f03f608040168313070500b602a85910b120bfc18b84dd0105007e00380551b0215342a9801f164a011c11d81f116ea0bdc0a0814f16020adc5bb81150465007e2a685c302ee0d0c6c0800700aa00042e885cf040e00b40a2801f00ea09e41328ac114d62c9c57a8045011e00bc1bf808900f2187c379863301fe04341b3806c8207108c245401f8ba2173c2e18379027201d413c804304e2)))) (q (q (ReplayFast.packedGroup 6 0x17242e386f905520ab414c8151029a1cb439e82930eaa1d744258813075e092c0cc824510ce21ac27685c48ebb0a4c14c8749101a118c1228d1710a2153c3acc1af0a7e31c23aac18d101e0664122885710b613b40d7848f0a7e12ac3a8c4cd0e9b0e6c35b47498b921bda39ec83310621bdc41b472d884a19ec17e46f7875e1bda37cc0b90b1e19b41a280a10b5e17240aa816f01c60a3c27386f9106620c441b83af07fa118c68183c88df3163c66b818d017219b42d785c705261be4423880d10960a6c0cc8d71109a1c1424786b909551be6149858f19ae063433685af0df2203c125819910ae17141d888548df30ebc149818d0536092c33285c51026066443345c58b8e17142478d508ccb172439643458b5e16b42e4858f0cca0a5414986f90cda02e466b881510b2213c14d824b0bde0ebc1a2815502de21a4396c3fd0e4b118c6b8871f88ee1bfe23e870a868b066443785c70b8a0ab4120824510ea13bc439853d09220d142ad46f9852a02842e48913104e17bc0b480b305360aa448283af02a21bd449486f787fa35c41e486910e0d1bd62128453090919962d688e90b5a199405c89588de305a42f782a9029a109c07646658b1e082c33285af12ca0ebc2e480a107921a343478c9f0d5e1bc42f282990f5e17bc15485c902aa05bc23b89748de316bc4b2846512d519964c183fb0bde32f43d7866512ea05bc371c2a902a2053433dc489065203c2336c0b1041519964c185af12ca0ff44ac8655017223a232ac67b11d118de05c820a8c63113c2ee4623889e187a253c44f0461047e2f581fc823b014c02a87690c461c9431886550dae0f5c2538709023e0a5c14a872d0e7a1d242f7824f0416028408e815505520ab414c82450ece1d94090c53d0bc5047e32a86d50cda195436a86e3023e1b5c253805500a6188c39286310242028421683e307ae19943ae86370dee0d2c2d187508cab1da432a86f10dea17b4332875c8de3171c37846f58caa1bd408fc63107b2014c311872500aa047c0aa842d0cda19943ae86370572122c3b383a30a421d32336c6310cd91bd632a842d07c60f6431886230e4a015402c8053023e055437a86650eba18dc245839307460d843a6466580aa18c421680590cc91bd631886550cdb015402c842d0cda19943ae466d8cda1da232ac6310caa1d442d186f50de20dfa37ac76900b2015c37a86f90eaa1bfa381c2e504b51bfe65e87688df31da428185050ec2147c3b3467b8b1e082a336c4250e3d19563b48655083e1c7a32ac6550cf61154336874c8cf719ec37c87608cab18c4378837f00b2015c2ba86548de3188c3928297052a1cb439e87490eca093c3168cd703321d82318c6230e4a11043ac46238c461d7422987690bda1bd437846238dea1d643b4805500b2015c21d86590d461a9434883d307ae1c0c3a883b10c461bfc3b086310eab17ac3b386790ec918c63b48503009a09dc3aa858b07fa096c16483c68c47145431186310ece18a43a646ff8df2016402a87590876196435283d70dfd1c0e02c80550eb210ec32c86a507ae1bd422b867b0ec21be437fc62d0ec919ee3b4867b05ce140c37ec2310df7165c12d46f98a321d9237bc05900a608d434e82c905c61d843a6852506c51bd63b484270e3d1bce2f785dc8de305b4377c4850ddb054415446eb89521ba626086d08dcb17ac2ee46e38bde1da236cc599046d1b4e214837e8d9b16bc67c46c982de17d424546c78a3218b233cc5170cf119ee02c80570a2a14ac33d87668d87066412e46bd8a02096a35dc24f04b91ad6127820a8d671474355c359073e143a353c3b904651a761738234857317c415c469986961a561eb85108d170ee412f4651873e1942343c41504611a1617682368d0717d433ec5ab0bb919ee3b286798a7a143a33bc5f10bb919d62fa816d055119ce20883f28ce31abc23a466d8a361d92334c2e719c5199e24f801a8ccb1d6432cc4610865195e34883c88cab14443b246538be61772327c52106c1193624f849d0035192e1cf83588c8b15fc2ee461d887a187231ec0bf04b9188e28a86228c771054240463780aa016421c844f0c6d18e612282ac8c6f1d6430e87508c6b093c0f7463388360bfa318c5310eca18b43b0462980b2014c314462d80b2015c310462b817e081a314c39706c1189e35789fb08ed188e02c80570a561d843b286218922144230fc5f50bb918761d884348c33003c0cf4617807601b2309c34d06a20af466046118c2a19c2030c11b00c118362d585a703491826017806c8c0f14d41bd44898846120e24485d7090518160d081a304a2082a301c4570bb9180612385f305510a8e15185dc8bff0cac076415782ae190c6b08dba87130e2403045fd805e353c10f824700de0a842968cb28bf70a842ee437188060ee468643458c160d12112c2250bb904ce099837100d9056623783df02b234a406745f98baa0ab211ecce1033d003611e800c85770aec18445f7802a003c04d820b033d177e1d285728b97147c1b345c1999a12ba2dfc2e50a6233a412d43898c320e240ab45bd822e0234012862700c116ee2f58cbc8b730384696458186fe11f423a406580a601922bec07d1a9511fe05a847e8acf014c53f45638be633da2aac5a5197d12b62d084ac895f168425742fb80920bea030c05300c1) (q (ReplayFast.packedGroup 6 0x17cc4c044df89c6162c26f4a618a6a01a41be4a5f94be2e645c78111172d297e52f8b93022e2e8252fc11b021e2e4252ec15501d1183e295825a8707008c6dd82d50706183a52dc43b1aa91846308806294b316bc4a64a57875e0f1a52ac53303321b6466b4a2989361382356c6970d59030e06380c308ae08c2512c0130032285e64e823293f7061c0d949f586960f5c285498587ae1a924c0c5c30bb925fe20d8d0c92ef1244254496f88a6121a4b6c51708c225b42bb854b8a1622642f041e38a96078a4b6c4610ec2259237bc4430ded25ae09c8137006e01ba471c49b11c51bae28f853d09221bac285496784a602b412e496588761184217495f85b60bac00d495b854e09042ad49598a8213324abc4c10dbd25462d6894d8bde07f2476c5ef083e33e2470c5ef11c123ae1338c3c91d305bc15448e7982e099460648e389ee096a43fc4430b4621fa470c42719f1237e609826918a523762f782a8917b2f441348bde91770e5c2c0480b901611da44dc42119f1102e20586cc912f05bc076489582de0ab243fc24b105f0a6c4174879993e178a43ac577040e02841e5487388520f1a437c33f193121ae22c837890d3166466b48678b62010a431c44f08021a2a430c4910955216619f842e90ab0ec41e44851867e1442330c3d70cc1213e1a583d1095121361eb850c905f0a4c417484787921a3434f883b88c210c241bc169055120d62a387069067182c1a546578cae0d22369c6d3078d104e2d7841319f500ee01d806e90630d9c38285e2905f14740f483590cb609f22e9c5d30b9a09540c5c59d03160a4240cc6a10d5e11da409c21b03ef05f40fb481190222f040e48c4e902307640e281d71775203e28f8754895f1244257480d9af610c2405c47d06fd1ea611b85310a6601ca3b4c50d0ecf0a640f081ee8ec310b438587498a7a1782378c22300dd19ee22c8069027919564a184ef126d038e2c780e30416195414a867b0ec21bc4411467b81c6163c10586550b5e16b414982950bde1d2433d880a8e9317bc14a86f1104e207c14d8d710e12182c3b285c7048209143a4882a8cab038c3b0858f0416195447247618bde10940b786f581da0534154467b82d20aa40a4814d026e04d40748459005f00bc03746558bde16b407186550b1e082c2d788e108c61bd433d8819052e21fc3b382a7048a1d8447686db0a7e17123b3c819052e21fc14c8d710e12182c3b0876582ca0ab23b0c5c70482091447687498a7e1be6276855a8cf7118c0b482a9053235c4382870b0d1e1a8423e867a8deb163c071820b0b5e238423185ef0b5a19542e3857f0b12177437a887f052e20640b482a9029204da33dc5c908ae116446f88dd0cf6238a37ac52f0a6a14cc47688dd11ce13a437c46b187fa31aa33dc3af07fa0f1c64c835508e9171664f85e081c7038c1a2c427051d038e07185ef02d20aa415681510dea090414c80b30b8a0d1405085af09ce14142e3867b0a7e1ac233dc96712b609844bc40e38bde171407180a10b5e238440c829710fe1d2446f826111ca05bc1548151029a19ec17ec42505f919ee0b785b50cf509862e484630dee098414c89fa8e93038c2e285af11c217bc1a285c70afe162420f828f0dc6139c47284630e921774297853511da1be446e47498b5e2384472846309ce115446e86f90a0a23b237cc53f0e91171607183450b5e0a5414985ef0b8a02cc20f880b103e0a3c14d84e70dc6208c6b887050d721a8437c84551042206c64c833f10511d261cb8ce68df3171c2bf85890b1a17741188533059220a4412849509511b8e0b7844f0ddd171607185ef052a02842d785c90b8a207c40e829b0dee208c212816f0dc60bf22e2c34501c617bc050816905520ab40a886f50b9216bc14982990b8a222444286f71105171612082990b5e16b42e382450a9e06e42e286f9122d17163b087490b891d862e3892d0df314fc27686b19a2a178a2e2c9011212118c3ac42618b920ff435840e38b1e335c05c8345014216bc2e485ef0df20a5c14a82610b8a038c44b86278dee0ff4231872d05321a3c313473d82aa11da071c5af068a02e42c78cd70bde1be414b829504c217140c680a10b5a17240c88199036e1cf415682a701c60a6414784e70dee16bc2e389630eaa1adc64f85e508c2257a39ec0a10b8e090412287610e92258c275873d0ea91d862f780a10b8e0a6415480d701c60a3c273873d0eaa258c1fe81af0ebb099c6034755891e12aa39ec5c90b8e1afc35c84290dba1cb44b3853f0ab51cb61d783fd079117160c685c712a222540cc846312ae13ac24784ab0d6e327c6b885e1053214fc153824512b5098637c8295052e17bc2c78cd7031a02e41a285c70e7a0664130895712aa13ac247816f09560aa415686b70532091464f83dd12b509861a2858f19ae1be414a82970e7a06642d68191036e16bc130896102de1cb41d8895e87bb14fc2f14261875e06440db8199031a02841ee872d02de25cc27582610b891cf62f7889b084a05bc17e82a9055a05442b5848287bb0ebc0c685c90b8e06440cc81b70e5a05bc4b981af09d6123c25586b70d7e327c1cd84290bca133c1ee83c88e5b17bc0c682a9055a09140a8814d0a9e1cb44b9897909da06bc29f85c504c6303237cc5ef0b1e335c0c680b90cda0d1405085af0b5a) (ReplayFast.packedGroup 6 0x1e419c815f0a22125433c8add12751aae4a18adb125d11ee2a6806919b20ce423d86aa8d2b11642e186f28c97058c2e385c303c20ce4314864b0d2a249439b815f12151cde28884910cf224d234ac4590de5057e034845906721b54216861d01ea0d4400b801302bd192e2e184590de6250223dc45902da1cda0afc13b0272057c0634289863e1202142c937051224ba0b1c5c308b2078419c81630b4e177434c847b0d2a17b455282850c962b7a34ac6950b460a14325cadd0b46192c554893a88f7153422c85c30b4e01a466c83390d560b94396847b0e6f041c09c46ab92822b3c562469988b2170c2d3865282c7170c22c81e10672203c2d181630d321aac2ec893682c70ce40f085a315c601a422c86290e6e0d6434f861d157603d44958163027118a622c81070c512b8e490869912390196032800295c306fc2664ad787961aa621486be850b192c49141198d5212ec6b5406586720a140328ad7023101e603c869591fe1a544834ad78b4e170c4a1894115b601e44974aa98a82144c56b83d705322aa256bc3b1092a144c36886d50a8e10b41248ad70c392b7e325890895bb0b944714ad98592238a39fcc9919ea18ea2cfc3b10da21b54348842d15b90466032828519b2078419c873f0bea078439f84510b8617742cf857f0e7e1cdc4a086ab1216329c56f882d194e24941d886790da21b54348842d0c3a10bc08c846507922b6448c4adf924620ac49a83b10922144436886d50d2210b430e842f023211941e4891715b30fec1f7473f8e6e250439f892f15b62b6256ec61d02320f2256dc73112492b66491893505130a2455d4ad781ea0a2a567c4f50936143a537c4f514dd2b36124828a9597261455d4ac98d9e2b1e36e8558958b24ac49f8907124224e42308abb1af62b0e29f85e08e7f23fc34ac9090e6224020dec6f90ab606f426641ad835a27b2032c5ef050a16942e183530bba11441b6836500c9143e2d684da835b14fc4f3406586a2004c15e82c50a9a336419c8ac30482086c11b80650d2a0cb2032c4e7053a078410084fd19360aa40aa816500a20cbc1fd879700ca1cdc3a1850f0daa1b3c23e86dd08ee156c230892280cb24fc4998939120e248439f84610a7e31ec6428c71191e2fac1698381035a01fc0324ac3853a0a9a560c53d0a8228e255ec53d0a8227a24ddc46108c626ea3a1c53d0e852aee1d8896495630f042ce46e58762187467a83c68d2b0cc421380508bb316943724571874e184a26ac5f1090d0a2624886950d490a162e185f3048a0d4416182c5051218a42ec83650ae215cc3a882850b3a13542a847518be61d42314c5c30ca60a742c3828a85130a2431446f38b4a1bca289c4950a82144a355c7370d322ac43554ab98a0a177a55bc3a30842120255ac65f1567092c2a34ab18a7a24d2557c6790a7a2aae1eb8aa98e12178a553c2f1033608da552c5a312152a8e24d84f705192a761228570951f0b9411b4a618dd212aa4b6c5171495192e33c85170c95203e48189070b421a623a8c245054d1a6628c86988e87150449d469989221a623a0ca530a3e292239cc3fd12311cde39b89330a2e24d239bc51f0a3224fa39ac4e90ea11cce28c8a8e8e6314f44b64061804a018232cc43b0cb1177e29685de8acf00742b34687889e1a1a396c45914c118e62f98638895f146425746f989d2203a31dc4430e5915562f685548217170c08580170c5b0d440a48006881717b42054133806e04ca314c13f0555155e2ed85d50c7510de1cb847486b705b44b7430b99520852109c35b0e86084c28a805900a6015c39b84370e6210fc18586a507a60d842ab83d715390c2e39b84370e6210fc31487390df21ccc20a85db0baa015402c843508660eb41d9845d094e1cd4240848502820c2a21bc6290e721cdc37c8733082a176c2ea851500aa01642988d0d07461cec3a083ad090218b422e86d5085a10da37cc51500aa016430e86a507ae1be402a80590c3a1a941eb83d3087a0d6c3a182130a2a014c02b83610aae2a7665687408c531cdc21d805500b218a435286588c530d6c3a1851507a60f5c31486f98e6214c439d862d0e810d6e2ed851500aa0164029852d0a561d04398873b0c5a1b541f1842d0df20d841b182c9059e1ccc1ad87390e6e10d464c83ad0e6a1ca620182308df314b4398843f0e6d084e28a805300ae1be43a1852f0a561ca43a0873b0c5a1b5c25c821286b7015402c82c9059e0d6c3998415153a08c2550c2310b1a09da37cc74115421b3c36e87470baa145437c811d0b5a14f42ad84e703f91be655086cf0dba145429d86f8953b0eb454e4aa180b2015c33c4a9d886a1cda109c18f04252a6620883f0952f13ac0c785270ea92a560bd81b6952716642704a91849e0a2a547c2cf095d26d654789b50a42147c4d449b5951e291c29289b4951f145c28d851913552a3614b88929513113c12f4a858a3e203c2558491135d2a0e4f582cf13652a060be81a294ff128c00d45718be615c253ec18303f11d46247880f0a7e1d4253dc525095129e622c813c8b0b16142bf83f8824f049c0364a77887a0ec41e3438980fa0e2253ac25b14e7165c1174a718b621382537c49b04b529b6005817690ab10f442a4a6b892214642554a6789360a32532c5970b160fd22bec0550af9298e24784a889c7))) (q (q (ReplayFast.packedGroup 6 0x15dc2db8b5512fd174e22b87291696174c56d80bf0d55220e48d890f11ea24ac441892d067e2c9a57cc33f0ae12b6e2e98457045e166c57c80f504162b6a57cc1f9027600440374adb9696115c11783ad0ba62b6c48d890f125624b457c84650ec12be648d88f5194624aa56dc9431282249447e833f15b51aae4a0892511fa0cfc35545d39696115c2988b4f0ba6096c12c8599093a2d422e9cb4b0aee115c5a78b5504622cb405f80bd0a620c941b9837d15f204ac2d986850ba6067a5aac53108ae165c2cd83bb0d0a2d4666f812b16812d3e2988457046a08bc2cb83bb077a1a1412d832506e60ce465a86ab12812d360a380e89697115c295850104b6165c24f849d045e02ac05e801a9693111421d88f2968f2d0c1454b459686006c08481f89687095412b801a96830d441bd48bb888a22ea202c46908ae2ce417982e108d20ee422b8cc9080a097c055801b0b4e170c12a849f0b392cfe19f87309543106c2818aa08e530ee43944b3d88be188464c4769892a15043b485e296232c4428e851711b522ae59e851b0a3a22aa59ec8d90a5226da4cfc4570166107411a48c7918e14a44cf4b3b8a56176258ac25b162a09622dbc235045e16dc37d4b398772101411844f385ce13ca59bc15119d52cb62988adc8aef169c2988ae28ae310ec1ac869f06960f5c230865912ca03d42bb85111aaa07842b84b2787661194592c761085d2c8e0508155026d2c8627e8950856f109c15b4b1789fa0ada588ca530a462362584c4430876273a582c2bd069d291e1ac853f08c6171246bc4d90d45233e46b85230a3e233a46bca470a4e235a57cc2c506a1192e230864a8007000c1a649ff88ca11844ff4aed95da2874220886c95db10ec2238864910723d421f891a8007203c00143a783f2163c1d341f983f20a4240ec91d0876249a407c5a90a5a11542714571853207c2279c52b093613cc12d4369859212ba1b2c5b10b39000e1b48907069a14b41b28aed000513562968b0886cb0d342968b050bd616942b8898080070d342968b050b4a17ac57183690b860ce447f8903103a1684220800311060a5c37984d506ca2be4588880e95f714ac57d411f8a0a047a57cc8ff11062404482851d15f12c4e0fc89f4961b22bc21d88b0960b0da44854af988c22bd254ec52f15392126424843b0882212a424c9c9088e212257acaf911322aea577c52706cd21ce4bb88730d7d2b2e1d88a19875e27da412c44b10490da61b4852d069920a60b4813c874f06cc2724369874e28642f585a506d220a4571834c94330e9c4a048238bc22c1423a46d3887a110c50c46298a4a0b3c36943a7874e17ac1b4862915da208c26a834c904717ac2d2834d15c6208c1b284e2904b10f4221885e90470ce441284910a3217ac411882115962c4a571c5c3196518a61d385eb0b4a26041a685718872000a26acaf506b615c21d3c62906d20d3422883a709aa05b44164699887a2192314c62915da1a643144abb8a82178234cc36915c62aec21e859f0d32217a571c4431577000c1a7801915c518a631485a306722c5c49b8925125e0a1424883b1157611840f086a3085a1c2c2f2829915de151a314c369069a000c21e84430c52217a577c24903dd223e21e84431235167e21e84490886266a1b4c59f15da167c1b4844b021a168c19c89211266223c5778527052e15c41ac892b0d3e2aea57ac3a70699167e2258003069915c61a8801300d615c21b4c44b0b860ce41a680030be62c8c1b48491161a0a5c57a8a8d06ca167c57c850b16222232586c5f30b460ce458643698b860d34225800316420a5c57a8a8d11160d941b48afb14de1542590c34d0896000c59185a306720d6434f8aed16412c8e58b8aed95da0d422cfc297110e112c36a859f085a0fec5918b0f88a22c3a591c88715762222590c44b123a0ec455d842f124e119422883a70be22444240840d0f312c7e0f0815e963b0ea42444aef88962bba107c2cf08921b4436a84c107c61ccc10783629637118c2f04b1988920d2a58bc5190a3a222a333c259051a0bc43334b098bd62c2258ac59919bd2c4e57c850b104e2c4629c84f90ad91b4e2d186d2890f0e9c2434b0d961a203a587c3a709012c3629c8b070a722c24585c54112792c1e1d28b0696130e946824b0789f615b2582c3930a7215b2581c42105fd2c062f9856c95ff05bc2424afd835e2f8a57dc5eb09fe15b2578c51915e12bb600c801315d92be624a85410a152bde28e851b11012bd62ec8a8c95e70fec14749a989821cca453c9a90a4e149445349a9919e14a44d44af18a3a146c4524aef911e0a5c2d1888f126623ec29482cf00be0dfc1f1836295db0b1415e819f046d2bae280828c95d300e40364ae790a611344cb4ae58a3614644d64ae3802e14044af825b04b20b140cd801a95bf126c279828c8a1f13e42874acf8bd6141465e4ac5946a0ff45034aa9859e295a112c5b109b5000e00185c30be60914113822906da08942c389f5852205240f749f38922146449acccd0955203e248851913e90b0e16183508e6f16c4272469588ca3552338c6ff08e9192e23189f280cb168449b400380ca000a310c6a10ce111ee00b8013018d058e1eb815e80f3004c0d2406580f201920afc5190c4101e62e181e10672058c2e3864b0b4e1a6434a847b124a) (ReplayFast.packedGroup 6 0x341c5b38cd7041603d40c6812d017e049409582a9053223fc2e284610bca1c143508d851696196419f898a91ff11842f287050d422d2c3e745c58b8617642f782ad04820aa414c846106d2179438286a116962a821b4c4610e6214f419c85e70b8a157438283930d720da41ba488795562b6c4908af11246221c2b1891f15761c1435c8a9691e7243447f88f307fa2aa257bc4590bb12bc656d85c70bde14f42e2879502d20ab41208add8ab62b3627383449557041c5b34665922a241c3328b230ded29860fc88990bcd007e21d83590d3e0d9c3828d711b0a007c14c80f5159927462d7840f05fd270e2308748841b12442ad8205041a29840fc48cf919e145c28e851911a122be02d82c9067222ba4ddc443161926a6059841f04bd268e23084630fa9267e55581f88bb314b42ec41f9892214320c5c5c3031607e206dc0db026d265610b84b90d81263e221843b13a12636221843b1395235e221843b11fd231e4ab855e915f0e4c1ba484d8696124442648a7892a14ec451c1af09992286171899e90e7235c1f34847930a142a411cb6316951fc64d483488d9706340ed46a9867e0b3c53b86e50d2603d41eb8b1f052119ae57888a68c4b1a7c35b462181060cc230ac5a113e515de1678a7709eb1aa425844f1859e21ca202c243189d08f6095820a80c31b7c2ad405d80ba01844958a3f0213341c3f8406180ba01842bb853115ba17bc527823d11b228ac463846109ce14045298b11048614fc68a8ac280c30174030823d049e19b4403406180c2248468387e680c3140c2028b0900c217ac295804d0212241c48a866b07fa03d45a8817a80c3140c03083450f3901861278503080a2c2403084f1132a0e5c2f7804d19ae0a3c4e18cdf07f603d431044f1849e140c58483b119ae082c1478cdf01420fec07a884680c3341c402405d80ba018448d8a1d1a0e1f82030c05d00c215dc2988add0bde08f44648a27049e1474463854109ce14042788a2c80c30174030823d025f093c33687ea80c3140c030812e82f71abc3828822825f0d143ca40618a061014084824f0c2a140c45085c3025e22bc4c689d104862d141cb853d0aba1b7436d85c50d9e327c4dd8769009a01844e6412f849e341c28185ef009a335c1058cdf0142049415482990dee1f5202ec05d025e14c456e817b047a233451d824f0a3a231c2a084e70a022904278c2430ab61b745b486da82f717bc2bb412f80ba10142cf88a3025e08f44d28b2709e2093c30a8b45067e23342d385c3148214f45ac8b2513fe090c2ad84ed16e228ea097c503025e0d143cb412f8a06228c202859f0b4e170c1278615025e22c44c78b4502120cfc4ed8b590a7a090c2ad84ed13ae16b42ce83ad164a11944de8061009904be28181090762093c28184050b3e17bc0fe8cd704160a3c2d68cdf014204941fd8ac105520f2414c88790d1901862ea817a80bb01742bb85ef047a093c33685770bde17cc588853105ca116423088090e6214f419c85c506e60e4c2ac84e7020e2c5202ec05d047a04bc03084f18a020422097c24f0cda1cc4051c33f0f890186127866d1011017620285030bde0d14026846913461e4456d8af70876170c5ba879f069a2cec27a812f01ea04b40a3883b085a1c2c55d878f094a043419f806119162fa45fc8c1b09e2017404586cb0c4a028a5bac731155b0cfc3c749a38bde093c66b820b051e337c09283fb01ea0aa414c843b08c2179438286a11346196419f87b68213093c30a8b450a5619ac35e828d02122ab20bdc5a70b5a16741e0817a96e7090c2ad4b718b6232dc2ce4b6f81ea2a42463c24f0a62231c0848615168a096c14682df19692db607a829915212dae19c82c906e5268e1d8868f0d42268c1e34b698d9e327c3b44b67849e337c0ed4b658d3e10c230ac0bb033a0972094c0a104150186230873115ea1e242f78577094a170c1a68b3b09ea322c097812d025213c45f48bf9186e1b2c03e861500c12d8e351869114ed2d8619f86589047118c4114b5f88c62b0a5aec2eb047513d629585eb09fe231c2c781fc82f713d424d8a6f051a257c182817b09c117162e286da96b70b941b94b598dba1b6c3678c9f0cf21d9c0904b5786ce1c142f0423d847a1aac465c1070cd5089624d8224801b093400680a28d7b14ac35e466b8a0214ac4638b1504aa095c4af433d8b62232a16ac33d0cd60b525aac49b04752d46350883a93470b241e480a1134603d441d4225860a08925a7c3570ab92b7e2958ade968714ac12c48cb860a13822cfc59f1195268e5a18cdf03f208dc00885db13452d2e1d88ca0939326945938a1d194628fa4d1c06f0275232e465844508762632465c98f087e2722463cb4319be0a32450c8c70a361474450483b876220ea451c8cb0a36147445148cb934614a44654b45893e12745a2423d820e2d0c22c853105ca08dc11e8067007a04ea5a1c599093e07e259cc443087a2872593ca1d07622772550c9d11b0a2712372c43d0dc9220e5a181ee8df710ec4e9440585ce1012310cd8508be18822e9c4950a761432202c405049e16de05f820a880b174c22b840507f608c42cb85031542175412d44058ba6115c20284e708362a8411885d50df5101622b85d31672170c59d85b711062b6c202841b0a06324a56dc46308c224322dbc4570a62)) (q (ReplayFast.packedGroup 6 0x62e4e984491341049669186f882070e8c081405d87620ecc4e3400d887a2852001c05d001a000c49b824f041d0036001800d0316093c497400d801a062c1278003128100360c5824f00062494250800d08ae124428c846106e21aac47e833f15ea24f42a58539040a17cc22b858709c6095c12a85990b1e02f400d8307074e136c14381250ad20aaa250c0030b42062c124824f0922003422b8919124a0ecc2a386a31b0a1e8407a80b31651058e352833f02c50fae2d8859d0717128453f42858d1a0f220c5c18b0006083c497426d8d360f9a135c38b0c8d08f64378d848317083c001800d047a09b42d483b908c20c4c4a0818b01ea09ac0f081ef0532179438286a10cb20cfc142426b92821244230820904d6250c36a880f085a2d8447e418b92820c4c145829103160a640f085b116162982142c37111f909b611e800d00060c4c107826d01ea118421d8919097e361414c86a503de0f5c0f0826a84db1184189828b05220a640f085e50e0a1b3c135c94109221444104833f1286203c47e423d80062494107c5b700190816201868a825f13ec107400d80060174006812f049e24da097c05d0006003449b866d0ff90036001800d025e24ba006c205025e00342c382490886000c2d08941092224941d884610a8e1a8c383842f13860cfc4a1820311f90036102812f00062504248844300060c4c2d0805d021a24941d884610b4a03d441d800d047a1a8c352842d0532151c1eb870b03de09ac13687690e9217840f08a7d127a250c29c8285067e23f41018583157e2cac1f587368b4b1184248828b05220a640f082850412298419f89430a722c2c47e85f306d314b4583412f849e16ac1028003025e28fc0ed818d19be03d41b48a41040626944e486250e650da60018b39147e0d24466412f849e19b4001880700060814127866d088616ac097846103b6063466f80f510761a8c21684c10e161ccc3a487c504062022097c003025d0d2629e84ef02110c4e293851911b108f62218461107635ec2f2420d88c21faa102c0031216000c4ee89d308c216ac4f7849111720d245b380f5040a0a6431a81e1041227c41018997067e19644c2815e841314f43a488990a19081607a84610876093c2d585a10bca355438286a10cb20cfc4cb8459040627c429e8a610412081411e8368840717cc18941098a4e1684084836706b227cc36e839f0ab6080c0fc4109841a1b7435c86cf10c208240fc400d8886168448c89250e8e1d144a08739075e117c6c284911046042435182cd05a603343488547001a18ea29bc5a10fe10d262938519116d0c4e2968ae2821321cc218400380ba000c084831313aa0d243f643138212000c02e8a15087a249c084800300ba28542f7824f19fa2d9c4fc820b01ea04946bc84be825721e436d4109800604ac495812b00060422107c30509bd04ae67e800302560c4c48d820f121e16841d98465196223d2107c90f0766119410783490f2d083e2e48519111223d4480833f059e10bc10786a302be130410484ae862704ac2f780030b4a01741278d0716ce082c07a80bf025a04942cf8981055a0aa429b856905320a3c1fd87e1097e266435489bc8257000c0958889000604ac22c85c30bb2246c0c78519121e24b423288fe8257170c22c85d90bde000c1278d0716ce335c10580f5031a028405f8125055a0aa412082990b8a1724095843d0f9104ae462812b0626286a2e2c5190fc212fc4fe89bd0a7a0ec42f187050d721a3c43083c909ce2bca25fc3b308ca20342f243138a7a124428c87050e121ae425f86cf0c1612bc10c850b115e1572095c1211435019e0338a78803f17bc189400399fa000c02e801f0256192c2f7881d111624cc3cc851d02d20d2415489030532168c6aa434988ae171200fc5a1000617bc2d2805d0b862aac56d834908ae260428a866b15ee2d246aa8299110e16845a483670e0a007c55d8563123d19ae2d285ef0692115c4c088810a6e10ec4508794869316842e188d711022bdc33583490d2223cc00f88918f3a15c62828344803f16842488af90ae2007c47848818b4217bc467836706b23554382869f053217844408887906e1e72440c5a1092214f449189170766007c4b2486f81ea04da332c4fd0099000e67e85ef00ba000c095864b123a1e640b482a905321794382868f0d4224444998d85193203d419f88f708b204dc05080b30c76240a095c5ef00ba093c6838b67041603d405f812505520a643f1864b0bca1c143508b4b1b0a26fa001c5c70bde017423488870256224423080030f3a05a415482990bca1c1434786a1122a23ec3328457120e0ff41678a768007000c2f7816905520a6423085e50e0a1a844d4818f110a21bc4404003800624360c7877e8007118448680030342262a38fc71f0bc9262e5568c469123171c443812b0bde116444884610f3a05a415482990bca1c143508665922a361407a8d010cc922462e184590bb2171c443812b0bde11844c5816905520ab414c824113521794384860b1122171c29e8adc935317bc0b482a9053211842e385e50e0a1ae456688609317170c22c85d91316170c22c85d91219262e4c5853d1123063c448498b88c2171c2f087050d9e07e4104877e921b11842e3879f11ff14f427785e11aa621822e2c8ed0b1a26a2095c5ef049e) (ReplayFast.packedGroup 6 0x2da25e0cbc10ab52a4e1828a9297831b6c64f85e6977b0a5c14a889e975f004400a80c497431d246a988f28cc30d441ba45d383d2174a13ec50d0cc209f25ccc64d03322e0a36cc03700d90f3e2ed83cf0db20972021c411008520664d08529119110c621d8461103210c25cbc1cb11bd2da646f81c9037e2eb22bfc57f0b122da2426c015001e068a1a7c3970ab10b16162834e8c6314b42f88ca483ab17c431841c38a3221320e0c1c318e6312c0e08bca8387070c5de81d5188511c65dc8471176d15ce2f9852f048a15ca5c9c23b0b3209725c8c2cf14f52d7624d84f716b92e3e2eb837c94530c145144b8d874633025c5c7f50fa60ff43ef4b878a3e13a4247855912ae12a21e7c2e105e60f3c35545d38a2e174a564c2e315912e1617382330b2e1af25c1c533046d2e062f9867c96ff0b2419c864a96f707a4125829b052609f25bcc3af059e11241e34b75832e030412e4b718a6a000a37dcb390df62772351c5350d45178639b85e08ca700e40378d4f08b2194c123436b86d62c12478c14911e12da629a861e8c5f060c68b822a806b00d40284391872218ba2b5c21b0ad50ffe10d824687230e441ff4b67807a03121b9c45906e5272602082f4807f00fc064461b8c360e7246fc8df188207745d348df83a2074c5dd41cd9392237a0e1c1c3039a2eba1b2c3b906c92d961728b5096c70b9412c42b9882a0ae25b0c2e70e511a7622784150d39211e19f851b108e10ba5acc3b30861045e08b8bd89527163c54946678a62199a5a8c53104b50de61be837905920ce43754b4d80da08aa342c49f03261a125a5c297088e0d9a59dc5a70b562cea5a4c2cf11e52d163fa83970f892cf623087949677087c0d0461182da121217cc07f05f20d5c3084b37891e213a418c29b052a20c2595c1211aa629aa4e1c2411385180e2d48602965306cc0c28cd6964f063c535421185260842592c03700e52c8e1288cd694cf14cc0cc8a66963f14cc1464b1588aa0bb411848c7918e12c244cc14b113109b613685e496170ebc6b8846307fa09b2583c5db04512be6431844f080200fc1184af394ae0ebc6764af18536092c13e485987662162577c5a30f210966298825895d7115c1174ae389d214fc6734add8236043c5ea4acd959a07640e981cb18752b3656681bf039e313a566cc45038a3102564c45504692b1e2d1844b06cd131e2f6841704ed13162628c6118fa132c64644c5898e316c2628c62898f13242638c7e957f2afc08b810f17b52afe5eb811b184d2ae65e68bef02222fc255bc18f126d2ac60858a4b09da2912085c4eb09de2942067c08f019d03fe08580fe955b10545444aab80be1e2a554c24b04fd2a9e1328bfe954309945e7419f806606940cf853304b529fe3cb84630f2529e62f6848a8307060c0d94a77812603524c5c441131529ce2d8830509c9298640e801b014a082a4adc0b9083a08ca41ac8350bc91be629f87550df21ae414c86dd12b5286614d8972942b163c66b49a982420a644d449ff87aa1c221e0c3c107e91be61ee8d530df1270e24883d107ae270c25549fd848a17cc155450b9592142a331c663086121362d0884c876b14bc2714387949214944db4187830e06da17cc387056a0be2045c08b076a0f9a0d8c1b1099910de222843693f303ec6c240918122022c1e44157875e0f92040c08102ad27ce17386bc9393099c1328c08899f1d3426749c383f206340f082268adf14bc2f982450add26f63478a569353090415341bd891e147c38287070e121ae42a2860b037926962998a73046d21262288ab68c9701a432545838a32160a0fcc51903f10d6e2fa835a904b209442449a38a6a2a9a4bbc5eb157123ce28c89768d0b14c434246e38a6623ca1bbc5f50dc50dd61bb85db06e919de33b80029333168457746ff88ea1bfc2f2498b81f610c24c2c253041525962a8856c9247248c5298521136d248e28b851b1371247623085e4813f16342c7809e920f1274170825a91f72d3409a48f7853e001a3f8c2f30fe123d61a7800691e7127c0c9828c818f00fc063473793fe1cdc50e48f1828604d2163c3bf058d233e231858090d70674435421183d2084233bc5c30ced22de21d8b3c915f0b841dd822e914316c4558489b8a562baa44cc1510515186600a8618911704e409e862d012a052401f8007057a006a444c1af13ad221e122822c8c5b0064316488186a2001a439c59b0415017602e8a1913a521ae65a881d10d521be294821890d702a4105486990d20a32430c28d0b32127424f825d104702a400d481d84a2094c00d47f185c21fc2408c14f01e12036466846111911fc605f86aa8e6f118c4fb46ab92ce0974128801a8d53261c2a089828cef114c33b46a380d221aa34dc0b1040d1a463ca84650f251a2e4d187e108ca1f5a335c4d70e0d026640881dd03b2072c5d94097812e02642ce4659927a194627689428c9711643034647887e1a52312c4530c3d184e29e8ce68bb3184c66345c999ba18d22a5c45302da152a1f7c3f5029e0fba2e2c58d1a1916de05980ec8b4b163c67c45838922142a2b4c4230571152e20482b88a231ae456344a18a0a1552083c107166d0e9e5b28358860f09b42f042158ca20852143c5ad0bda108427e827684af11941d9880d0bc1083e2f6889a8317062c21e843f132d))))) (q (q (q (ReplayFast.packedGroup 6 0x335c10380bb103928a60a8814d07e1208e40e88230415213666b820b109a2d9a430c5b114510966273853104b20bc44304c5b832a3272017c457016605a409e802f026d0fde2d483f698a70fac1054b0d881a2e1a2e4c29d0b9124562f981650551231648a8b0d087a2312623c2df16a1025e04b80c4949b311c526851b13611c0622287011635312e4af823a8c3f14cc30f4c478a2e14844d74c4582de1bba621c16f01e52e4e273823b1726127424f83ea987f0ea42b94c3d89ce257c326825a987318e40a18750986f127c4a04bff8b862ffa61ac147152129761d78463088609b437b871f0142032c52e4c3199ae309e00c8013034515a60b78568937b26f438243eb81820faa16ec45505de097c11882dd12810bbe22a83bb193a2504177823492d310f42218968982f10245c342198a5208621f5c0ad00350efe1df83ea982b02540624af9853a220a13fc2950536247423080fb04fe1c124ccc40115f125ae14b8998890f114c0b686750c7205440a4848712d521ce05f88731511304e0348459027123fe0f488fe94b7118452d4c0d821e35aa32dc0fb0882196a44ac5f51129196e1ac865b1ad52a9e2288aa6970f2e1c308484f8b42213a2ddc5bb000507e60f481f898131ae45354c078d6e0e7c0fc498b8766262a1fbc3b907d508be1178bdf077a0eec0cb83f6808301043024873817e21ca600c5350d812ffe2d58630954f14d433e4125891e04924e1c5350de508461088a6a8e5714d4034822a8d83182c28f89c30ab5084610886c08dd30cfc374428581420a12046c0a10d69021e0468087021e1caa411c0bb10451be627486f891d723ac5538c0097f30664299886891d317d44744bf188a21a0a4ddc59b13752fbe2fa8d4c97d709343734bdf97be097231ec0bf0c7a166c5754be383a2072461f4aa9852a0e9a1ccc295155107ae1cc81ea970314b45c04b5b8a622d6a1eccbe304b9048e35f805f07b2048a5f1c59b1511105e26384170b1a2a225efc59b045d2e1605f8b8497b701a429a822c97b302fc4398aea975307145d44b0f84ce09946054499961e315224bc49709310ae622782b8979f0a4c14a881689c316642c785950b3627ec27046378c6e166c5ec8bce805f051c0174bcf9272298416c8bce97b3094431b4a758a620bb422a8a748dfb140c173841b04ee17542eb86fc970b115c11a4adb8b16163420d8668923710745c246e991e61ba42c148298bb620a2487cadb121e246a440cd2b1101084625c8210940f28d450386f713c92f5e2d085a313c92f5620a844f04692f464a08232979f32744ad42f98bae0ab2012c02502360be2335c66b04e5211e61c8c35099630ba240c48b028a120229dc43f092a14ec4234bcd852a20b25e5ca4114260ff44f842b1958228f2067c3df019d00861588020921f119448748eb84d223aa587c26918292b9e573844b08922112300c14d0282180209ac147026915ee0a4813489bb163c2cc84dc86270c4c469851d149109fe32e86a104fe15ec650455f872e157a583c51703792aa622580fb0762198e3318aa895f30ee42534ae381a229924ddc58f07e9267e14d85e49283029c05b801a808716c402143658b520d92108c51d0421216621f8858927f147c5714939883a2f2a308c5f50c2115fe228857e843b087412348878a5e221a424c5ed109124ae1dc8af891ff14644cf44f18a3213c229bc51911fd106629285368413145c104437788320dda2bbc5250aed040e2288102922b11ac4dd483b887a20ea448c1a1034a05f45834653843e194a3cec1650549180e22784170bda12022d2c5f1161d10be2f785a486e711d4217839306720dca2ddc52f0c05083e21385ba837b25043ce8939122a083c4958463112224fc1a28b2103791266247849905a924e667e89409267118c14d8d54866b14fc09542bb866e0aec19a4891912225020dec4e70a0624e40de8932979702dc1748232869f14841a744a18a062962209c5ef0cc90f8627481bc841f250410784a1127e104c22e89410b5a24e456187070a8a14fc2a485af179624545e68421035e06f426889330a06308c1f08c94979b25042738554837b14fc0de8ac28caf168c32b4bcb829e104a5c3c1510ce9260616c8230874f110407d83a69243114c67744138bea104a3acc5e319ca1572209c4130f39184622986108827108c49084a1127e25042098981122a24e42a481b908ca1d624c0c5ad19f1256629a898091b3123c45144a1894225020eac5a903a9121e2f88451090d0ade27e82b691832304528854114a5230629e853f149d22d624a895884330a5c02f844d195208622acc2e50d79144628f853d0a2223ca095c12b0ab122ce29f8b86915b015c6b348a78a7e0f744ff84cc901b13b445345a58b4a335a3c1c53f178100be01780e888e730c42398c688f030a6c44f446d8f021e0c3c584430b46139c2a988d9162214f440688d5092a228c1ea85450e121b7c236480d8aa62c4446c84e708d613dc46988ad113e224c0ed818d101a23fa456c8d90a7a154c588829b10622cac40b818d0d36224a442c24b0dcd1e0e27e83fd07f61e0c4608503117e33ec2c781af0e6a063466b88848f070ff4209878288db15642368ac28f0733f43c1478189ce22e428184fd116622d43c08413115a2d7c29f81bc972f0ff45bc4b69972e) (q (ReplayFast.packedGroup 6 0x10543438bd509160b0c0988374890310542404879848208623aac75510f21ada1e5c2cf0795085e0c7821695c314fc46c44c1891e13042a28ae10ea930461218c10995f182430b832e94ef017c5ee44cf891e133a46cc4eb11b1259e42f8966908310ec42047f183321fc237eca770df9322e2e685d108d2122c1d1834d02a2001a45dc52111751be628f86f8844b13dc11241258b420492010c5d700412cee2fa8c8a8ca72cec32941fb853a07ea5e8c5db0446052409c4aff840e335c05a84e095d7060c0f845bb8be616ea2afc2430abd10362fa840d15fd101e1dc840717a102ae2cb80ab15d52e0e11b832305190c6e2d3828d0b221772144c31b0511269622b8b830156269255cc2e716a900fe191831f01e62ae401f481186522042646c77f052e1dba631c44d06c5314e079814101dd2d5627b8b54980f05bc4748b7502a22c725bac5f502de316a269c4d314c92d0e2808b42929f253c19f8970964713bc43e40a381461faa093c609024e03aa572c0a5016a006a562cc0714d51a6612789f48a1b1b3c1b385a30aea27bc34c850c8af702c40b48207055a0aa42bd8a95807232320b5c16b02050e1e5728386899f06bc27584cf152d299e4d88525148527964c484ef12f910fe4f28865087e21124f2c44d08822682454c4f714cd06de0db8a9516450f6620a83d911520064128845486872b144f24285831a0d0c142820688ab2dd466b819108a922760ca889c92db0304056864d13e52276326889c8e831d0428c896c975f27dc31d8a1c95972b2c1e54b138c5620222e0c5a10b81265e20183b918c608ca45ccbaf1625214e45c899700be214a628c3ab066d0b8617083ea94370b5c1ba48f3872623ca4c7c98f143610f44ed48239046314a59bc5a1166d2b5e3be84470fe92b061678ad7172118a62248628957b124410449ab900e14f440448d398a2236c28f88d2915303044d548239046147c3c3462b8a7e200a158c53f0c5506b60d6844305622b04454469993de1a644ae41ad957a06b24d6c9ad1496147c29289b88caf195c4e9844110a532b62d085a30f9528364f88a410dee284a4d6c5210a3e26b24d5cc9d1559266e51d8463141924d6223899a91a3168449a48a98a7e28da199c30106651f363ed86f70f99229645485230a42147c45248a99152234429489aa9153149429388a899531f743e886f70fe5314e411878898a3148c2938a4a979f236c5298989148221fc4f84bbd8b1e166c6bf48238a46149c3fd40bb817606440cb882294bf17cc01048a1979e2ef441e486f94be072408b43cf852e017c43743bf91420efc00d42f3879e0bca608c18f04312926524887b130e30445154c3b8fbe11943f54c118b42196a22ac81d18a50dee22a837a97bf06fc5dc4bd98bde0ab25e3c1af022d2f1650a894c977f163c42647f980fa34923f3c7e704d2099460847e78eba31423e7c29f19091f0664282a88aef1f3c3fc87e70aee1f021d3c295074d031600b801301892e6610d8cdc96d7075c0e881c918752c565e38bc50a122efa584ca1308ca28b24c6c53d02551a660f488b88caf112c34c4261875e098432b485f888a10fc226885e8903113c2f883a9090123ce35c86cf11e62dac2c148af937e112c42b4841888210fc42042cb85360f720f5c2cb03d50b7e0cc82de85e312542a088a285bf14c466b859904a6094411b82df05e2006a006cb09131a0032179c8af17be0bcc3554a5596ce2502342c19914aa335c16d82eb10390bbe34282ef16292d9e12a81f513e92d2e4c28cb50ccd0f665ea823503220f624aac00312a902f60cc82e70fe1010605e804095bb207466b486b89360d92315c7ef072e1efa05ecbd905c221aa055c0bd01561932020c62b017e01045ec4adb8b1e2d9c180881c8a8714745a541b1892a150c0d8496795ba20fa3f8c96717322e0c2cc8b748b77170c2dd4667930a199a31ec7f10c792606280898090c313dc43049218bea248253bc50315b5222e2e8888a930b1274623402d8b9e00b4115437388760dca285c5170a1513c622484f08833112420c486b90d602ea06aca77130a03520eac52f03a9329e2d883050772100c1f74aad846a1a1a369c6d31559328e1fd848b171532564628c950da607a44b44c95955a07a44a9c95308762552584c98d13a92ab658489d8935314f436e87051352156a11ac2e905b20fac64e8aac846308c464a823499430ee41f74c9587760faa059c0b308ae04da41cc45710712e4e29e8b1a8d3b0b9c34e8687172602b41dd8cb491f702c43368169040e1384019803911f530f627380b10cda05a41038bf904a2094c0ce8c3d191f175462dc247055918f605f863d15d6067462d4873882a21ca646c21f00dd322e1728b5108a214c42c8867c8cd30b9c1198669093a0faa544c0d514ee0ef454443a7876611941d34c85829a03c2270c5ab09ce13825aec19d16b913862708303103930962fa816f02052b7621d8840844b1534112465b852a196a55cc0f3012603c2353c4030d4d26061738b4284bf107412f841d130225022c3c58709c1045e55c8add022e309263fc195187931f61d28b6305ca15642ef8d4f093a198244ec95f0d7920e605f8204902b20e440a8295113920e614b8293107131ee05f8bd918c7082c630c2e905b22072021c0d300852d9e2cd83ee8177) (ReplayFast.packedGroup 6 0x19340688050804b009468b88610aa10096012852b012a00cc326860f063a2c02012c07f05b60b9404180951a2e218452c8bdf018e0c74187803b0066345c02d88c1004a037403340259182016c68b802501b2019e58280c309890096460805b07b6009458284c4804b019c01240c79a2e21842a4407f9a2e21842a48083012a00cc3268b5104b601fc20885db0baa31141d5407f94b2345c4308083012a10441968301196a01fa012c847018e321c5fd802517d9030e03380c2818f319c64884cb1901019e03380c706ae2bf2063cc690992320a061cc7304d2308a04ac0831a2e218452c803300d2186461c854900ff345c02d80779182194403ac1af18e501a600b801514c1019e27689b880c70e041ae807f0c36018a024c5a10a3e0d62006c49100d20de41c98510800f05e421c8067000e1bec379859519ad001e2cf8007104a14b42988b710da6263c00680490486063c03a40678b3e001c412818d00ce14b42988b710da6263c0068049048601d6277821080cf167c4128007040210e437d86f300ce000c0fb8c950d36020c0b840678bde140c2df40078df62314590859f104a10e44e1802d001a01a429a8067000e0ce43a886d3092210e44c781ad09de210428540678cde09140d681e2809325a44a9404597c613bc4ab4009853623fa000c5910a661c0c2e180010012064c0ff40098b2a16442c4859305ca08da000c591134600b42998201000208ac3d4807706d60dbc19188f7000e29b40b8817702a609ec14c814d01f205cc03a8009020a142411c80451159000629985d1096e00b400080171682353c4404001805a2f7c0008d4f19b60ab2000c4b70ba216242c9802d06a614cc114860706fa360419c82bf0652071c080800102ea03fc0b88049071e00a411c857d022a05140a0816703760fe42818736805b05840168103096e192c0cd82df0cf6304c04a82c300ce19140614067805a304c08184b70e5a0ca4322814701e100b616f845900d214cc5ed82ed005a19ec6098095018e019c54740c78cf6304c04a806908b214cc23d402d8a66169c0b482a30b2616242c88595005a18b466b8237002a031c09d4103930a199c0b0867b012a304a02dc93d02be291402d898302060d8c31a8a4f19361d44528810b0a0e0a0c46085491756063463981c10d7609c40188c2286c7016c14e89828507042c02d89830c6a293c46081e11589057e342810280b7040c02d8685127902ae28080aa80b7016c38689eb149e291412585470cbe1c1c14d85e50bc61424141842b144d016e38689eb148a293c28c810310ee2944122852f0a8e1a04368815f0b06078429c8229153a016c1d283a913662a0c4b383628a8f12442d0824b16d6151a43bc70d13d629145138553149e0ec443b86d11182160a43bc4910b422aca401c29b14b51c3649e8637100517262d08c10820724f43868a3b020621dc513827f0b92260a41cccdd13e91c3660388028b93093c2e48cd6820724f446a870d020617d42bd88028e1b24f451d88d5149e000c4c1887f05362dec4f584bb10721c344cd85e4847b117c21d837f101610b40aa823c96d70ec451343a38a0231f2081c16d0bea04345b583a302062914527835b02b6063c22e853714a12dae2fa8b6b0b2a24f433688029967145c30942378b4e08dc2e7859c994b059c241467188c619c458d4c7987fa1e5a24ccb0f09312d463268b50956f2adc4494a8d951a20b261bc4d704e52dce2918b7284fb0a6c13e4be38a4e13bc5b9489f9192233413f889e97bf066c0c9801a979b12645dac1cb03ba2ed2550c26715412ece14d87b4971f17545c74bab89de14f463c4b278606161a198c1af144d0c26184833083ef000c0fb48d1891e063c29384eb11a1255e4ab8b2697530a5c4194b198b462c625b5c5a716d52e9e3c581e90f692e3618285b107dd08be22b822e96ff17b45534b6b8a62329215dc415057503de2838ab101ed2a3e3268a8e968b2d1440440ab85ce02ac12d4a47814217fe2ff80e88ccf1b8c00d819b0ccd2696290878292cb14cc24f8193046d0bb617689a491b7236c43e82191371246e29585010be60e945968964920f14ac28089f31236241c61b49bd8a8214745ab485f8a8206f2419c52310662dca3aac75517c62f7a376c5f502de1bb458e47678a7a06f2356c2e30e5a192c1c9885e8a2314445bf850a8983147c277853f09821b7c2ad81cf19650f9e35683e680c3147c29f86f90982073c030475597c62eaa0e8c1d116d62ea45d341d1839e06fc0e88bb28b8f15042e387550ece2b124b3ca3b088a26ca49ac5a10a3e291a0c5c48f0b8105ae0c5816b0cad235e5e688ee916f224c14988ee80cf05a4033488f937a2c6a42fc339116d21061c983788e7324bc39c890a8e87175c154437b80d60dea2ecc85f0bb118c63c884430f2d17664b38841126912c63a181bc895b2cac0de43a1894a12b4258848f0a3e299a135cc9d04bd05e644788d71201056e1d4846b0aa616ac1a9852d0c6217640138179022a09ec0ad826b0741222e03485350bea2a9c0b6888b17191a6e05881690d36019c33d860491e714f4090898d11e61c1223dc47b018e2d02322c31f064a1cb2057c5890c89019e057806680f3006403c4c0198021c22659c1c50e692f56612884c8917335c103825115c904c61d1845105c6))) (q (q (ReplayFast.packedGroup 6 0x1fd420187df0fd60ecc22f8aa90f6a007c12789f503c22af4403404d883610743d08415083a106c3fa84030fbe1fac22f82e715ae1df440483fb0fe211a43c58523052e090c02687df0fea1fac22f86af0e0a10dc2f087c5165a18aa026c367048e2d4a013c52b0155007e3d08027003e01da013c077009a1e7c0488393012a1e64061879714fe0e5c1f0878f0f36106c27e82e306760cdc0138b8e818701343cf80950f3202441c980770c0611741f080c2812b1bf403b409180ee024437e8798812301343cf80910f361a441f0409189fa01343cf851f09de01dc2d684c714fe184c0de4077812a1e643d0879101221e3c167804d0f3e14842778077050e1e6c29f817480ef02543cc87a10f2202443c782cf009a1e7c3cb8077072e22cc209879a812b1e8404a87910f421e541d8804d0f3e02443c784a1050e1a443cd853b0379030e143879a812b128403b40918f42024403b828710921e6c22e80950f32140c2aa4095809a0f843cf409181221e643d0840b0f2e01343cf85ef0cca1e6c59e83e0812312843d0404d81b202443c787a1009a1e64061879b030e01dc2828421075230fc490811503421dfc038876f09d629da026c5eb02a613fc0268076812303643d081870f1e17ac37e850508360cec3cc809107520ae415d85b9082d02460c3819302ed01de003879115de1e5c3c98a7f18f20ebc06687a10bd6141404a879901220f1c347817b0a2a01da048c5050bd6154c1d787110e1e0b3416982cf0f1e14b426a817b0a721a3c58d8671060e1c1c385809109b211f40ab8477070202241ce86890682124c5f540958f2614ac0bd868f14ae0b244718b430f3602540de83930a8219c2066c19b0f32033428187a083371e7c53f87a1019a13f41f0879a819b1e7c0cd87910f2631e453f800715de1e5c06681bd09de14f41a48b9318021dfa066c353075e1c443878799165a2d943cd848d0a7e2d7c0de888f060e1c1428b8af5019a1a3c37382b30c76093401582d483371e443c98c79000e1e5c3c783970ece19c203bc7910f2631e40038aef01b21e3c3d0850500ee066c1c985730efe323414980030f19066e3c8879318f229fc00387970ce21bfc29c829b0ade1e340018c8c82ef1e4c3cb87a11ae21c143478b970f22106c0bb8acf0f3d064e3d082ff0b1e274453f879b0a0a0a6414d878d03de326c27581af08d231ba0bbc7a10f2e0e5c00f817681871e842d680c30c661e42061c7a10b5a1e3c5818799059e11243d081ed07f613e42f589d101861e4c53f853915e60bdc28784df094606ca0c3c9d10f4105e628280f882ef11ac53f86fd0f3224fc3cd85ef067505d646c874d14c505ce42c81bc82e3060c68b822682cf113c200848482c321ec432833f1089028e051880682a705840a98501163a03e20b0c1510be2054c154415f8b462d5a0a9c50102a6108c07c4153828a0ea4652413b929e261a09cc7c515561df201bc03700721aea098cabb13fe22d208ac90d0f31003629e84590a6a003201dc24b052600ec417410b889e10546888682807715d401d4105860a16c41fc8585177a164c2cb83be81cf03e43fa80a901f21e5a054c0f912a225341478bc519fa03540db87ef0b1e162c1fd841b01061f5c10580070f92026405083af04820f24349868d07a2039c64f80a90fe613b458783dc815300f40c68c390f0a2a5c3f68b65113a1eec05483cf0ee904062f983a281ff02a422d4025806a0654012895f066632d207cc0f901fe15543be40ff8aaa03fc07c87c50bea11443d085ab16761ff440381010f1604c43e9884d089616541a48b811011040628c8535187225644048bb309de23ca07fc0ff0aaa04045fc87a0820303fc2aa8c391012148422680f90ffa04043e982cf0f4213bc08182950f6a093c0ed86b51a2e065c0418099182a086c14841038b42333c1bf884f031a10a443a410187b21e8207fc0ff0aaa1e2a07fc0ff031a063c2aa87a119ae1ff42cc825104a6312a07fc05f06a603fc07c8071153e2a1c0e581dd1a2e020c53440ff80be0d4c07c8219048207640eb81c501fe0404304807b1759040668b8bdc81ff02640138be081f319d407c815106b503e633a8bef02da2e1c2fa8453064e121c62d81490272087c111831b015e0c442aa80f90b2203dc6c084da81f319f43d040dd8b4e187a06cc7a10ac6031c3cd879901b2091448681a109d606bc282806681b325dc3d040c789fe25342c5855881870cec2d684fd050e19943c882770f2e18c43c982cf07f6223a04ac0830d7a1884160830880ef1e4c1d7879714fe233c38088bb0c520e4c29c879f15f61e62033c1b91881014603389d500ee2774028850500c1019e03388b113ba24040cc8503178901de59089dc80cf2774033820100ed019e4ec806713b6001c29e89011642275c2a48889036e13b459a883280ff12542a0803a80cf019c4ee4077852e0a4c4aa884a80c3276c4ee85ef13ae13a403040678a0a01461a287c8807714740f4824b04f900d601d889b093e2b7c01280348077089452c88c1004a153c0dc81c0806b06d45b4402594b2009401a823b0b32335c2d3858b16aa16442cb818700b600ec2a48076806b00ec0288533006a0594647405186420bac187802514b20a342cc864d14ca024c068825d0f4100ee0128b4311360c3c175832114ca) (ReplayFast.packedGroup 6 0x2c5c3668912822f17bc67c858f0142082c08b8173197a141448484c10a06240a0b9c5ef19f2163405082330b1e082c65e801f0646314a08bc5ef19f2163c050820b045e08d408b801f170e17bc67c858f041632f4273816f02e611443a182f91036208414c8241159e11944d2882a822f08bc5c385ef19f2163c050820b162e045a11ac22f170e17bc67c858f0142082c58b86cd103e045e00f8c43112e051c0b781af02e6114430481b9022d08be2f78cbd0a0a17bc366822f19f2163c050820b197a245c281823189822442117c3c3000e17bc67c858f0142082c061801f07fa0ebc2f78cf90b1e0284105885f0453118c58d83070e16032c23e873d01d9089e2bf80c2844b05a42f786f484231844645862483f30b9c51282330b360ef45ef883883db216c22589c482f305e40e281c9173905e65cd81d71809049624783af050a04920afc7f7178e1dda073c24f11721aea045c295088e022c290893308d60f6c234808b06a60e5c23584630aa60eac5be408b82be2c8423181f90116039c14a84470d4207dc4fc8a1e82bf039c23181f9052a111c35081f713f22882045c0e701160a542238b5f126a1c14385865d0d1e1a8423e89f902f228844e587e312fe163447640e781ce1bf40458b2d052a111c23181ed04fe288c4e685170a7a057a0f6c3db08d611a42a9808b165a039c2a486fd052a111c231853f16be2e24382870b193e0d6432e868f0d4211f428b89f902f2273a073c08b165a154c2a48b2d052a016c5af87050d4227e429f844708c60f6c235829b08d228ac5c485171aa9022e0f6808b052a111c23180e7133e1c140fb89a7056e1ef20f6c08b01ce07b428183450f7d07b604581ed0dfa0adc3db41ed852a111c23183fd03da07e6382899e83db1a3c5638a570a2a2b62045c447021a09d404580fb04ae14f44db40e796be1c1435089f91342111c14a893516be1c1432e868f0e1611f40bc86a113f2039c37e899c82f30a54223846307fa0ebc1e48c0d08ed039e4c880e70f6d022e231846b0bb2251441f899f052a1c140fb808b0f72039c4d0408b9086267413f894880ef087c302404980ee05e40f687b5011616b42da85af0f5e01243d38463003e06bc0db8c6f02a2053c24c408b81162c843da408b8f6a1ebc045811f0f65022e0f6817900921ed40458463081e1e9a045c53f03da0fec0bc804900ee1ed438a871315861c1438387090d1e13642a2860b069e009c20787a5000e1e9c2d1863b075e295c045802b060e125c373826f099907b60f6801e83ef16842e541ed8f6a17bc217828f16421414281818d0f5e1ecc37c87ac82f31ed414384210f5e06bc0bc87b301f2140c3d68735031a07b20bcc1790f6907b6217801e80ef1ed403b81ed0dfa1eb203bc7b50f4a1ec40f687ad03f207dc3d9821109da1ebc59682870f4601241cb83fd00ed084627380f9000d07de0fc87a503da1eb40a9804907fa001c3d887b5018e1e8c28d81f70f5e118c2a08af5111e0d5433841f983da1eb43da84a10f4d07b60f684ef0f6507de2b187b483db1ed427585630f5d07ae2278235046107a614d85e283c7253461c8bbe838f11241e541c18b52188a0ddc39503d506b63a08a488337145c4d4419380a61fe20c3c5210abd05de0ce889c82eb112456040638a2e2632014c02900c505ce2f6816785fa109453c88110909048e226812280ff0a4c03f4157976a2f0c0e48c54800317340004115877217d4431840102ce24ac3088cd507e5039e281834481b31d8442c40cd8a362142061c0c3125a0334494892f0f2e0d1428184c1124d0336590892e818724bc2b88796817f13ac54b874d05e102f62f7883681570a6c25f407b817a1e82024c97b009225cc281834501cd0126590897519fa258424784eb0156014400383af0f5601ec02480a11582251a055c7ab0c6e2392024c0ab12f225ec213834509fa25d4470858d01c634340038ae107360122055c97b0a0a15c4073407b884e33ec2c7820b11c9008e00e802317cd01de29e8670809b249448c817311f9009e20e801f000b013420e841b08061f7c20a87f507f601dc0028457004e02fc3fe822f0b421fac3c58527047a0a4c2dd87b4800b106c20e800500f61e2c28e880680f7001420e841b017a1ff428c8806800b106c20a841d15ae1df420187df0fea118c02683fb000a02f43fe85a10fd60ecc04883a70f6a093c03d82990e3e025608984be80f70a2c4fe80f502aa10c2002c41b082a107456b877d08061f7c3fa8463009a154c391872107f61e2c14b807b12da1ff42d0818f0b02202c6aa8b57070a02240aa8299047e17cc1558879000901ee20e841b0efa1e2c14b841515ae100c3ef87f508c601343f58469012216843fe850113e6260453a82c500f604e40518be88123118c1ac8d55074e1a7c14c87b516de361203bc41d083610543fa804d05920b8c1e682e706320c7c63087c50ffa11142928c7b0efa15cc12e878b100e063414b84910b81013620e841b100e01dc0268415083a106c3fa880908061f7c1fd80910fd6028c1d9843b0d5a0b8c001878b0f6a0a4c04a86d5073e10b423e804906e614c43fe40959012174c02d8b2d0ffa26ac0fc4091883a106c40484150fea1cc43f54077883a106c20187df082a118c3fa404d883a106c404804d0ffa147c2d0877d082a)) (q (ReplayFast.packedGroup 6 0x33fc1dc8939013e029c17381450806006431b838711ae03ac00a843f00ca0b2407b875101de07840c483f70247059c0d688c1038503be3a8801911ae10fc0328b4d0baa0aa466a886700b62ac459b816681d709ac2ed81ff1699029e201801919fe0dc404f814505b20b9c1dc8939168e220c0a381f514aa219c0da812700b6221c2a4807591822ac42838074813f051416c82e7077224e404f888302fa18dc0d2409f81ee0b641dc8939080616a404f8ccb00362504068812301dd027e201817301a2029c04f814b153204fc18780ea82e716bc1b88cff031a0b6417383b91272006c0c88065070e235c2d885af00b633fc1b8843f05ce0b241bb818b02cf28d4510880312f905162018a2908060c3c0a18c8481ef100c2e88729003216241dc8d11171a32842a8830d061e15bc07b4123861e0c841e04117960e250a071c49d058d03163a08923005a2c4205ecd17165102e62c789fa807f00fc27584ed0ff500fe3fb84ef100100662f78cbd0a0a17bc65e81170a0633e42c7803f170e089400c80bd1099006658b85490bde1b3405c8117197a140c217818d01c61be401f82250fb233e42c7820b170e0064041853f09ce162422a8aa7139226d406282990bc60cd438383930a8a0cbc17b81af09a103162f786cd044a035458b81b711ba1f9c47383df028a073205ec5ef0172045c65e8503085e063407186f9007e089429f8cf909ce16341ec844f094e0a2422e8ac30e12182c5b98786803300640f580c4807f045c217818d017217bc07186f90a7e32f42818cf90b1e139c366803f0fb219b431b8857115e26fc2d18ba9117e02f43838545101a280a05ec53f0bc60b2c14c80bd12c500fe08b842f031a02e42f780e30df214fc65e850319f2163c01f8b1b0bc60a6450c82a7173207ba01fc117085e063405c85ef01c61be465e850319f200fc273858d0e0e15140918167021220344f04167901a28c2091c53f0c6e34343f687090c160d3c3de41178bde32f4281801f01c602e43668231022e2b0c3838545101a06f208bc45d08c6045c06140e38bde32f407181230a061fea091c21b085e06340f680b9091e1294071803f0bde32f42738cf90b1a1fcc5c3877b02ce1f4422783d91a1a1bbc41187890f86055425582970245059e07181ed0fe6086c05c848f02e600fc2f78cbd09ce0f0c1d7817502ce1f0a10dc0e3003d07b60b980b901c6118c2f78cbd09ce06bc098880481c705cc05c803f0bde32f42738cf9043610bc31b822503da063400382270c6e042407189ec844f086c217818d03da089405c85ef197a139c51e82f10e9a29aa10dc173017217bc65e84e7162e06f425882f107aa1c2458d80c3022e23a422e82990bd107b60b9803f0bde32f431b81ed0a0604244f141ed8bde32f41128503146505ce05c85ef197a139c67c858f0d9a245c2178503031a28143ee866d0c6e07b450780e38b1e18542e380e2829f112c41940bd854e086c0f740b98bde32f42738b17017a05cc2178503031a02e44ef814f14d6279a0a7c0b9162e02f42f78cbd0a0a27a427386b90336279a05cc173085e06342f78cbd0a06141467c858f04162c5c05c8b8709ce163431b84a7089e053c55683d912fe0b24144817d114a2c9422e88010fee0e8435b8c9f036e179414c82a70c6a090440a88c7199e267c550835f129505ce05c80bd0bde32f42738cf90b1a2c5c48284a7089e0b240b989310a0a0a2449d845d174206f20a7c5ef0d9a2a240a7811682e702f458b86fd120902e605e8b17017224140b986fd126105ce58b80b9044e23e4061817308c617bc65e84e70a4a141449d83970962339a113c0b9162e02f448285ef0b8a33e205cc173017a17bc67c858d162e32f421785050a06063405c8d0d00a227a44ef8463045102e62f78cf90b1e082c05e8b17044e264c05c87be844f17bc67c858f041602f458b822700a202e43f7422782e6118c217818d0bde32f42818505017a2c5c11389e913be08a629b89e6844f17bc65e850519f2163c1058b1709ce02e44008463072e32cc3ff4173817a17bc58b86cd1226270431b87da817b17bc65e84e7162e1b3405e8913085e1414281818d141628045048c09033502f61e1803f0bde32f42738b17075e02f421785050a06063408481731472290c0b38a67038e26c20b9c5ef162e32f401f8503021205cc51787f7044b23a40a8811682e717bc58b8cbd09ce00fc217818d075e147c0b981c7150a1ae40cd89ae838f0b3c27a81c682e717bc58b8cbd09ce00fc217818d02120f0c0b3817314d628da0b9c5ef0d72066c51b41678bde32f42818cf90b1e16245c38b7f17a9042631d868f0d5e110c1fe84630dee11dc14c815511b902f601f8b170bde02f4413844b0212189c06141098bde2c5c00f816f0212059c58b85ef197a139c3a182f908a20a641208acf127629342588bc0822f05bc2f78cbd09060ca43e0410988ca247a05ec03f170e030c37b8299017a007a01fc5ef19f2163c050820b007e089400f403f822e17bc67c858f0142082c58b8173120a08bc65e879b104e04241fe83c5018630940b788971886182401f8147157d04262f78cf90b1e02841058117162e32f4281893102e62414413844b0f362b3c49d822f075e139c0de84b109e2042411488f9044e2232117c1170bde33e42c780a10416) (ReplayFast.packedGroup 6 0x1f7c61d811916b10086022802100f21ff403a81010a5a16ac33b4079808a008403c807b0f1614b42f98245074a35a203dc079008a00842d58201040617cc40784fb0d32039c5cc85de80f3016c275804500422ffc3fa87eb08c206bc0988806806f0a5c4684021806e1ff403a8021049e01cc42640759872011201bc7c500421f4c2248045006e066456f880700b615040a987f50fa614045a1803505921f7c5c5888e806f011429585ab006e19dc3be4037808a054c010852b0b56043422d84e280431f14022824f0b8631ec3be844d00ea0a6431a802102a61fd410680790f1600dc09c8529052e01ec435805b193602440d78a8a812326f4403407b8fea08343f587df08d22a6c0484079849e1b0c3f881f505c10086127807505320a2c07a863503c21fac3e280450b861ff402081d500421fd43ef880702c6361203ac0790ffa01d422787f500f61c146b887df0042010203dc0790ffa01d422787f5041a1fac3e28c7b0efa1134350896b0f1600843ef80a3192d01e6022896d004e07e44c04075894a010402285ab0769011640480790ffa201c4d580450f1602ac05d87d300ea01ea05dc0ab0f8a01e440388090ffa13bc16780a30dd502ae403880900f21ff427789ab008a1e2c29a86c10e12170c5f887f517261f7c1b887d30d4a1fac106883b16da179a03cc9ab100e036405d8809018a13b402d88a90f16090c03c86dd0e0a1574090874907262d1414c845d0d3a18d41ad87d303c21df409c8ae70b460a5c185407990120314276805b11521e2c12189ab01b21f1405d80790e12182c2ae8b450d3a1f4c2d1844906ce0a5c055877c80f31b3c40380d91012048414c863503c201e2062c9ab100e02ec404824f018a016c45484f70f162dcc36d8c9f02420a6431a828b14fa051c24c40c5818a0bc206cc0bb1012093c40389ab165a016c27684951146031636283d50d9e1c243b440bb9012145c403402d874a1cb435182bd0175003606289ab100e20242d1800d0f8a033401687fd09de0b3c37487ea805b066406c400d809200343fe802d0f16090c14980a71066063412c400d89de0d24006878a81b318f43e98685019b11242d180490f162e9c121829306162c64359860b169d02ae4048c1700f5029e3c58049174e0a4c655407b8fbe201c3e287eb18760362039c78b0f8a12940c7880700e60104229816d0bea1f4c224873306921afc40484290a960ea43ef8ca316f101063fe878b0f8a01cc020877d0b92120440440738f1601cc14b82930efa000c024407380a61fd43e284450ffa201c24885190b421c841a583d307ae01cc3e9807b0f16063c2e082c905a2009c5c287eb0146083409c8cb1019a0d841db81e503ce06ea03dc7fd100e1f1403987d30a3216843fa844506b21a7c01087df08c621643f540738fea111428c85a106960f4420c81d3169100de01b807280bf2a3431a88a080b323f4416805f1125015e1fe817a80ab28540fe4053814e01ec06e876300a602ac39380a70bea015402c875b0882015c21680e3086a10cc3a983b308ba113c0858757015e045202bc0a701ba1d8c0a9876d0ed6016402b86d50cf10376029876b014e1b1c36b86d5097603ac071874b0ea6170c0e040538bb6173c28a876b01561c9c053805900a6015c077876301ba054c397876d052e19e4121821481df14543b580ab0e4e029c02c80530d8e1b5c36a83d709720f8c38480ef0e5e14d4297874f0eda1134631864f059e0e4c3a9855708ba1d22077c05300ae0a5c10b40eb81561c9c02a8057052a092c14040e380aa016421680e281571d1c07780ab014e05b42fa805900a621cc44587530e9e1dac07584490a3619fc1b0839302a225ba077c0ab0532016402b876b01de2abc3b640ef814e1dac397874710e61d4c07586b708a605b408681530ad21d8c0c7873302b61d3a075c05500b21a7c071c61d0eb502ae33a80a781c6029c077874b01d6016402a875b01561d4c30e842d0e16247414c8747049e18d45488183028e22640e640ef81d6016402a80a70eb602ac3a9861d085a1c2c4cf40eb81c6029c230875a8157029c39186370e8d029e00c80eb19fa029c20d84270e2a001c02a871b01561c62075c019013e03ac077841b0e2d03be109801907f6015402c80570c3a1b9435282c907ae06f4363873b0a2629bc08e40eb813e1c6a071c75f0032109c38e40e18032109c00f40a78d6a028400c8427083633f438b871902121c7204fc427003101ee210801880f3201c051867910110086010807500da1e82010c02108060ee42d783ef061a07ca03ac0750322008416c83eb132d01d601082e905b201e435540218e5201d401040798806030456d8cd680eb0dc40368ca70d4e26642018019048a01ec2838d2d18a101b62018371077233fc49c809f0e521a9c4ad834d00da01d420389650bb601e4574889080f31b6411640758bb60c040718079045a04cc657406d814e0c1418083b912720dc467f806d0806027c39485db0c5e0064122854f00b6101c4b28074814f0dc404f80a7133209141d540a78806027c3538729065e038401883f102a21d0a04fc2e7077224e467f80f708060dc404f80190c6e0e1c03280a711ae10fc075801501de176c2278b4d03120fdc0918617110d03be0778467081903be07782048247078409140ef86e2)))) (q (q (ReplayFast.packedGroup 6 0x224c00f8353043220b4001802f11de21fc4854057803e00d4107893700b630e427581af03422adc0334055959a0a7c0a0849903a623aa01ac52b02a617cc01a800d003e031c02a8019023e05dc20d858f015e03fc10540358be614ac0a98501013e30e404080c31126241c552890b000e022441681bd011a150c0c68057006a2462046cc390a56022441681531126030c2f985a7037a0e8c43f88fd11de0864271824114bd022644981530186232c0de887f11dd0206280852b00d205dc434407b8d3615ea029c1db173218d2021c41f00310096002809f123224bc22f802500861ce42d48079105a11a413f88ef0b86014c14c81cd030607bc2cd80b880a7027c03c882d000a246422f827f11de179438286a100a6250c407804c80a7001422f85e50e0a1a8464c83390e1611f421d882d04fe23bc029847907260e5c47e82e315920b741ba80b716ce01aa029c4bf105a0554089811101da07dc05b893705ce014c47e86d90a422a6c32340538a620bbc1bd404380a6027c48c8745000a24bc22f843b004a0ecc021894300f6242c040810d02d203b405088550e7e1a4c346868f06720f5434b86af07ca11dc23a843707020ad404481a7072623f432186410c7e11645ad8d3d02ba12f432a82fb03620d1a040c919000a24bc22f843b105a11a460e8267097e1c7c08786f680f7027c0028919125e117c0128079105a11a460e827f04ce23bc14e8c7680f305a42db4043813e0094021890700ca24dc48c8005125e117c1d98469183a098c1338835092206f2021c09f125e010c04f8005123224bc22f8c3908d2068455b8c4880eb11a46354043954a246448d88fd1872001422f83b3069a06f419f8cb119122a3408388b6804b027c0028919125e117c0a380cb076611a4021873900ea23bc13f8025105901d614e81470516166c12a825f02ca1d0a021c26d0532099414d8c6b15d623ba01bc0c30dfe11d413383e6804b05a40594005806e0014012809f1249009601b8005013e288434288c900861044034802509ce140427b8a2d00b60cc429f82430a46156c36f86db0a8a327c26882cb07ba2b0c17b89710532117461a8a9880d3003c03440438d0a01d403c804302a62dd203cc09f13ee1a1431b89d30a0213dc5ba8331036e287439b84690d6101d604f863700ba27dc4e983fb0846287439b80430a0213dc1958a2d00b6297429f8267060d010e04f863713a62ce434288c90b46010c05080b1014a2ebc4328b4b08520a5c40c837e8087027c31b89d316721a1446485a304161ad41248971105e28aa002c00d0fc6007c2f7801919fa001421085030faa1f1c3f081fd0212163c0944037806e003400f801919fa2c8421081b70fca1a2c23481af098213ac63785050fd100de252809f124a01d40218a2d006e27dc03c820718a6013c61c860480f3129405080b500f2093c0ed89f518722a0203cc09f0c6e274c4b8829b0dee1bb450e4037813e01d44928079010200dc03d8cd6806f027c4928079010218dc058865710ca02d40218a2d1a2e30e425288c9034600dc0c0805b09f629c2040c0b505ee0c14180805b15ca2b742678191119101e604f8043145a01d449282070416345c128807900b6020417b8301099e29840cb88c88103082c03dc58f0b36034c1fa407989f62a4a021c075013e249431b89d3098213bc02d807b13ee0c140408b3900f2082c2cd804280f3147c2d080b1016a0294432838b011a25c403c8830811b16ac2e1824f03b627d40be83be810328a4474407b8a3e027c31b89d3075e01ec50e85f511d22e1c612816b10ca2684167814d0206225c14a80a112e21b2c0e3407b813e18dc4e983af07b611ac22183fd08c611a4649807b00ff1c7c58586f702aa032c5234075813e249431b89d307f6108c2088a1d0e6e27dc02e8075145a130402d807b14ba0cac07283150b0e082a03dc267060e01e629e8a2a80eb027c49284a50be6027c20889f70c6e274c2118b39143a0fec61c88c914560c4c43f8261011a25c202ac5eb09fe0152039c081185d0116515887b130e262c50840418c16061a016c041018202b401683bb196a2b72020c2e705e606740ca8027142d00b6173895b0019008643e853d10f500363d08021001a1f1401687fd008a1e2c0208073031e1f4c09c880700921e2c1498525174e26543994045987226ac0108bb3005a1ff461c880909de00343e28525009207a40958705168a01142488806808b1ae42d0888514f62e441d682c90d0e1f4a016c02100921a143c5802d101201d402d8b1309da011203ac02d101200343e286850f1614a4010807515721f4c40389ab019901d6342878b005a20241218021001a1f14294818d032a01d43e985a30892029c403407589ee2d740138c9d0cd100b6342878b004201240a987f5005a016c27987d310fe201a016c685100e0084024807f0f15003600687fd005a1a143c5402d805a202400687fd165a016c2768b1300420124022cb730dba1b3c2e98806801b00b4404851f0b4200343be80210092196c3f5400d8fd6008463d87d3005a10f4006402d804201243f5891b0ffa16840228c7b005a1f4c3c583b1100e0a4c2488ba7156a2bc2022c7eb0efa01141b887d30762008402480fb08820a545d9827f0cc61fd422e84090b4901163f5802100921df407d8441052a) (q (ReplayFast.packedGroup 6 0x30cc5fb801917ca04f401440098012077400d8499003a0504617401d8012012c04c88df03ba008c100821f003a2f82011c0030012012c1238098803b002400e801b03ba12641c48111028e30aa00dc0090096026414f82a10006316c00481dd0096026414f8c2f11be080410f8be1003a05241c48111185500260048bbb0046004c0068057185e006c103803101ca12646058c6d029205446158c6f07be11bc1c880ce8037015c01180091776004c006804f000601542fa801b006212642a6815118e631bc460803f0e6d006e02b80550bae00246178bbb0046004c00186b517ea006c5f0813d00fa046c43e883d0536315415084050089006e011820b04a2166402b805500122eec009800d009e01a400d802b054a2a5462380768057008c0048bbb00260034034804f0416094400d85d700ae0a84627814917ea30bc6158137010e182401582d718b1015e01180091776004c0404055804600245dd8013001a2cc45998003185e0aa415685fd048e2f84100807d008a00c40728c0b18da052403e8c2b011e04440a8815918dd01165fa81490b7a30aa014c11b1059008e00f809f0046002402d8003128614fc2a48c728047000c00f809f128600245dd804f004624dc01f8029188206940bf817d008a0a64256404598aa07bc14d88ee807f104419e830515c60e2a014c009003e027c5dd804f0006008c49b8ab7031a01545668029185e073c4a1851f007e12643a18031028e04dc5fa8c2b021e20b201fc01f013e2464617800312862cc45978b33053217ec21c80370186118c3b38bc0806f007c04f891908460844002882d012a1a52014c0031286147c2ea85350de20aa40de88fd17c20a640cd806309221ae41ae84a8804700245dd80030936008c0c6805517062c7c647402380122eec00f809f0006250c01b8243006a224a004c00303a6076400480230052196432a803789362d9447e833d0006250c006803f018611141cb8037004e009201bc9190186118c4858739075e00da01fc49b16ca108c5c3882d0c1200d444980591516086201ac49b0dc62c7c0cf830f006900a6011800d03b2074c001863700d200a44f885a3007e2ac45fc8c3d1696236a01fc0290046003402780690c6e000c57f88fb09c20e2c105833d014200c4072804516ea066401f404597961d74506403f800621f4006863713e2225447483ff053200144fa8b0907322792014c023001a013c034800309de13b402d8aff09c20e2c105833d014200c42dc80e5005211fc18180358a9a137a014c0690c6e323c5ba8c7f06861d74503402381c2004e5e2809f01050026004815704ce2e6c009894d0b5e038404f80d4802700240ab82671736026446f801304ce2e6c001814715222e8c30088130d0a2ec413c89e480270a6c4778147173207c2004c0990006002400680131286196432a8b2d0f9e23f421180c3072e0eac5db40138132237c004829f174a0a840068299000618dc62d81510d0a06440cb821f029a052403d8ab1020a2e5407480f11746028421181111646281a004c09f129a162c04c829f174a2544001801f01f202a401f8b65075605442384003806a000c00485710ac633f400c811f0a0a06dc20d858f01522f1410580830142004c14c87cd035e008c5dd84eb0f9604243ec40238012000c00c841b19fa158c2b885050152047c2c7820b0142004c14c87cd035e06dc5e2808301320a7c01a803d1872309c2c481e315ee0bd4037810d03ba008c0394013800600242b88505178a158c0418cfd01aa06dc24c8bcd039607740094009800602f400680091229004e1338b9a8013053400983510011002e4388a3504fe25f2004c0650026015c001829f006a17cc006807b0c6e1bb4576800b05320024450848b005229840c08605014201c4046856500d606345eb83130aa20cf4503808906ea001439b82c901222b2c349868d07a21a7c257804481230144401895c811b000c01a85f3001a01ec004800b005201ac2ed856d011a1984044408d863e0c8c07840898006002c2f98035001a01ec376863708b501c61d2845a805302d402780e9053e297a009c003006a17cc006807b0012002c3768637002600a4035845b074a286a014c057000600d42f9800d00f6052400586ed0c6e154c15f82bd000a054422d8a99074a0db439b88bd0052016c27d8c390b0e30c2014c4c3035e154462e8c7118ae30a463286a901f600a2005c0350006003437685f300ca091405e8081055205440a6800b0a5a0d3400180350be6003403d8065048a1bb405e805701020aa40a8814d001614b4038856105320c4c450863717ae059c0448737082228a409782f700b6133c44f88168113001445e8853011204ec1cc81608113306c1348c5e801716ac2ee80af0b261654005867319ae1cdc613835116ed02060b2800c80cf1cdc0e64065801a17cc3b24057800617cc14e802f80a60a9a001cc39000500260a186388007000c27d850500b600d449b8893017e06f2001c5f3005e00d461c81a100aa0aa400f86ed000630e40fd400380ae06f42b1801f006a30e40d0802f16d2013c5668241112624dc00184dd0b0e14e4181800915f223ba017c1830be6007c0d981850dda000c12087648007015c2b181bd1872224c01a8ab70be624dc032800311fa0da429c800913ea23ba001c0c3037a) (ReplayFast.packedGroup 6 0x11743b0804c801b001c00580c3003e000414c8009013e246439c890b08c601fa005c0010012005c00d800d01aa0064195842101fa003c00e802102a2002c40980228017000400d800d0012005c00c832b0842054400580238d161d52005c023003600340048503002e035400c832b01fa003c00e80210092092c0008149053e106c2108007195a0fec0058003043e00a40af886f0ee61dc43bc81250ef500a600781970046002c001800100360034004801701aa006419580fd0842106c2da85ab0532139c0508097091a00a43e687ee805306bc4538ca88047000400e801b001a0024281801701aa006419580fd001e002c001854f0842054414f8201064a106c1fd829909ce0434322868b17a21d54329818d11e222f42bb834d0142159c58a8ca905622f22010c0190836076c35a824f1732065c11082910de604b460a401d803600345ec81430001003e00d800d0032106c21080070012140c656832b07f6005c06a800b000600745ec817903a2055413180210092003c3f987ed00c21f5c09287ee80431ad4127803d027e2a04148401d8006091a00dc0170016000400484e70006027c31b850700b60534342802116ea001c00e801b000600240008299002e002c04f805b0a0e1a140a68021004606bc2358075065600a40a887548053000400b8069029a00240058003013e141c02d81af05321a14010802308d601d419580fd064a0c7c31b84a50b5612d465a82af08d22ee462b8c6503ae021462683830bf60d4c22d40238c6e027c2738b751796007423682430a461e0a00bc009000233f40068013882205340a18a29062e03c2005cb21001a0004004800b112a05bc21187cf02a20ca4241400b9642000c00b800909ee00340008023029a00840d6863700ba00143a08bd709ce11a439b800b0922004c050820b040e09240c68d508027000c000854d053200242738a0d002606fc29e8c7080470004590800d08220c1451440138026283200bc29d0001004e5038b2b142228fc37b89ee8003000400480030026003400b802302d22c34010802900b606bc20880f10fce0ca42a4802a8053004c00680090002005c001802e8047005c009800d000200240018023005200b4017c41109a61534539402d8e860904273850700b62d840d7841101e21f9c025832306520c5c36489bb15da153c0158cd70d0a0aa40c68d4f07fe017c0ef8b8f03de192445588c10a1900ae4a180c30a7e11ca014c0130101008e009879d0019008605881690bfd005e0008013002e003200dc4631426271c42e801b11850076003886d14820144466801b8a7e168c5d4401791d2019c4748468802733f400480e100320fec2f7800311ba2c8404f8503083610840aa802f000e012400787f30fde13043f6400f8536000c00787250fb9003e38f84630fb213043ed40018002050446e40018026002400080030a0e1a14007800c8003003400980cb0012139c001800109ee292c00b86b5040e082c00d8989031a1664539829b0a72178c38286b914d6294a00bc0cb01ae0a9402980d30035000600b800d00260004474801d01ae0a9402980d30006002427384f7001a02c412080b50716091c010830309ca14e400285e100161c2428f86e0804302d423f8adc803b005c009820b0b32081c00e8197103a0c0c27280030a99007600986b5001a081c004801d09ee2f5c47480070006181446980390046051c4508359193e050400682070c0a013c01c800311d203cc437841100421782011c1690269007631b800c802f004c004858f002e16c400180cb001a051c548801b0cda335c47484f7031a001439b81ad0a6e002a00dca13131223a431b829b14822c2c4f84017802600342c780090006141c2d9868507da0fa401680170416335c474803101ae12dc19782a50ad607bc5e740178026000c0048507005a016c0d78685001a163c33680cb09ce14fc00d8017186a25744508781107a168c0a740178a7e178c45387070af230da009c01f11d2004c0a08743028e030c00f802501b6007c04f800508c2000c4a18147105a09fc47781f103c206f41048b3f092a124447e805b165a24da009c0d3003d003e123879c8003026c049800104ba007c06888e908d2243c3aa80df00490006049809d0136005c007801500121834009820b003e0694068801d0966167400088f4803b007427b85b2803b16d400c401b8596092c14d866a8027024c2fb4009800600240e581c504ca004c00d824718e9006e00481cb038a09a400d814d181d006e0018247002700241348265035e06fc0e5800300262b345b48c03028200c46168207003e037c00c894300b6006c00e8223154612b449b401d97e62f74115811b105220b200dcbf3185a08745ee811b026a20b2009c00904ca06bc0e5801b032e064400e849902ae00c400980830416016c5938a60803b05340c88197001209a40e481c50396303c5cf8083043e2f4c00481af039607241348b9f0026016c0e28c0f053e2ff40d5804714c20c0c60c8587041605440728c21183e0e342378192803700241348265035e07240e281cb0006007c00d801d181e2e7c56a8ad315a2088414f80330bf62ff404f843900b600fc48c8023184a00d44d680368047030c2318469184100760a6801b803e002413281c5039612640ab8c75028200c406f821f0e86))) (q (q (ReplayFast.packedGroup 3 0x32432d889711de051c14840078016000c00f809f128606f429e8117000e030c55280010306345c0d98185001a0a940f7824111de0a6c418803b0eb220b444983970e5623f2006c00b0006007c04f8943037a14f408b800701860a642f187090c160034120855b0eb2139c32a839716c623f2006c009003e027c0018943000217e40b88aa311260d2449b400b82ca007a004c1b900030034005801f06ee002c00f800d083a001402180031286000414c800909ce030c012891d00da0dc43848893008223f2006c00b001a007c000801300110036005801f00020024001800d02de06f404f8c250846250c64283290912) (ReplayFast.packedGroup 2 0x384004800f11de002c0618007003e0a7c0a480b3000b20b413f8004801f00040d981850946038400580c3000e060c2e181ef05220d9414c80f5123235c438286a11b0a0012006c765003d002e0038377003d001e00f80010306000c04f8943154a001c612842311fa2e1c0d98521105a004400a8185000a)) (q (ReplayFast.packedGroup 1 0x6cc00784a3030a23bc1b2824b053624646b8808b0e0e20b426b82730196009c03c4005801a0024070800b0186007c00788ef00220aa40b480048023) (ReplayFast.packedGroup 0 0xc05e8000800700040d48003003e001c00580c301c2250c00285cd0372))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24931 : (runProg 6 (evenMask 217) (s24931,get4 s24931 0) p24931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h63 h64 h79 h84 h91 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u20 Z1396 20) 27) 28)
  have u32 := (R u28 (R u27 (R u20 Z1399 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1402 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1403 20) 27) 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4895 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z5802,Z1076,Z1076⟩,⟨Z2269,Z7206,Z2269,Z2269⟩,Z3322⟩,⟨⟨(R u7 Z339 7),(R Z5197 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u61 61),Z6036,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2501,Z7825,Z2501,Z2501⟩,Z3674⟩,⟨⟨(R Z621 u15 15),(R Z5375 u26 26),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u100 Z1793 100),Z6328,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u100 Z2704 100),Z3880⟩,⟨⟨(R u65 Z847 65),Z5578,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z6684,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2950 121),(R Z4774 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4944 u26 26) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,(R (R Z5826 u60 60) u109 109),Z1115,Z1115⟩,⟨(R u100 Z2285 100),Z7290,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩,⟨⟨Z440,(R Z5260 u109 109),Z440,Z440⟩,⟨(R u96 Z1641 96),Z6100,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u121 Z2547 121),Z3735⟩,⟨⟨Z677,(R (R (R Z5393 u26 26) u109 109) u117 117),Z677,Z677⟩,⟨(R u100 Z1859 100),Z6420,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 Z2786 62),(R (R Z4041 u12 12) u60 60)⟩,⟨⟨(R Z912 u84 84),(R (R Z5730 u60 60) u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z2056 u36 36),Z6764,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4797 u12 12) u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5005,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5850 u60 60),Z1182,Z1182⟩,⟨(R u62 Z2358 62),Z7499,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3470⟩,⟨⟨Z486,Z5280,Z486,Z486⟩,⟨(R u65 Z1701 65),Z6184,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2612,Z3783⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1885,Z6472,Z1885,Z1885⟩,(R u63 Z2836 63),(R (R Z4299 u26 26) u117 117)⟩,⟨⟨(R u20 Z973 20),Z5756,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),Z6837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3123 u92 92),(R (R Z4855 u12 12) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5031 u109 109),Z268,Z268⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5964,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u63 Z2404 63),Z7621,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3594⟩,⟨⟨Z583,(R Z5331 u26 26),Z583,Z583⟩,⟨Z1746,Z6252,Z1746,Z1746⟩,Z2663,Z3829⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5552,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1948,Z6588,Z1948,Z1948⟩,Z2908,Z4675⟩,⟨⟨Z1023,(R Z5775 u117 117),Z1023,Z1023⟩,⟨Z2198,Z6969,Z2198,Z2198⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z4876 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4901 u12 12) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1081,(R Z5807 u117 117),Z1081,Z1081⟩,⟨(R u100 Z2273 100),Z7224,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3328⟩,⟨⟨(R u7 Z343 7),(R Z5201 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6048,Z1487,Z1487⟩,⟨Z2505,Z7837,Z2505,Z2505⟩,Z3691⟩,⟨⟨Z631,(R Z5379 u26 26),Z631,Z631⟩,⟨(R (R Z1817 u67 67) u103 103),Z6348,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2735,Z3884⟩,⟨⟨(R u65 Z854 65),(R Z5584 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z6705,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2954 121),(R Z4781 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4948 u26 26) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R Z5832 u109 109) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2304,Z7329,Z2304,Z2304⟩,Z3417⟩,⟨⟨Z472,Z5265,Z472,Z472⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6116,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2581,Z3741⟩,⟨⟨Z682,(R Z5398 u26 26),Z682,Z682⟩,⟨(R u100 Z1863 100),Z6436,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u62 Z2792 62),(R Z4191 u26 26)⟩,⟨⟨Z917,(R Z5739 u117 117),Z917,Z917⟩,⟨(R u100 Z2073 100),Z6795,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4818 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5013 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R (R Z5858 u60 60) u117 117),Z1235,Z1235⟩,⟨(R u62 Z2365 62),Z7561,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3509⟩,⟨⟨Z491,(R (R Z5290 u60 60) u109 109),Z491,Z491⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,Z2623,Z3789⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5536,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1895,Z6492,Z1895,Z1895⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4403⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z5761 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2159,Z6882,Z2159,Z2159⟩,(R u62 Z3193 62),(R Z4861 u12 12)⟩⟩,⟨⟨⟨Z293,Z5037,Z293,Z293⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5977,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7626,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R Z593 u92 92),(R Z5335 u26 26),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1753 100),Z6272,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2667,Z3837⟩,⟨⟨(R u96 Z796 96),(R Z5559 u109 109),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1955,Z6628,Z1955,Z1955⟩,Z2917,(R Z4703 u60 60)⟩,⟨⟨Z1032,Z5780,Z1032,Z1032⟩,⟨Z2225,Z7024,Z2225,Z2225⟩,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R Z4880 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4929 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R (R Z5812 u60 60) u117 117),Z1098,Z1098⟩,⟨(R u100 Z2277 100),Z7261,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3353⟩,⟨⟨(R u1 Z402 1),(R Z5205 u26 26),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1498 u94 94),Z6060,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2512 57),Z7848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨Z654,(R Z5384 u26 26),Z654,Z654⟩,⟨(R u100 Z1849 100),Z6376,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2744 u61 61),(R (R Z3987 u12 12) u26 26)⟩,⟨⟨Z895,Z5711,Z895,Z895⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2958 121),(R (R Z4789 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4969,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5839 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u61 61),Z7422,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3441⟩,⟨⟨Z478,Z5270,Z478,Z478⟩,⟨(R u1 Z1663 1),Z6144,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2586,Z3760⟩,⟨⟨Z689,(R Z5403 u26 26),Z689,Z689⟩,⟨(R u100 Z1867 100),Z6442,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u126 Z2815 126),(R Z4271 u26 26)⟩,⟨⟨(R u27 Z935 27),Z5744,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u57 Z2089 57),Z6806,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121),(R (R Z4822 u12 12) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z5018,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1270 121),(R Z5866 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2388 126),Z7601,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3527⟩,⟨⟨Z523,Z5300,Z523,Z523⟩,⟨Z1731,Z6225,Z1731,Z1731⟩,(R Z2638 u59 59),Z3805⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5542,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6516,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z4571⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z5765 u109 109),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2183,Z6914,Z2183,Z2183⟩,(R u126 Z3198 126),(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5045 u60 60),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u27 Z1358 27),Z6000,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2463,Z7631,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R Z597 u92 92),(R Z5364 u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1757,Z6292,Z1757,Z1757⟩,(R (R Z2687 u36 36) u60 60),Z3866⟩,⟨⟨Z811,(R (R Z5564 u60 60) u109 109),Z811,Z811⟩,⟨Z1965,Z6648,Z1965,Z1965⟩,Z2928,(R Z4741 u12 12)⟩,⟨⟨Z1047,(R Z5786 u60 60),Z1047,Z1047⟩,⟨Z2237,Z7069,Z2237,Z2237⟩,(R u126 Z3304 126),(R (R Z4885 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4938 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,(R (R Z5819 u109 109) u117 117),Z1102,Z1102⟩,⟨Z2281,Z7276,Z2281,Z2281⟩,Z3376⟩,⟨⟨(R u65 Z422 65),(R Z5227 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z6084,Z1553,Z1553⟩,(R u57 Z2522 57),Z3719⟩,⟨⟨Z658,(R (R Z5388 u26 26) u60 60),Z658,Z658⟩,⟨(R u100 Z1855 100),Z6400,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u62 Z2777 62),(R Z4015 u12 12)⟩,⟨⟨Z908,Z5718,Z908,Z908⟩,⟨Z2045,Z6733,Z2045,Z2045⟩,(R u121 Z2962 121),(R (R Z4793 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4974,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5844,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2348,Z7488,Z2348,Z2348⟩,Z3447⟩,⟨⟨Z482,(R Z5275 u60 60),Z482,Z482⟩,⟨(R u1 Z1678 1),Z6172,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2607,Z3776⟩,⟨⟨(R Z702 u94 94),(R (R Z5408 u26 26) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1871,Z6452,Z1871,Z1871⟩,Z2825,(R Z4287 u26 26)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5750 u60 60),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2112 121),Z6815,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3118,(R (R Z4851 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5024,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5910,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z7610,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨Z574,(R (R Z5308 u60 60) u117 117),Z574,Z574⟩,⟨(R u100 Z1740 100),Z6236,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2658,Z3823⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5546,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1931,Z6532,Z1931,Z1931⟩,(R Z2899 u64 64),(R Z4631 u109 109)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R Z5770 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z2188,Z6933,Z2188,Z2188⟩,(R u126 Z3205 126),(R Z4870 u12 12)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5051 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1461,Z6020,Z1461,Z1461⟩,⟨(R Z2478 u64 64),Z7796,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3663⟩,⟨⟨Z606,(R Z5368 u26 26),Z606,Z606⟩,⟨(R Z1787 u36 36),Z6308,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2697,Z3875⟩,⟨⟨(R u1 Z830 1),Z5569,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1974,Z6668,Z1974,Z1974⟩,(R u57 Z2946 57),(R Z4746 u12 12)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5796,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2241,Z7160,Z2241,Z2241⟩,Z3318,(R (R Z4890 u12 12) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4896 u12 12) u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z5803 u117 117),Z1077,Z1077⟩,⟨(R u100 Z2270 100),Z7213,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3323⟩,⟨⟨(R u7 Z340 7),(R Z5198 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1473 u61 61),Z6040,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2502,Z7826,Z2502,Z2502⟩,Z3675⟩,⟨⟨(R Z623 u15 15),(R Z5376 u26 26),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u100 Z1794 100),Z6332,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u100 Z2706 100),Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5579 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z6688,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2951 121),(R Z4775 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4945 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R (R Z5828 u109 109) u117 117),Z1118,Z1118⟩,⟨(R u100 Z2286 100),Z7292,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3390⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5261,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u96 Z1652 96),Z6104,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u121 Z2548 121),Z3737⟩,⟨⟨Z678,(R (R Z5394 u26 26) u109 109),Z678,Z678⟩,⟨(R u100 Z1860 100),Z6424,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u62 Z2787 62),(R (R Z4043 u12 12) u60 60)⟩,⟨⟨(R Z913 u84 84),(R Z5734 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z2067 100),Z6766,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4815 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1195 20),Z5854,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u62 Z2360 62),Z7500,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨Z487,(R Z5283 u60 60),Z487,Z487⟩,⟨(R u65 Z1703 65),Z6188,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,Z3784⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5415 u26 26) u60 60),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1888,Z6476,Z1888,Z1888⟩,Z2838,(R Z4303 u26 26)⟩,⟨⟨(R u20 Z974 20),(R Z5757 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2136,Z6854,Z2136,Z2136⟩,(R u126 (R u121 Z3157 121) 126),(R Z4856 u12 12)⟩⟩,⟨⟨⟨Z269,(R (R Z5032 u109 109) u117 117),Z269,Z269⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5968,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u63 Z2407 63),Z7622,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3595⟩,⟨⟨Z585,(R (R Z5332 u26 26) u109 109),Z585,Z585⟩,⟨(R u100 Z1749 100),Z6260,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2664,Z3830⟩,⟨⟨(R u79 Z788 79),Z5553,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1949,Z6592,Z1949,Z1949⟩,Z2910,(R Z4687 u60 60)⟩,⟨⟨Z1025,Z5776,Z1025,Z1025⟩,⟨Z2207,Z6970,Z2207,Z2207⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z4877 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4921 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5808,Z1082,Z1082⟩,⟨Z2274,Z7225,Z2274,Z2274⟩,Z3335⟩,⟨⟨(R u1 Z389 1),(R Z5202 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u94 94),Z6049,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2506,Z7840,Z2506,Z2506⟩,Z3696⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5380 u26 26) u60 60),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1845 100),Z6352,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2740 u61 61),Z3885⟩,⟨⟨(R u65 Z856 65),Z5708,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z6708,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121),(R (R Z4782 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4949 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5833 u60 60) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,Z7330,Z2310,Z2310⟩,Z3425⟩,⟨⟨Z473,(R Z5266 u60 60),Z473,Z473⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6124,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,Z2582,Z3756⟩,⟨⟨Z683,(R (R Z5399 u26 26) u117 117),Z683,Z683⟩,⟨(R u100 Z1864 100),Z6438,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 Z2809 126),(R Z4221 u109 109)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z5740,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6803,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4819 u12 12)⟩⟩,⟨⟨⟨Z141,Z5014,Z141,Z141⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5860 u60 60),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 Z2367 62),Z7566,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨Z493,(R Z5294 u117 117),Z493,Z493⟩,⟨Z1718,Z6212,Z1718,Z1718⟩,Z2632,Z3794⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5537,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1897,Z6500,Z1897,Z1897⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4415 u60 60)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5762 u109 109),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2161,Z6883,Z2161,Z2161⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5039,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1352 27),Z5980,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2454,Z7627,Z2454,Z2454⟩,Z3632⟩,⟨⟨Z594,(R (R Z5336 u26 26) u117 117),Z594,Z594⟩,⟨(R u100 Z1754 100),Z6276,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u20 Z2670 20),Z3839⟩,⟨⟨Z797,(R Z5561 u109 109),Z797,Z797⟩,⟨Z1957,Z6632,Z1957,Z1957⟩,Z2923,(R (R Z4715 u60 60) u117 117)⟩,⟨⟨Z1038,(R Z5781 u60 60),Z1038,Z1038⟩,⟨Z2233,Z7035,Z2233,Z2233⟩,(R u126 Z3301 126),(R (R (R Z4881 u12 12) u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4930,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1099,(R Z5814 u60 60),Z1099,Z1099⟩,⟨Z2278,Z7262,Z2278,Z2278⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R (R Z5206 u26 26) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1509 62),Z6068,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2516 57),Z7849,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3712⟩,⟨⟨Z655,(R Z5385 u26 26),Z655,Z655⟩,⟨(R u100 Z1851 100),Z6380,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2745 u61 61),(R Z3993 u12 12)⟩,⟨⟨Z897,Z5712,Z897,Z897⟩,⟨Z2030,Z6716,Z2030,Z2030⟩,(R u121 Z2959 121),(R (R Z4790 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4970,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z5840,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2319 u61 61),Z7459,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3443⟩,⟨⟨Z479,Z5271,Z479,Z479⟩,⟨(R u1 Z1666 1),Z6148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2590,Z3762⟩,⟨⟨Z696,(R (R Z5404 u26 26) u117 117),Z696,Z696⟩,⟨(R u100 Z1868 100),Z6444,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u126 Z2816 126),(R Z4275 u26 26)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5745 u60 60),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2095 57),Z6807,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3069 u91 91) u127 127),(R Z4823 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5019 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5869 u60 60) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2390 126),Z7602,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3528⟩,⟨⟨(R u79 Z526 79),(R Z5301 u60 60),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1732,Z6226,Z1732,Z1732⟩,Z2642,Z3806⟩,⟨⟨(R u79 Z754 79),(R Z5543 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1924,Z6521,Z1924,Z1924⟩,Z2878,(R Z4583 u60 60)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R (R Z5766 u60 60) u109 109),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2185,Z6915,Z2185,Z2185⟩,(R u126 Z3200 126),(R (R Z4866 u12 12) u60 60)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5047 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u27 Z1367 27) u59 59),Z6004,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2472,Z7632,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R Z598 u92 92),(R (R Z5365 u26 26) u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1758,Z6296,Z1758,Z1758⟩,Z2693,Z3868⟩,⟨⟨(R u1 Z817 1),Z5566,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1971,Z6652,Z1971,Z1971⟩,Z2930,(R Z4742 u12 12)⟩,⟨⟨Z1049,(R Z5790 u109 109),Z1049,Z1049⟩,⟨Z2238,Z7093,Z2238,Z2238⟩,(R u126 (R u96 Z3305 96) 126),(R Z4886 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4941 u26 26),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1103,(R Z5820 u109 109),Z1103,Z1103⟩,⟨(R u100 Z2282 100),Z7280,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3380⟩,⟨⟨(R u65 Z427 65),Z5228,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6089,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R u121 Z2535 121),Z3722⟩,⟨⟨Z663,(R (R Z5390 u26 26) u109 109),Z663,Z663⟩,⟨(R u100 Z1856 100),Z6404,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 Z2780 62),(R (R Z4019 u12 12) u109 109)⟩,⟨⟨Z909,(R Z5725 u109 109),Z909,Z909⟩,⟨(R Z2052 u36 36),Z6751,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2963 121),(R (R Z4794 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4975 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5845 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2351 62),Z7490,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨Z483,(R Z5277 u109 109),Z483,Z483⟩,⟨(R u65 Z1689 65),Z6176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2608,Z3778⟩,⟨⟨(R Z703 u94 94),(R Z5409 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1873,Z6460,Z1873,Z1873⟩,Z2826,(R Z4291 u26 26)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5753 u109 109),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u121 Z2117 121),Z6816,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3119 u92 92),(R Z4852 u12 12)⟩⟩,⟨⟨⟨Z247,Z5026,Z247,Z247⟩,⟨(R (R Z1337 u92 92) u94 94),Z5918,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2396 u109 109),Z7612,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3589⟩,⟨⟨Z576,(R Z5310 u60 60),Z576,Z576⟩,⟨(R u100 Z1741 100),Z6240,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2660,Z3826⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5548,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1935,Z6576,Z1935,Z1935⟩,(R Z2900 u64 64),(R (R Z4643 u60 60) u109 109)⟩,⟨⟨(R u20 Z989 20),Z5771,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2189,Z6938,Z2189,Z2189⟩,(R u126 Z3207 126),(R Z4871 u12 12)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5052 u60 60) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,Z6024,Z1464,Z1464⟩,⟨Z2495,Z7816,Z2495,Z2495⟩,Z3666⟩,⟨⟨Z609,(R (R Z5369 u26 26) u117 117),Z609,Z609⟩,⟨(R Z1788 u36 36),Z6316,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u100 Z2698 100),Z3876⟩,⟨⟨(R u65 Z840 65),(R Z5570 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,Z6672,Z1975,Z1975⟩,(R u57 Z2947 57),(R Z4748 u12 12)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5798 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2242,Z7172,Z2242,Z2242⟩,Z3319,(R Z4891 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4898 u12 12) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,Z5804,Z1078,Z1078⟩,⟨Z2271,Z7216,Z2271,Z2271⟩,Z3324⟩,⟨⟨(R u7 Z341 7),(R Z5199 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,Z6044,Z1484,Z1484⟩,⟨Z2503,Z7831,Z2503,Z2503⟩,Z3677⟩,⟨⟨(R Z625 u15 15),(R Z5377 u26 26),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u100 Z1799 100),Z6340,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u100 Z2709 100),Z3882⟩,⟨⟨(R u65 Z851 65),(R Z5581 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z6700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2952 121),(R Z4777 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4946 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z5829 u109 109),Z1121,Z1121⟩,⟨Z2287,Z7294,Z2287,Z2287⟩,Z3413⟩,⟨⟨Z469,Z5262,Z469,Z469⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6108,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2560,Z3738⟩,⟨⟨Z679,(R (R (R Z5395 u26 26) u60 60) u109 109),Z679,Z679⟩,⟨(R u100 Z1861 100),Z6428,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u62 Z2789 62),Z4103⟩,⟨⟨(R Z914 u84 84),(R Z5736 u60 60),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z2068 100),Z6780,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4816 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5010 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1223 96),(R Z5855 u60 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u62 Z2362 62),Z7520,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨Z488,(R Z5285 u109 109),Z488,Z488⟩,⟨(R u65 Z1704 65),Z6192,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2619,Z3786⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5534 u109 109),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1893,Z6484,Z1893,Z1893⟩,(R u63 Z2839 63),(R (R Z4305 u26 26) u60 60)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z5758,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,(R u62 Z3190 62),(R (R Z4857 u12 12) u60 60)⟩⟩,⟨⟨⟨Z270,(R (R Z5034 u60 60) u109 109),Z270,Z270⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5972,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u63 Z2413 63),Z7624,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3596⟩,⟨⟨Z587,(R Z5333 u26 26),Z587,Z587⟩,⟨(R u100 Z1750 100),Z6264,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2665,Z3833⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5554,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1952,Z6596,Z1952,Z1952⟩,Z2911,(R Z4695 u117 117)⟩,⟨⟨Z1027,(R Z5777 u60 60),Z1027,Z1027⟩,⟨(R Z2210 u59 59),Z7007,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z4878 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,(R Z5809 u60 60),Z1087,Z1087⟩,⟨Z2275,Z7226,Z2275,Z2275⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z5203 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u94 94),Z6052,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2507,Z7842,Z2507,Z2507⟩,Z3707⟩,⟨⟨Z652,(R (R Z5382 u26 26) u109 109),Z652,Z652⟩,⟨(R u100 Z1847 100),Z6356,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2741 u61 61),Z3886⟩,⟨⟨Z864,(R Z5709 u109 109),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121),(R (R Z4785 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4950 u26 26) u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u94 94),(R (R Z5835 u60 60) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,Z7409,Z2313,Z2313⟩,Z3427⟩,⟨⟨Z476,Z5268,Z476,Z476⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6128,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,Z2584,Z3758⟩,⟨⟨Z685,(R Z5400 u26 26),Z685,Z685⟩,⟨(R u100 Z1865 100),Z6440,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u126 Z2812 126),Z4235⟩,⟨⟨(R u20 Z924 20),(R Z5741 u60 60),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2083,Z6804,Z2083,Z2083⟩,(R u121 Z3046 121),(R Z4820 u12 12)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5015,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5863 u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u62 Z2368 62),Z7585,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨(R u27 Z509 27),(R Z5296 u60 60),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1720,Z6216,Z1720,Z1720⟩,(R Z2635 u59 59),Z3801⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5538 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6508,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4535⟩,⟨⟨(R u20 Z980 20),(R Z5763 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2177,Z6888,Z2177,Z2177⟩,(R u126 Z3195 126),(R Z4863 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5040 u60 60),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u27 Z1353 27),Z5984,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2459,Z7628,Z2459,Z2459⟩,Z3633⟩,⟨⟨(R Z595 u92 92),(R Z5337 u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1755,Z6284,Z1755,Z1755⟩,(R u20 Z2673 20),Z3854⟩,⟨⟨(R u96 Z800 96),(R (R Z5562 u109 109) u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1959,Z6636,Z1959,Z1959⟩,Z2925,(R Z4723 u60 60)⟩,⟨⟨Z1044,(R Z5783 u117 117),Z1044,Z1044⟩,⟨Z2235,Z7036,Z2235,Z2235⟩,(R u126 Z3302 126),(R Z4883 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4932,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5817 u109 109),Z1100,Z1100⟩,⟨(R u100 Z2279 100),Z7263,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),Z5225,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1510 62),Z6076,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),Z7851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨Z656,(R (R Z5386 u26 26) u117 117),Z656,Z656⟩,⟨(R u100 Z1853 100),Z6392,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2772,(R Z3995 u12 12)⟩,⟨⟨Z899,(R Z5713 u117 117),Z899,Z899⟩,⟨Z2032,Z6718,Z2032,Z2032⟩,(R u121 Z2960 121),(R (R (R Z4791 u12 12) u26 26) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4971 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5841 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2320 u61 61),Z7472,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3445⟩,⟨⟨Z480,Z5272,Z480,Z480⟩,⟨(R u1 Z1672 1),Z6160,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2599,Z3763⟩,⟨⟨(R Z699 u94 94),(R Z5405 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1869 100),Z6445,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u126 Z2818 126),(R Z4279 u26 26)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5747 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2099 57),Z6809,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3105,(R (R Z4824 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5878,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2391 126),Z7603,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z5305 u60 60),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R Z1735 u36 36),Z6228,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2644,Z3808⟩,⟨⟨Z758,Z5544,Z758,Z758⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,Z2884,Z4603⟩,⟨⟨(R u20 Z986 20),Z5768,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2186,Z6919,Z2186,Z2186⟩,(R u126 Z3201 126),(R (R Z4868 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5048,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,Z6008,Z1447,Z1447⟩,⟨(R Z2475 u64 64),Z7703,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3647⟩,⟨⟨Z599,(R Z5366 u26 26),Z599,Z599⟩,⟨Z1763,Z6300,Z1763,Z1763⟩,Z2694,Z3873⟩,⟨⟨(R u1 Z823 1),Z5567,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1972,Z6656,Z1972,Z1972⟩,(R u57 Z2935 57),(R Z4744 u12 12)⟩,⟨⟨Z1054,(R (R Z5792 u109 109) u117 117),Z1054,Z1054⟩,⟨Z2239,Z7105,Z2239,Z2239⟩,(R u126 (R u96 Z3306 96) 126),(R (R Z4887 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4942 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5821 u60 60) u109 109),Z1105,Z1105⟩,⟨(R u100 Z2283 100),Z7287,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z5230,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z6092,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R u121 Z2541 121),Z3732⟩,⟨⟨Z674,(R (R Z5391 u26 26) u109 109),Z674,Z674⟩,⟨(R u100 Z1857 100),Z6408,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 Z2781 62),(R Z4023 u12 12)⟩,⟨⟨Z910,(R Z5726 u109 109),Z910,Z910⟩,⟨(R Z2053 u36 36),Z6753,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2964 121),(R (R (R Z4795 u12 12) u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4977 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5847 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2354 62),Z7492,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨Z484,Z5278,Z484,Z484⟩,⟨(R u65 Z1692 65),Z6180,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2610,Z3780⟩,⟨⟨(R Z704 u94 94),(R (R Z5410 u26 26) u60 60),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1876,Z6464,Z1876,Z1876⟩,(R u63 Z2827 63),(R Z4295 u26 26)⟩,⟨⟨(R u20 Z971 20),Z5754,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2119 121),Z6817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3120 u92 92),(R Z4853 u12 12)⟩⟩,⟨⟨⟨Z266,(R Z5027 u60 60),Z266,Z266⟩,⟨(R Z1339 u94 94),Z5942,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3591⟩,⟨⟨Z577,(R Z5329 u26 26),Z577,Z577⟩,⟨Z1743,Z6244,Z1743,Z1743⟩,Z2661,Z3827⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z5549 u60 60),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1937,Z6580,Z1937,Z1937⟩,(R Z2902 u64 64),Z4655⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5772 u60 60),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2194,Z6957,Z2194,Z2194⟩,(R u126 (R Z3210 u94 94) 126),(R Z4873 u12 12)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5054 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u61 61),Z6028,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2498,Z7821,Z2498,Z2498⟩,Z3668⟩,⟨⟨Z618,(R (R Z5371 u26 26) u60 60),Z618,Z618⟩,⟨(R Z1790 u36 36),Z6320,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 Z2700 100),Z3877⟩,⟨⟨(R u65 Z843 65),(R Z5575 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1976,Z6677,Z1976,Z1976⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z4749 u12 12) u60 60)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5799,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2243,Z7200,Z2243,Z2243⟩,Z3320,(R (R Z4892 u12 12) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4899 u12 12) u60 60) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1080,(R Z5805 u60 60),Z1080,Z1080⟩,⟨Z2272,Z7223,Z2272,Z2272⟩,Z3325⟩,⟨⟨(R u7 Z342 7),(R (R Z5200 u26 26) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,Z6045,Z1485,Z1485⟩,⟨Z2504,Z7832,Z2504,Z2504⟩,Z3689⟩,⟨⟨(R u79 Z628 79),(R (R Z5378 u26 26) u117 117),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1805,Z6344,Z1805,Z1805⟩,(R Z2714 u84 84),Z3883⟩,⟨⟨(R u65 Z853 65),(R (R Z5582 u60 60) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z6704,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2953 121),(R Z4778 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4947 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R (R Z5830 u60 60) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2288 100),Z7299,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3415⟩,⟨⟨Z470,(R Z5264 u117 117),Z470,Z470⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6112,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2576,Z3739⟩,⟨⟨Z680,(R Z5397 u26 26),Z680,Z680⟩,⟨(R u100 Z1862 100),Z6432,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u62 Z2790 62),(R Z4115 u60 60)⟩,⟨⟨(R Z916 u84 84),Z5738,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2070,Z6793,Z2070,Z2070⟩,(R u126 (R u121 Z2996 121) 126),(R Z4817 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5857 u117 117),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u62 Z2364 62),Z7554,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3475⟩,⟨⟨Z490,(R (R Z5288 u109 109) u117 117),Z490,Z490⟩,⟨Z1706,Z6200,Z1706,Z1706⟩,Z2620,Z3787⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5535,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1894,Z6488,Z1894,Z1894⟩,(R u63 Z2840 63),(R (R Z4307 u26 26) u60 60)⟩,⟨⟨(R u20 Z976 20),(R Z5759 u60 60),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2157,Z6877,Z2157,Z2157⟩,(R u62 Z3192 62),(R (R Z4860 u12 12) u109 109)⟩⟩,⟨⟨⟨Z291,Z5036,Z291,Z291⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5976,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u79 Z2434 79),Z7625,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3613⟩,⟨⟨Z590,(R Z5334 u26 26),Z590,Z590⟩,⟨(R u100 Z1752 100),Z6268,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2666,Z3835⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5556,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1954,Z6600,Z1954,Z1954⟩,Z2914,Z4699⟩,⟨⟨Z1030,(R Z5779 u117 117),Z1030,Z1030⟩,⟨(R Z2212 u59 59),Z7014,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z4879 u12 12) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4928,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z5811 u117 117),Z1093,Z1093⟩,⟨(R u100 Z2276 100),Z7246,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R (R Z5204 u26 26) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u94 94),Z6056,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2509 57),Z7847,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z653,(R Z5383 u26 26),Z653,Z653⟩,⟨(R u100 Z1848 100),Z6368,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2743 u61 61),(R (R Z3985 u12 12) u26 26)⟩,⟨⟨(R u20 Z877 20),Z5710,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121),(R (R Z4788 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4968,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5838,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u61 61),Z7421,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3430⟩,⟨⟨Z477,(R Z5269 u109 109),Z477,Z477⟩,⟨Z1659,Z6136,Z1659,Z1659⟩,Z2585,Z3759⟩,⟨⟨Z687,(R (R Z5401 u26 26) u60 60),Z687,Z687⟩,⟨(R u100 Z1866 100),Z6441,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2813 126),(R Z4247 u60 60)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z5743 u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u57 Z2086 57),Z6805,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3047 121),(R Z4821 u12 12)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5016,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u121 Z1268 121),(R (R Z5864 u60 60) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2386 126),Z7586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5299 u117 117),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1729,Z6224,Z1729,Z1729⟩,(R Z2637 u59 59),Z3803⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5540 u60 60),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6512,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4547 u60 60)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R (R Z5764 u109 109) u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2180,Z6904,Z2180,Z2180⟩,(R u126 Z3197 126),(R (R Z4864 u12 12) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5042,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u27 Z1355 27),Z5996,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2461,Z7630,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R Z596 u92 92),(R (R Z5338 u26 26) u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1756,Z6288,Z1756,Z1756⟩,(R u20 Z2679 20),Z3861⟩,⟨⟨(R u96 Z803 96),(R Z5563 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1963,Z6644,Z1963,Z1963⟩,Z2926,(R (R Z4735 u12 12) u26 26)⟩,⟨⟨Z1046,(R (R Z5784 u60 60) u117 117),Z1046,Z1046⟩,⟨Z2236,Z7055,Z2236,Z2236⟩,(R u126 (R u96 Z3303 96) 126),(R Z4884 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4935 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z5818 u109 109),Z1101,Z1101⟩,⟨Z2280,Z7264,Z2280,Z2280⟩,Z3375⟩,⟨⟨(R u65 Z421 65),Z5226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1520 62),Z6080,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2521 57),Z3716⟩,⟨⟨Z657,(R Z5387 u26 26),Z657,Z657⟩,⟨(R u100 Z1854 100),Z6396,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 Z2774 62),(R Z4011 u12 12)⟩,⟨⟨Z907,(R Z5715 u60 60),Z907,Z907⟩,⟨Z2044,Z6732,Z2044,Z2044⟩,(R u121 Z2961 121),(R (R Z4792 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4972,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5843 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2321 u61 61),Z7476,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩,⟨⟨Z481,(R Z5273 u117 117),Z481,Z481⟩,⟨(R u1 Z1677 1),Z6168,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2602,Z3775⟩,⟨⟨(R Z701 u94 94),(R (R Z5406 u26 26) u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1870 100),Z6448,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z2821 u117 117),(R (R Z4283 u26 26) u109 109)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5748 u60 60) u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u57 Z2102 57),Z6813,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3114,(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5898,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2393 126),Z7609,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨Z573,(R Z5307 u117 117),Z573,Z573⟩,⟨(R u100 Z1739 100),Z6232,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2646,Z3809⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z5545,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1928,Z6528,Z1928,Z1928⟩,Z2888,(R Z4615 u60 60)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z5769,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2187,Z6924,Z2187,Z2187⟩,(R u126 Z3202 126),(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5049 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1455,Z6012,Z1455,Z1455⟩,⟨(R Z2477 u64 64),Z7791,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3651⟩,⟨⟨Z605,(R Z5367 u26 26),Z605,Z605⟩,⟨Z1765,Z6304,Z1765,Z1765⟩,(R u100 Z2695 100),Z3874⟩,⟨⟨(R u1 Z828 1),(R Z5568 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1973,Z6664,Z1973,Z1973⟩,(R u57 Z2945 57),(R Z4745 u12 12)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5794 u60 60) u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2240,Z7143,Z2240,Z2240⟩,Z3317,(R Z4889 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4943 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5823 u109 109),Z1114,Z1114⟩,⟨Z2284,Z7288,Z2284,Z2284⟩,Z3384⟩,⟨⟨Z436,(R Z5233 u60 60),Z436,Z436⟩,⟨(R u96 Z1640 96),Z6093,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2542 121),Z3733⟩,⟨⟨Z676,(R (R Z5392 u26 26) u109 109),Z676,Z676⟩,⟨(R u100 Z1858 100),Z6416,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u62 Z2783 62),(R Z4031 u12 12)⟩,⟨⟨(R Z911 u84 84),(R (R Z5728 u109 109) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2055 u36 36),Z6762,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2965,(R (R Z4796 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5004 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R (R Z5848 u60 60) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2356 62),Z7498,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩,⟨⟨Z485,Z5279,Z485,Z485⟩,⟨(R u65 Z1698 65),Z6182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2611,Z3782⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5412 u26 26) u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1879,Z6468,Z1879,Z1879⟩,(R u63 Z2830 63),(R (R Z4297 u26 26) u117 117)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5755,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u121 Z2123 121),Z6824,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3121 u92 92),(R Z4854 u12 12)⟩⟩,⟨⟨⟨Z267,(R Z5029 u109 109),Z267,Z267⟩,⟨(R (R Z1340 u92 92) u94 94),Z5956,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2402,Z7620,Z2402,Z2402⟩,Z3593⟩,⟨⟨Z581,(R Z5330 u26 26),Z581,Z581⟩,⟨Z1744,Z6248,Z1744,Z1744⟩,Z2662,Z3828⟩,⟨⟨(R u79 Z785 79),(R Z5551 u109 109),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1939,Z6584,Z1939,Z1939⟩,(R Z2904 u64 64),(R Z4667 u60 60)⟩,⟨⟨(R u20 Z993 20),Z5774,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2196,Z6968,Z2196,Z2196⟩,(R u63 Z3231 63),(R (R Z4874 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5194 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u61 61),Z6032,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2500,Z7822,Z2500,Z2500⟩,Z3671⟩,⟨⟨(R Z620 u15 15),(R (R Z5374 u26 26) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1791,Z6324,Z1791,Z1791⟩,Z2703,Z3878⟩,⟨⟨(R u65 Z845 65),(R Z5577 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121),(R (R Z4768 u12 12) u26 26)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5800 u60 60),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z7202,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,Z3321,(R (R Z4894 u12 12) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24931 ok24931)
