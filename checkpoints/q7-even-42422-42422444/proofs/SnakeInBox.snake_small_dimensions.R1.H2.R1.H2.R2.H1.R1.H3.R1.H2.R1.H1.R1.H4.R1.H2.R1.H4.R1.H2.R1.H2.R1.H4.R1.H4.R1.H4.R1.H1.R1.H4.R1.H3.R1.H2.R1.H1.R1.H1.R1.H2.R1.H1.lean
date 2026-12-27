import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 8560118009296671146032) (lf 90117)) (node (lf 55528894341157) (lf 8043735265026314502172) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 9150566962934502342742) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 6272613637970259607564) (lf 15906726093) (lf 15906726093))) (node (node (lf 80999653353768227677749252) (lf 98965106638900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1103478676869480486) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023655) (lf 7674566191972782178324) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 136348770959424) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 1117004865827602486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120960977617098) (lf 765694402843820040) (lf 120960977617098) (lf 120960977617098)) (node (lf 3490073) (lf 7231871356900223533078) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 123154362925152) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1026943867054456896) (lf 15235342531) (lf 15235342531)) (node (lf 1099008067021611204) (lf 96763331870728) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195211) (lf 6789167519026456641568) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 3383707) (lf 8560181064089500958776) (lf 1335431)) (node (lf 15637815463) (lf 1035913683719208988) (lf 15637815463) (lf 15637815463)) (node (lf 1495237412451287052) (lf 9150621013826612281444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 7231889365801174908940) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385041) (lf 1116991672695062580) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 954862082686713908) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1103509464403476536) (lf 14295916691) (lf 14295916691)) (node (lf 134156258083004) (lf 7231916391796985692180) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 117110136283269) (lf 9329049672) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1117021358502264886) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 855768595756695560) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260709) (lf 7305793441184017317910) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 1117019160485757030) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276964839618) (lf 112157702848584) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608413863) (lf 909835981346619400) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 7674737335355692335136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 981870486713761803) (lf 909835982688829510) (lf 4630618117)) (node (lf 102815948431523) (lf 1116987273641377836) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 134703730999304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488242360368) (lf 936825694615896076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927837190414745734) (lf 136348770959414) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 8486457135990288580660) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 675616911396012040) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907))) (node (node (lf 2214780949) (lf 112159515082828) (lf 2214780949) (lf 2214780949)) (node (lf 846779546229620890) (lf 123151745351744) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101206689) (lf 91262015537160) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 6789122479731647971354) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 1117019159478976584) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 6124985642184786214924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244383) (lf 936859778536783908) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899020805) (lf 954857688062918700) (lf 4899020805) (lf 4899020805)) (node (lf 1351106279510458404) (lf 1116987273641525292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 134700241027094) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 119852807749643) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 102262098051126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 693635708220506120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 6789122477532624715798) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1026937269984591936) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 936839987327189000) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7453313352777456877594) (lf 3391803) (lf 3391803))) (node (node (lf 15033704604) (lf 9150422815860589019164) (lf 15033704604) (lf 15033704604)) (node (lf 57729259970569) (lf 9150639015030982262860) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 6493929530858903093260) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309929) (lf 7305793449980110340134) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 7674737344151785357360) (lf 286731)) (node (lf 1368103) (lf 954848890426392604) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8486511200076538052698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 7305631306099873546252) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 98965375221812) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1103496269055787046) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121032761) (lf 792714901499183124) (lf 8121032761) (lf 8121032761))) (node (node (lf 3556941843) (lf 116553870278667) (lf 3556941843) (lf 3556941843)) (node (lf 3825655861) (lf 1035945568885194806) (lf 3825655861) (lf 3825655861)) (node (lf 120410617757850) (lf 882787994900283400) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 6494019608349008805910) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 1117015860944044043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 1117015860944044096) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 891813885987192840) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 7305703374689027883040) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 136348502523915) (lf 8781695115361749106744) (lf 1597579)) (node (lf 127555698294950) (lf 7527082324569524437036) (lf 127555698294950) (lf 127555698294950)) (node (lf 114912724082829) (lf 1117019159479058534) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8560054939110678544396) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 9060286518) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1026919677798383668) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 134703328510020) (lf 14698569923) (lf 14698569923)) (node (lf 2015422) (lf 7305739396888977145876) (lf 2015422) (lf 2015422))) (node (node (lf 954862087049461892) (lf 954875280248963148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559987) (lf 102262098100282) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913153249393756454942) (lf 936833390257324040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 8560172038198548529174) (lf 3227943) (lf 3227943))) (node (node (lf 6936696433977169445004) (lf 128652189499498) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670172895966150788) (lf 116555749425224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 1071965570347876360) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 1044923081460269088) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 1053928081825431563) (lf 1044943972181196870) (lf 10000375941)) (node (lf 129205167055019) (lf 918828887084367916) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898083468) (lf 134706147213320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 102262098051083) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 8043744285419708792884) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 747674506507681800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 8560199058696801173524) (lf 3326211) (lf 3326211))) (node (node (lf 3825475607) (lf 963886874261880843) (lf 3825475607) (lf 3825475607)) (node (lf 12685058221) (lf 7516782656) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 104457765683208) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7453205266386399789082) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 810733698457960476) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 8265096220299510841420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 7010429357724455305228) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440993) (lf 6789194543922755797030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 1008900883591462956) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 918828889500385324) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1103490770423824406) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 7305604288900155785236) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 125353386082368) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 116553870213174) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950549) (lf 792714901499052040) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 7453205264187376533526) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 1026938371845161046) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1117009263874179136) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 828755793682972680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 7674728324857902694426) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1008892084880932892) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 981901274516242516) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 7674521151578461880332) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 6789194546121779052586) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 7453367412465659838520) (lf 548899)) (node (lf 10847144912192639614982) (lf 963856089681149980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 9150621008329054142554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929871) (lf 891789696731217932) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552966797) (lf 963869285364187188) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 98960341909556) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103489672657010736) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 6789149498030877360148) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801187861) (lf 123154362794056) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 119854284357686) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 82469680496648) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682651) (lf 1053967664244621323) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 1053968763756265536) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1044936275599491080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 7674674284960909033504) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 85771235541020) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 1400875) (lf 810742498443296812) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 134700240912392) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 8560081960708442816524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 119852807667723) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 1116991671687970868) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681647172) (lf 1103509465343000646) (lf 186922681647172) (lf 186922681647172)) (node (lf 991329) (lf 7674701299961603538964) (lf 991329) (lf 991329))) (node (node (lf 5838659603) (lf 1008918473160097803) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 9150503897146556252218) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338129) (lf 792721498568917000) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 8560181045397803286550) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 136348502524016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56629748359235) (lf 119854284357704) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394310) (lf 114355518177288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490135) (lf 891806189405683748) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810634) (lf 1026915279751872556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7231799298206673846292) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 9328721984) (lf 5435957257) (lf 5435957257)) (node (lf 837768498751226002) (lf 9150566944242804670516) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104422856248672278) (lf 855760899175186440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 1044916484390502420) (lf 3547567) (lf 3547567))) (node (node (lf 3825377289) (lf 1008922871206674443) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 1008918473160097856) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6308528136) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 6789149501329412243482) (lf 3473717) (lf 3473717))) (node (node (lf 4362346525) (lf 8412526031313100505116) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 9150548943038434689100) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 7674512144379207122956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 7453313359374526644262) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155211) (lf 1026915282369413164) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 954857686519414828) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 1103496268653133856) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 6125039689778361270292) (lf 8121147479) (lf 8121147479))) (node (node (lf 82814444134824463330082835) (lf 128651921014848) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930775) (lf 125351036977206) (lf 34638441930775) (lf 34638441930775)) (node (lf 16644833494) (lf 909808493555515400) (lf 16644833494) (lf 16644833494)) (node (lf 3293455) (lf 765694402843934742) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 1117010364661170262) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570617411) (lf 117655261069376) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727093284) (lf 909820588183601160) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 7674755346455666966554) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 1116978477548437532) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1026937270790029396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 6789095450437302304780) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244399) (lf 7674674290458467172394) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 8781532985775163473976) (lf 1204357)) (node (lf 15503515811) (lf 1008892085954936860) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1035951067114553440) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 7010510422517748121612) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046286980976582794) (lf 1035926879402246196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1116991671687888948) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1103512762401538096) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 6789167512429386874900) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283283) (lf 126453166161992) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 125351842578486) (lf 8120705081) (lf 8120705081)) (node (lf 14832804045) (lf 747682203089190920) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 7674674279463350894614) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 1117018061242564708) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377247941) (lf 1117021358502264896) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 909834881834975240) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 7674728328156437577760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 8560226106682844512324) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 918828887084285996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 134701985955848) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161873) (lf 7453340366678639755276) (lf 7584161873) (lf 7584161873))) (node (node (lf 1695883) (lf 126452897726518) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 8265060178308352278580) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 1103509466014089296) (lf 14832804051) (lf 14832804051)) (node (lf 794689) (lf 882786897133862932) (lf 794689) (lf 794689))) (node (node (lf 84023517546408279781031942) (lf 1035940073541779532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 112155286896704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457250336) (lf 909815090625380360) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 936831192174034966) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 774704901438930972) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 1053967664244621384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 891820483057057828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 94562295316491) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 918828887084433452) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103483073708097556) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 675621314274443284) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 116553870213131) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869908) (lf 1053941276368257076) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577650887) (lf 936825693675814920) (lf 16577650887) (lf 16577650887)) (node (lf 3293449) (lf 7305604289999667413014) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1053958868151468043) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 1117004865827602496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 828753594659684360) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 7453250302382673575962) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 9150395794262824747036) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 1008918474234003532) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 5682272791614206427148) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408231) (lf 8781478932684030279718) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155085) (lf 94567329038380) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843385361) (lf 134703328296996) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 9329049664) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 136347495432246) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275530) (lf 693636807732150280) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 936831191234150422) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1117012563415990362) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1035947767908483136) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 882802288551657480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 1044923081459793952) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 7822338307344378200092) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1053958868554301524) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071986469458493610) (lf 7453178237092054122508) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3342703) (lf 7453376411968333201450) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 7305793455477668479024) (lf 286725)) (node (lf 10773132750418740527108) (lf 8412670146501176623132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509461699) (lf 8634085150467459645526) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 6789122472035066576908) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 98965106720820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1103483074916057126) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023639) (lf 720657310548230164) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 112155286896651) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1008922871206674486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960977617050) (lf 792716001010696200) (lf 120960977617050) (lf 120960977617050)) (node (lf 3522841) (lf 7305658333195195957270) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635348) (lf 123152819290123) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 1035951066443415616) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1044931877552914440) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 8560054950105794822176) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 7674755362948341383224) (lf 1597575)) (node (lf 15637880999) (lf 9150638988642703196188) (lf 15637880999) (lf 15637880999)) (node (lf 1495239061920055308) (lf 1053967664647323748) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943823) (lf 7305676342096147333132) (lf 16040943823) (lf 16040943823))) (node (node (lf 647185) (lf 1116991672963498036) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 963869282075672628) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1103512762938409016) (lf 14698602707) (lf 14698602707)) (node (lf 16577847487) (lf 7305703368091958116372) (lf 16577847487) (lf 16577847487))) (node (node (lf 810733704834072708) (lf 136348502523976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 136347495825462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938767) (lf 882790193923571720) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 7453367393773962166294) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682637) (lf 1117019160754192486) (lf 121506840682637) (lf 121506840682637)) (node (lf 954875284410613892) (lf 1117004865827602504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 936857579513495560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 891800693458386976) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 1008892087498440732) (lf 936857580453101638) (lf 2483200005)) (node (lf 129204227498147) (lf 837764096207568940) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 134704133701640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 5682272796012252938260) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 102258876825611) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8634031088580233429044) (lf 3959857203) (lf 3959857203)) (node (lf 14832803989) (lf 693631310173929480) (lf 14832803989) (lf 14832803989)) (node (lf 3252619) (lf 891794096388620308) (lf 3252619) (lf 3252619))) (node (node (lf 1543675913) (lf 1117004865827602443) (lf 1543675913) (lf 1543675913)) (node (lf 12685107381) (lf 125351037042752) (lf 12685107381) (lf 12685107381)) (node (lf 123709823778976) (lf 93461307228168) (lf 123709823778976) (lf 123709823778976)) (node (lf 3178801) (lf 7010483408616565243930) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 8264916049926136627228) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 128650377510984) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 6272559594774731063308) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 1044949469739221028) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899086345) (lf 954857684640038923) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458380) (lf 7822338316140471222316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 1103478675795738646) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 6789095454835348815892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 123154362794048) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 1116994970222805046) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255893) (lf 720657306387382280) (lf 15101255893) (lf 15101255893)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 981902375571374166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 1035944469373550656) (lf 4362592305) (lf 4362592305)) (node (lf 8634112179769926238370) (lf 91265773649928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 7674674281662374150170) (lf 3440955) (lf 3440955))) (node (node (lf 123156108116112) (lf 85766739329052) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729796874249) (lf 1117004865827897420) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 7231799293808627335180) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 7674728331454972461094) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3539315) (lf 7674755358550294872112) (lf 548875)) (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634004080183119200394) (lf 8634085152666482901082) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 7453205258689818394636) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 954862086109429812) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1053936878321745964) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 1103509463195516966) (lf 114912791199888) (lf 114912791199888)) (node (lf 1693419988264484920) (lf 828743699055018004) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3557007381) (lf 117653516124167) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136309) (lf 117655261069366) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 891795194289242120) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7305676347593705472022) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 1117015862219309152) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 1035953265466703936) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 909828284765110280) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391821) (lf 8560081971703559094304) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 7305793463174249873470) (lf 1335443)) (node (lf 15570698406) (lf 7822230229749414133804) (lf 15570698406) (lf 15570698406)) (node (lf 121509793849541) (lf 1117021358502314090) (lf 121509793849541) (lf 121509793849541)) (node (lf 1076488969238724782) (lf 8781415867995595816972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 116557292929078) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1035926877187342388) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1103509465208782916) (lf 14698569875) (lf 14698569875)) (node (lf 1949886) (lf 7453313349478921994260) (lf 1949886) (lf 1949886))) (node (node (lf 7822230220957683957892) (lf 954875276826345483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105016045559979) (lf 1116994970222854202) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393488019486) (lf 1044919782924828680) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 7453376400973216923670) (lf 3260711) (lf 3260711))) (node (node (lf 8117288054694580748428) (lf 1117021359509012586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276964839556) (lf 1117009263874179144) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941351) (lf 936859778536783880) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 828753594659684388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 85770967580700) (lf 936859779476357194) (lf 13221601413)) (node (lf 129205167022243) (lf 954857684640202796) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6272568606372032331796) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1116994971498381370) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 963869283820683316) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 765688905285599240) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 936830092662407188) (lf 3350935) (lf 3350935))) (node (node (lf 3825393673) (lf 981901276059746388) (lf 3825393673) (lf 3825393673)) (node (lf 12685058205) (lf 136347495497792) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 107756703219720) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7674566195271317061658) (lf 3375413) (lf 3375413))) (node (node (lf 2214846493) (lf 810733699129049116) (lf 2214846493) (lf 2214846493)) (node (lf 1035945575395639430) (lf 8486457149184428113996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 7231790286609372577804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 7010591501604692099110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 9150503889449974857772) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1103496267982045206) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 7674539170375017906196) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 125351036977163) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574676) (lf 117653516058678) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15034138836) (lf 828743699054886920) (lf 15034138836) (lf 15034138836)) (node (lf 3211535) (lf 7674566193072293806102) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 1035945571099918422) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 981902372551442496) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 855777391849848840) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277119) (lf 8560172040397571784730) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1026906483658850332) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407546245291) (lf 8559964867118130970636) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 7305703380186586021930) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7674728341350577111096) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 9150548916650155622428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 1053962167089184858) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 1044912086343516172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 981883680853491723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 954862082686631988) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103490772168654896) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 7305658332095684329492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840616371454885892) (lf 123151745351691) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 1117012562409111606) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 1044917583901540360) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 7231952421693516349462) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 125351842578443) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 126451354222656) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777123) (lf 891817184522125320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539277) (lf 8560118000500578123808) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1089541) (lf 85766202163211) (lf 7674755369545411149892) (lf 1089541)) (node (lf 58827831877675) (lf 9150395803058917769260) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 134700912082952) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 7231952416195958210572) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433745) (lf 123154362794038) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 98963563282484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647124) (lf 1103512763877933126) (lf 186922681647124) (lf 186922681647124)) (node (lf 991297) (lf 7305793440084505690132) (lf 991297) (lf 991297))) (node (node (lf 3691241495) (lf 1026932874287022156) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 1008908578629353530) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 828750296124751880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 136347495825419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630151028807) (lf 1117012562409111624) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 1044949469739221000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 1044928579017981988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 1053936877918748716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 1103509461450686476) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 112159246352448) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 8634085131775761973300) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 882782497342062600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 8781695095570539806740) (lf 3178761) (lf 3178761))) (node (node (lf 3825475593) (lf 1026937272333533268) (lf 3825475593) (lf 3825475593)) (node (lf 35738356244535) (lf 1026932871938015296) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 127550328438792) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 7010510430214329516058) (lf 3506485) (lf 3506485))) (node (node (lf 6509830173) (lf 8486313007608072929308) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 8265123241897275113548) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257893) (lf 666609716973174796) (lf 15638257893) (lf 15638257893)) (node (lf 3457381) (lf 7674674288259443916838) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 1053936877918584843) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 1103509462792863776) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 128649974513675) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 126450682822710) (lf 31339772698647) (lf 31339772698647)) (node (lf 16644833492) (lf 936830091722391560) (lf 16644833492) (lf 16644833492)) (node (lf 3326223) (lf 792716001010810902) (lf 3326223) (lf 3326223))) (node (node (lf 981886983818403978) (lf 1008926169741606923) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6644359235) (lf 1117010363385823296) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425541) (lf 936842186350477320) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 8560199061995336056858) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 1035913683047874588) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 7010456379322219577356) (lf 131407411765419) (lf 131407411765419)) (node (lf 3260783) (lf 7305793452179133595690) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7453376419664914595896) (lf 1335429)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1053965465624068192) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 7453232280287582666764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 98965107114036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 7896044232040197341236) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1103486374658949176) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 7305676346494193844244) (lf 1941725) (lf 1941725))) (node (node (lf 99516339626117) (lf 128649974579211) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 1117018059967332406) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 765696601867108360) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 8560117995003019984918) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 126452897808486) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 136347495825472) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 936856480001851400) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 882793494203629600) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 1044942872669569092) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 981879282806997036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 134702522892296) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161841) (lf 7305793435686459179020) (lf 7584161841) (lf 7584161841))) (node (node (lf 1433735) (lf 9060614198) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 9150503893848021368884) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 1103512764549021776) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371))) (node (node (lf 10134634630) (lf 1053954470104891403) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844221098) (lf 116553870278720) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305041) (lf 936836688792256520) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 8560226081394077073430) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 774704902110019612) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 125351842578504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 5682263784414951669772) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539291) (lf 936856480001851428) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 94567328645164) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 963864884029227052) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103490770289606676) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8559964871516177481748) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 117656804573248) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 9150639001836842729524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 76972122275848) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 720658406167543830) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 116557293158484) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 963886874261880896) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 882796790993436680) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7453277323980437848090) (lf 3424567) (lf 3424567))) (node (node (lf 123705863938193) (lf 954848888547098652) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259986953) (lf 8486529206778466173004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 5903633720499123699724) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 7305766428382346068006) (lf 3424615) (lf 3424615)))) (node (node (node (lf 42334217707533) (lf 1116987274648551468) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 8265123224305089069100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 134703462531108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 7231844334202947633172) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 136347495432199) (lf 10403111059) (lf 10403111059)) (node (lf 93694038668630720082395158) (lf 7516782646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1558297154224275482) (lf 720658405899026440) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 1044917583901655062) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1117012563684425818) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1053962166686400576) (lf 15235326147) (lf 15235326147)) (node (lf 1099008067021611234) (lf 891809487940616200) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3342663) (lf 6789149504627947126816) (lf 3342663) (lf 3342663))) (node (node (lf 1017911383730471075) (lf 8412634117704157593628) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 129206509478091) (lf 9150639019429028773972) (lf 129206509478091) (lf 129206509478091)) (node (lf 1062978719843958954) (lf 7674539165976971395084) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408241) (lf 7674737340853250474026) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 7674728336952530599984) (lf 548869)) (node (lf 10773348923200854310916) (lf 8486457122796149047324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 1008923971792142422) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 7010483400919983849484) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 98960341893131) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1103489671985922086) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 8560009907512451268628) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 112159514787912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 116555749425206) (lf 1515577) (lf 1515577)) (node (lf 120960977551514) (lf 828744798566531080) (lf 120960977551514) (lf 120960977551514)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 123154631360608) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 1053965465221333056) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 855785088431357960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 6789194540624220913696) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 936849883871707192) (lf 1204363)) (node (lf 15637881009) (lf 1116978477548830748) (lf 15637881009) (lf 15637881009)) (node (lf 114912724082885) (lf 9150639028225121796196) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 7453250294686092181516) (lf 16040943791) (lf 16040943791))) (node (node (lf 385035) (lf 9060220982) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 981883680853590068) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1103490773510832196) (lf 14430134467) (lf 14430134467)) (node (lf 2015470) (lf 7674638249566820237332) (lf 2015470) (lf 2015470))) (node (node (lf 954848892909928580) (lf 136347495497739) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 954865381221597242) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 891797393312530440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 128651921064042) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 1008922871206674504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 108857959956488) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 8560181050895361425440) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 129205167038635) (lf 9150422824656682041388) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 16442441736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 954865381221548043) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 954862084565925940) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 720652908340805640) (lf 14295802005) (lf 14295802005)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 3825393685) (lf 1117004867103031372) (lf 3825393685) (lf 3825393685)) (node (lf 12685107373) (lf 126450682888256) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 96760244764680) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7231844337501482516506) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 774704905331245084) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 1117021358502264904) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 6789167522324991524902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 963864887317676076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 7896125292435443646508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 1103483073842315286) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 7010456383720266088468) (lf 2040053) (lf 2040053))) (node (node (lf 936845490254913676) (lf 123151745286155) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1098981675520925874) (lf 4832362550) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868629) (lf 81366276538376) (lf 16711868629) (lf 16711868629)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1008923973335646294) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953509409) (lf 1053958868151468096) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 1044926379994693640) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8560117997202043240474) (lf 3473723) (lf 3473723))) (node (node (lf 15033704592) (lf 954848888547180572) (lf 15033704592) (lf 15033704592)) (node (lf 12101532530700077023300) (lf 963886876006727764) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1630361895557480490) (lf 7305586270103599759372) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 7674737338654227218470) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8560145035292481929272) (lf 286739)) (node (lf 10846928735012479320070) (lf 8043744272225569259548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456714) (lf 1008926170815397978) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 954862082686615563) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751184) (lf 1103512761730449446) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130793) (lf 891794094777729044) (lf 16712130793) (lf 16712130793))) (node (node (lf 5704491029) (lf 117656804573256) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 1117010363385823286) (lf 4362543159) (lf 4362543159)) (node (lf 14832853205) (lf 909809593067159560) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7231916392896497319958) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 1035953267681312868) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 125351842578496) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 936849882931986440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 7231952427191074488352) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 810733698323546123) (lf 7674737355146901635140) (lf 1597587)) (node (lf 15570763942) (lf 7896017206044386557996) (lf 15570763942) (lf 15570763942)) (node (lf 130305886871749) (lf 134699569741832) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211049) (lf 7305703363693911605260) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723245044590002182) (lf 116553870131211) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688749) (lf 1053941275965259828) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 1103512763743715396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16510730430) (lf 7674674278363839266836) (lf 16510730430) (lf 16510730430))) (node (node (lf 954862087519248516) (lf 963882479503720524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105016045559963) (lf 102262098165818) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913148743045081579550) (lf 87963346403336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 1117021358502264843) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 117655261069384) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 111056983244808) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 855775192826560548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 85769423388683) (lf 8560226109981379395658) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 981879282807078956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1103464381473275916) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 6493929535256949604372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 9060286528) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 8265123228703135580212) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 792710503452475400) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 8560226080294565445652) (lf 3482023) (lf 3482023))) (node (node (lf 2214764553) (lf 981901273039798283) (lf 2214764553) (lf 2214764553)) (node (lf 12684992669) (lf 954875276826345536) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 108856349065224) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 8560009910810986151962) (lf 3391797) (lf 3391797))) (node (node (lf 4362346527) (lf 7527082315773431414812) (lf 4362346527) (lf 4362346527)) (node (lf 1035945575865442438) (lf 954875278705459276) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375461) (lf 7231952430489609371686) (lf 3375461) (lf 3375461)))) (node (node (node (lf 352267) (lf 1026915282100977708) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 7896161321232462676012) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1103509462121775126) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8559982885914686996500) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 126452897726528) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675520925844) (lf 119852807749686) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 136354475983060) (lf 882786895388639240) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244303) (lf 720658410059857942) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 117656804786262) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1008923970718318656) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 882798990016725000) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 1035913683047809052) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 8634085149367948017748) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 6125012663782550487052) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539307) (lf 8560081977201117233194) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 882806688343162936) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8265123215508996046876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1117012562409291866) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 6272640659568023879692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7526974222789667537028) (lf 1008905281637974068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 963869282075590708) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103496269726875696) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 7674593213570546450452) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626131) (lf 125351037042699) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 1053965465221333046) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305037) (lf 720660604922314760) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 7305739397988488773654) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 125353654616164) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840311491) (lf 1117019159478976576) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 909831583300042760) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 7305793446681575456800) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 85771235622940) (lf 8560199085085080240196) (lf 872488965)) (node (lf 58827831861283) (lf 94562295398444) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 16441966600) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 7453313345080875483148) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695889) (lf 123151745204235) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 1116991671688036404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 1103496271471706186) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 925793) (lf 7453367392674450538516) (lf 925793) (lf 925793))) (node (node (lf 5838725143) (lf 1026932871938015243) (lf 5838725143) (lf 5838725143)) (node (lf 105015911276699) (lf 9150611983537613340730) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 882793492458504200) (lf 6510338081) (lf 6510338081)) (node (lf 3244331) (lf 909809594409762838) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 136348770959472) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 123152819290184) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 127550328913928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 891809487940616228) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 94567328563244) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 94565516705836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 134700106809364) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7453160227091591118868) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 112155286831115) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 1008905280094470196) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 891789696731021320) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 5903651740395191353366) (lf 3211529) (lf 3211529))) (node (node (lf 1261038684136980500) (lf 1035944471588290644) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 35738356244511) (lf 1035940071326974016) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 765703198936973320) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 7453232287984164061210) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777233) (lf 8633886960198017777692) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 9150566957436944203852) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016103) (lf 8559955859918876213260) (lf 16712016103) (lf 16712016103)) (node (lf 3506533) (lf 828753597209968678) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1400971) (lf 94567060602924) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 8043744281021662281772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62128917192781) (lf 134701314785316) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 9060614208) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 128649974513718) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 81370168852488) (lf 1794139) (lf 1794139)) (node (lf 3522835) (lf 882787994900398102) (lf 3522835) (lf 3522835))) (node (node (lf 8043618171440365453450) (lf 119855828041818) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 1008926169741606976) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681093) (lf 93464796938248) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227975) (lf 8781559990880253329434) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 85769423749148) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1035944470044786772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071986469458690250) (lf 7231817308207136849932) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3285391) (lf 7674728333653995716650) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7674737348549831868472) (lf 1597573)) (node (lf 1035923583015338118) (lf 1026906484464451612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 1117015860944175200) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 6494019602851450667020) (lf 16040943847) (lf 16040943847))) (node (node (lf 139275) (lf 98963563118603) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 98960878862388) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1103490772705525816) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 7674611227969055965204) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670533) (lf 9060614216) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513972) (lf 126451354222646) (lf 16644513972) (lf 16644513972)) (node (lf 14832738461) (lf 792718200033984520) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 7305766419586253045782) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 126451354222603) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907840311429) (lf 1008918473160097864) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 107758448312328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 8560172043696106668064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 8781695121958818873412) (lf 1409392645)) (node (lf 102816082665643) (lf 1008900880973873196) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 134703328296968) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 7674737324360576057356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 7516635147) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 8265096207105371308084) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916693) (lf 1103512766159634536) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 8781532965983954173972) (lf 3187075) (lf 3187075))) (node (node (lf 117657878806662) (lf 112159246647372) (lf 117657878806662) (lf 117657878806662)) (node (lf 855787295844221082) (lf 117653516124224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101304993) (lf 87967238717448) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 774704902646890524) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1117018059967332424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 936857579513495588) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 94562832187403) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 981879282807144492) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103496267847827476) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 117653516058635) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 1116991671688364084) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16577650839) (lf 1044912086343319560) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 6125039690877872898070) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 116555749425163) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819316910) (lf 981901273039798336) (lf 12819316910) (lf 12819316910)) (node (lf 15504007331) (lf 891803990382395400) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7231952423892539605018) (lf 3522871) (lf 3522871))) (node (node (lf 10805805200) (lf 85769423601692) (lf 10805805200) (lf 10805805200)) (node (lf 57729796874309) (lf 9150611993433217990732) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 675616912335618060) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 7453340380972290916390) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217674757) (lf 1116987273641295883) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877763674252) (lf 981879284283686956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553901283135817486237712) (lf 134704133701668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 7305631310497920057364) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 136348502523968) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 136347495497782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 82465788182536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 6789149499130388987926) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1026943867054456843) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 119854284357696) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004484) (lf 909823886718533640) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457353) (lf 7231871362397781671968) (lf 3457353) (lf 3457353))) (node (node (lf 29140078338083) (lf 9150503880653881835548) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410282221763) (lf 1117009263874408532) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 8559982881516640485388) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457393) (lf 7674755355251759988778) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155659) (lf 3473779) (lf 7453376415266868084784) (lf 155659)) (node (lf 10773348927598900822020) (lf 8634031075386093895708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768067) (lf 1117010363386036310) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 7231844329804901122060) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 98965106786356) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 1103490771497566246) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 765693303332306964) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 116557292929096) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1117009263874179126) (lf 35737953558581) (lf 35737953558581)) (node (lf 990912328639266970) (lf 855766396733407240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 8560036930209727168534) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 1117015861950873696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 123152819290176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 882806686598234120) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 7231916398394055458848) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 9060614155) (lf 8560226100085774745656) (lf 1335435)) (node (lf 12349472934) (lf 810742495758942252) (lf 12349472934) (lf 12349472934)) (node (lf 130306155323595) (lf 1117018059967430756) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 7674611223571009454092) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 4295409675) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 1008905279020466228) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1103496271069052996) (lf 14430134419) (lf 14430134419)) (node (lf 16510730430) (lf 8560081965106489327636) (lf 16510730430) (lf 16510730430))) (node (node (lf 954862087519248530) (lf 136348770959432) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 1008908577555349562) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756520478) (lf 909811792090447880) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3211559) (lf 882787996645490710) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 128650377510923) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 1035944469373550664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 1044943972181000200) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 8560226086891635212320) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 8781587036667273412678) (lf 4630814725)) (node (lf 102816082649251) (lf 94562832351276) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 134705744510984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 675621310382129172) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9150539922645040398388) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 76968229961736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 2214780937) (lf 963886877550231636) (lf 2214780937) (lf 2214780937)) (node (lf 12685107357) (lf 128649974579264) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 101158828146696) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7305631313796454940698) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 136347495825480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342687) (lf 7010528451209908797478) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138699) (lf 963864887586111532) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 8265060173910305767468) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 1103489670912180246) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7231817312605183361044) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 123154631229504) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 112155286831158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 747678904554258440) (lf 16711950551) (lf 16711950551)) (node (lf 3326221) (lf 7305631311597431685142) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 1008923970718318603) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362477601) (lf 116555749425216) (lf 4362477601) (lf 4362477601)) (node (lf 57731139264581) (lf 792726996127137800) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 7453340374375221149722) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 981870486714056732) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 9150548947436481200212) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407546245347) (lf 7453160222693544607756) (lf 131407546245347) (lf 131407546245347)) (node (lf 3441003) (lf 7674755353052736733222) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 7305793459875714990136) (lf 548883)) (node (lf 10847144907794593103878) (lf 8634040082585348653084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 9150612001129799385178) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 8560009903114404757516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 954862086377865268) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1116987273641852972) (lf 7449468971) (lf 7449468971)) (node (lf 123159329734800) (lf 1103509463463952426) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712130745) (lf 936830091722522644) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704687637) (lf 119856096297032) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 1008926169741606966) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 936831191234035720) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 7305703369191469744150) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638235) (lf 1035953267949748324) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042054213) (lf 1117018059967332416) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 101161378447368) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457357) (lf 7305739403486046912544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 810733704162213916) (lf 891820484667686980) (lf 1597603)) (node (lf 15570763952) (lf 8264952087519248678956) (lf 15570763952) (lf 15570763952)) (node (lf 112713566560397) (lf 134700106678280) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 7674638245168773726220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187979) (lf 117656804573238) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 98963563216948) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1103496271203270726) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 8560117993903508357140) (lf 991345) (lf 991345))) (node (node (lf 3691175955) (lf 1008918475777507404) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 1116994970222919738) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 747685501624123400) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 891795195900248086) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 1117021359777448042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47833655337027) (lf 1008926169741606984) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 1044946171204288520) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473751) (lf 828755793682972708) (lf 3473751) (lf 3473751)))) (node (node (node (lf 107762072780933) (lf 85771236016156) (lf 1044949469739335760) (lf 107762072780933)) (node (lf 8633859947400709554314) (lf 1008900880973955116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 1103473177566429196) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 4832362507) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 981883682330198068) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 828739301008310280) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 8781587009179482718228) (lf 3514795) (lf 3514795))) (node (node (lf 3825475605) (lf 1008922873824018516) (lf 3825475605) (lf 3825475605)) (node (lf 851282596235411612) (lf 981896874993221696) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 7181459523) (lf 111055640756232) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 909811792090529818) (lf 3424565) (lf 3424565))) (node (node (lf 2214830097) (lf 7896017197248293535772) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 9150539935839179931724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044872) (lf 7453151215494289850380) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391845) (lf 7305739406784581795878) (lf 3391845) (lf 3391845)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1103490771094913056) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 720657306655916052) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 126450682822667) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 123151745286198) (lf 34638441930791) (lf 34638441930791)) (node (lf 16644751572) (lf 891794094777597960) (lf 16644751572) (lf 16644751572)) (node (lf 3260687) (lf 8560009908611962896406) (lf 3260687) (lf 3260687))) (node (node (lf 837755303000948874) (lf 1117010364392734806) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 1053959967663112256) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 891806189405683720) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 85769423683612) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1008922872280514644) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162479) (lf 7453313361573549899818) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 8560172056890246201400) (lf 1138821)) (node (lf 11745419427) (lf 8412724189696705167388) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 1026943867859796064) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666798638) (lf 6789149493632830849036) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7527046280383705464964) (lf 1026919680415924276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 98963563135028) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1103509463866605616) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 6494019607249497178132) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670547) (lf 125353654517832) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639541) (lf 123152819290166) (lf 8120639541) (lf 8120639541)) (node (lf 15101304989) (lf 84664811470856) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 7453313350578433622038) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 1117018059967332363) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377182403) (lf 128650377510976) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643239) (lf 891820483057057800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 7453367399271520305184) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 85771235688476) (lf 936856480941473860) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 94562832269356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 134701314785288) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7674674273965792755724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 125353386082358) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 7822338320538517733428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 186922681532436) (lf 1103509465611436106) (lf 186922681532436) (lf 186922681532436)) (node (lf 925761) (lf 7674728321559367811092) (lf 925761) (lf 925761))) (node (node (lf 5838921751) (lf 1026932874555457612) (lf 5838921751) (lf 5838921751)) (node (lf 105015911211163) (lf 1116994970223247418) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510223393) (lf 891800691847462920) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 8560199059796312801302) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 6641602571436743295004) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 1035953265466703944) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1071984262045827080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 1044931877552914468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 94567060209708) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1116987273641459756) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1103478675661520916) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 116557292929088) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869924) (lf 1035926877858742324) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134423) (lf 909804095508938760) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))) (node (node (lf 1261038684136980488) (lf 1053958870097805396) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 34638576148527) (lf 112157702848576) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 792724797103849480) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7305676349792728727578) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 810733702350274588) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874311) (lf 8634085144969901506636) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 8781316788803793485836) (lf 16712016101) (lf 16712016101)) (node (lf 3539301) (lf 8560118003799113007142) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1663115) (lf 94565516541963) (lf 1663115) (lf 1663115)) (node (lf 1062952877965025450) (lf 963864885774172204) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 62128917192777) (lf 134701985955876) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 6789122476433113088020) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 7516717067) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7516717110) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1044916484389896200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 891795194289356822) (lf 3277077) (lf 3277077))) (node (node (lf 981886983751221386) (lf 119854284357643) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 1026940568519524416) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1044928579017981960) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 8560226083593100328986) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 1116978477548503068) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 9150621005030519259220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 7305604284502109274124) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3309935) (lf 8560172049193664806954) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 891813887597920312) (lf 1204359)) (node (lf 12416589991) (lf 9150611967044938924060) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920104460) (lf 1035953266137808996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 6789167508031340363788) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253969) (lf 98965375549492) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 918833285130879028) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1103496270263746616) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 6789194534027151147028) (lf 1810621) (lf 1810621))) (node (node (lf 117110136348821) (lf 7516782603) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 128650377510966) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 828746997589819400) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 8560145016600784257046) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682645) (lf 126453166243942) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 1035940071326974024) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 1044942872669356040) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 7453376406470775062560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 963856091224653852) (lf 7674755370644922777670) (lf 2483134469)) (node (lf 129204361732267) (lf 94565516623916) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 134703462531080) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7583965233) (lf 7674755338759085572108) (lf 7583965233) (lf 7583965233))) (node (node (lf 1695919) (lf 136348502523958) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8412670159695316156468) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 666609712007053320) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 14362534022) (lf 112157702848523) (lf 14362534022) (lf 14362534022)) (node (lf 855787295844155546) (lf 119852807815232) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890896033) (lf 1044923081459761160) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 6272613645666841002010) (lf 3506477) (lf 3506477))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 126451354222664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 666609713080860684) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211615) (lf 1044943972181000228) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 918828887084204043) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 94565516771372) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103509461987557396) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 119855827861568) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 1026922976333217846) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 675621309442588680) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 6493974572352735019030) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356228145) (lf 1008922871206674496) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442819) (lf 909818389160312840) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 7305739400187512029210) (lf 3359035) (lf 3359035))) (node (node (lf 123156108116112) (lf 1116978477548355612) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120437257) (lf 9150621000632472748108) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 6272568601973985820684) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3228009) (lf 8560145025396877279270) (lf 3228009) (lf 3228009)))) (node (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877965025420) (lf 9150566939844758159404) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 101553901350691461298487312) (lf 134705744511012) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130775) (lf 7453205263087864905748) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 136347495432203) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1008918473160097846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 747680004065902600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 7010510428015306260502) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 1053965465221333003) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1117012562409111616) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 936845484885409800) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 7305658338692754096160) (lf 3162443) (lf 3162443))) (node (node (lf 29140078338053) (lf 7896161312436369653788) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 981902374027870294) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726117) (lf 8781343810401557757964) (lf 15906726117) (lf 15906726117)) (node (lf 3482023) (lf 7674674293757002055728) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afe40e86be8e3b207438e464d90161932400c8090c991bd6403864c8d93200432640f18dea03c2009c6c900251b0636080128d7f1afc00946bb8d76004a863c057218d429e03a90a6891f01d424750a380ea428a837c05f20dd102603b8408813701c404d409780e2025a2bdc6670af50ba633582e885d719ac175505980ba4162205c0770815103e03b840e843b017410e425580ea0952126c0750499093e03a824e84a301d4128506180ea4182129c07504a5419603a90648793017c1e4413f80b604fa04ac0710129024e0388092813301c404c413d80b604f22bcc6670af1160633385808afb199c2be457f8cce15fa264c66909910b9e33582e685db19ac17642e58cd60b92349c6650d25415e039905682e301cc0b8416f80e605ba0bac07302e90f2e02f83ca879b017c1e643c780be0f1a847c66b211d422e1be908aa0a3017482851438336450a8abc2a922091cc63988238a2ab157c01851538c021a8239ec7ff0e7945462a985faa28703640ee41ab8c0a1a820d4c1ab0d3e06a23a2c74502fa05ec6e747459c1605fc73f473784721cdc3e286e522860202399c7450e65453e2a081e0879f017c1e7514d81c21232881c345067d1e1e32c86a88e5b1db43c3470590361c12362c0130d8a1cb2831d10304751bbe03a9062841f015c10740ad8dde02b28a5c0e308c603028a4d0db01091bde3fa86f68eeb017c3ba51478ee21b4a365c05300de1b2c36b51458e0e1dca8a1c17903b94506209848aa27f164440187d8a27b14c4240512586de449286ed0dd0159431e14590c6a277038c89a4781903a1e0289ac075052e0302206c07708191dd626d813c8ddb14c429446e9815a1ba4376881b101a1b4c3ba91350771104603b8410a273017414c80c0a26f0f7c23d5133837e01ac8995135800a0192899c0ef05ee437a895d12b082144c601a80848daf1134029836f0dad44be02986d787b20eea1b1c6d7101a1d1c1b1512d8f2a11f21b1c363056d44ae01180c0a1ff0a2c87f46f38de602b2894c0ad0dd2206c3698064a24f131427951258bba0fda83ec53320f9448e87e8798a2430f6c361c0530d85447e37480aca197432c1074803903e200c3264a07940e1cb288ec5410919446e87e8746a23314cc24050dda1ba084a3b5c7f50ed5435600980ad21aa1afa88bc7c50e6d445605f848ca22703cc09d477b8eda1dea86dd0db01591bae37580aca1af0c8405690d702c141f6056848120fa1ba2888d0fd0dc108de1908236a21f125c28f84faa21b01b411b4761903e1d82885c79b0eda1b9a561c737140f1f1437246c78d8e1e6a4eaca07158604344ea4a078216043c50346c58f8a1b12367c6cf0f491bc637880ac8f3f207c3cf510985860b6284dc2c306491cc6398909b0565441e16182d68ffb03643fe510588ca030209dc05b0275440e05690d50e65440640d8730a1ff02b486e90c68e53203439450fd901a1b5a86fc055015a437c09c475f90421d7a87dc7330e8a0ad236fc81d0dbd430e86182b4a19f193486787cca1f3207439950dda1ba1ca2877c05721dd43de0da817d015a020c86dc6e910361b72392c0c904be0ad2365c77b0d8f02b436586f28d7b1c9439686bd0d8e1b4c3bc90daa1eb1bb405646c3815a1ba437686bd0d861b4c3ba90dba1b60192879c80d0ee943c639687c50ef143be0f6820ea1db066c0ee50eb86de133c1df50e981c215040f250e781020acc872c6df0e8b20743a250e380ee438623080c08df3203437c50df8df2437640686ec8e931b1c3a450db800a0eea3fec07103361ff2385c7f50e1543468688724a1b3206c3924707903a1c1a3b8c81b0ee1435e38390d5903a1baa869c70b0fea1e120b9c07302e51bee37d87f50e55434640d86d2a19f208440050c980ea4322866c6c70e591f9640f87e4a1971cb405686c70de143261508250a18f07b410650c3815a1d0c40d86e88ffb0124049475d898a04a2366c6cd0ff905de03981768da31b443ae41f5a1861d7a0f9c1f303ea198a367c6cf102d43160ad81828e9b207c3a6475790421d5a861c8210e95430624a84b2a17f04dc17f4805900a193285ec7130f43204c3d047b38f66208438850bb8cf61a9a85cc13702a91c0636787008ecf1ee43e58766a16f1e7485ac8210f6542ce0ad8326a1631e743d4c8210f5142be16c87530d9e1e9425950ad8e261d3e409874ea15700ac0168562a153147404481db035d429e0fc82a3049d429633c813709a1428e150824c891f0a7c1274487890e02d424750a1892612c284fc019005a0e8a83cc37d20f1427603b846706fa104284dc81b0e8542661a28340a12f02d40ef50958eee424e3fa86faa1230f242cac5950b3e198a847c343058e0b92846c0b9017a00c2845c05f08ce0f1a844c69109e5421e07c84aca10b145422247bd90361ef2841c5150891420606f82bca0ff11ec3b8907d90361e5283dc67b0d02176283cc07708ce102283bc66b0b0141c603b837720e141d6231907380be0dd41e45071884a1184204506f88c60f1a836c6090ca641ae28e9069869a1a82833c51d0d4141962f5906385460942830c1f10499417e1f785e28f9f207c3e7505d8a2a1a8282dc3ef09f941662d69050a0af040c0b85055893e12840185053858a0d4c191505183e20a7c10e44f9892e13e21f2c3b507c9) (ReplayFast.packedGroup 6 0x4a4694992910d662faa949c6b717994a4682f87e50ff61acc5398bab17fa11cc1578640a51f196c1639160a51b1adc57a528b8bfa180420452898baa0f22943c46b0d49168e07080d91ba10c0e22783d9228e0ef217dc2fb0c8a0c0a1c0c3810d4a168c1e451778cb64584163831d22ee49ea942c25922194a0e31b927d8bba43ea8bbc65b22c20b1c18e82cf027649f416680b322ee196c330821d09c216b4352528184b60204561910ca4ff16b410e527d81be49ee27381e4a4f3097c6a1527784b609746a2527585360d72891d12308f949ce03a82a1018149c684e907924df18042fb526d820205da935c6bf0da949a60f5825d22191cce14182b30e66443211cc28303d6096411c526788ba16141dd52658c6e0ada931c4db24c303ec09e524f88ce493a92fc33724bb0a841ae525b89c60e8a92cc27301b6025a92bc51d012206ca92ac5470ad9494e24984b2a4a3128c281412d81ea05ba093c12d0032049a927c37d07910eae2b587d10fcd0e861d0801d0755493606e8096a497012c217924986ee0e8a923c6570af549163aa82d6a487197c2bf5241858e0d0291fc79f0f9e15ac32384b0a47b1274264523b858e0baa91cc399099148de3d084b0a46b19742bd52338fc61ce2918c3990afd48be0fa9108a45b091484c522b8f421d8a914c5530be9489e28784010a014896288922382d6140a910c5570061487e035806f23f612543da921d8f4212ca90dc11d099148662ab85550061485e24e8500a42b19642805213868a1a82908c1db0181483e08f82ea8e7b1cf43b2520d855218aa905c111030d26763a0826491df267435b88eea4131d7c3885207848a17da902c2c3064d480603780692401480e037806d23f9480623a841ea3ff01ac03481d7030947f62a485e4a3f7125427e51f98f1e1c52356c6830d591de602b877921e6433487a8009041d47de03880d9018147d62878506a3e70dd41e351f1809602528f7c6df0ee538be06880c5019e38ba8f6c36f07b647ae1dd9147a28e019284ac055099e1ffc84a8138a3d3060404051e78076033c8f2c3e100c9478e2ac85f4a3c3145c0d94e0ba3c234e40628e0aa3c303340638cd6a3bf0a748eec4650c55476e07d813aa3b303ec0b751d78c12111a8eac4a30a1614028e9c0f5031605ba8e8c0cb0082106c04251518bfe45428e7c16f02e6040c28050fb84b207ac87d51cd8da60192362c6c5041d455601c8064a09715848aa5041a082114422d903ea083412c22790408b53168c2d48662a397470c056514b892e452c26951c98a361a828c6c1c12319471e1c0837f0cc5435e036828d21ad47161a582e4a0c701b4146832120c5470e3e1852aa3830dec1d151bf83421a828dec463079146ee094851b035d46e614d9080a36f11ac1e45173851645ca8dac4510f9546ce012813aa3631ad44da51af81b60af28d6c29b057946ae09f91a98d061aa28d3c29d0579469630085faa347188c35251a18aa615e28bcc28b03da01b402b9178a33f016c060519d8a8e15ba8cdc0df03b9466627a8164a32f0c840df8160a32b049409680f705c9464e2ac85faa3230dac1dc518f899604f28c6c45b1039462e02d9156a313136c09e802d078d461e1bd83a6a30b0b0c19151838836020a898c25b226146061d38605210945fe1ba83a2a2fb1994350517b899e04e2896c7cb225945e6378911722dd45de348822aa2c345841ae517586ea0f3a8b9c1ed220245ba39bc0cf050601b412d80350e6d45c633d86a4a2df452411d516d863e05828b5c5190d4145a687e8064a2cf11ac83951658cd6199418e51638d921d2a8b0c2a90d49457e1b583baa2bb1194875427988d6030213ac2790d3a09d287dc28321f608e28adc79508f545660d08092a2971ec44005149863e0d72368c6d10c9944de1ba83a6a267180c13d513181022b0c11c473180da09640f58730a25f0ad435b82b2a24b06840d186a086f70dec1bc8662a23f07043e55119887a1a8287bc35d055243ae34186a490430a14064803f04be2082873c0e10911437624a838b0961432e26d83c6a1231ca4106473185061cc2410c06921cd207e0349148903b015c865481b80ae4372409c0c721ed203602f90908d97115436546bd80b21af211bc06d046d202e06891369013114488c480780de4492402c29122651ffe22b90ea8ff3017c8a547f7889e44ba3fac06922610196029806482c301ac0b0420d80ae0832042c069010908e6036823882c701ac0b1416580d605921ddc05907750206034808087e701bc1f943b980b20ee21dfc059077d0ef602c83bc8423015c108421580ae0852109c057042504e602a813887e301bc1f843f580de0fd2041c069010508ee036823a87ef01bc1fb47ef902620123edc8130fb51eb640987ac8eb7204c3ad47d190261f423c5c81f0f151b0640686c08fbf20343ef471f901a1c7a3e5c81b223d1aee40d86ba8eff206c3f7476f90361dfa078c76f01e11da63b787688eab1dbc3aa47418ede1d0238cc76f0e311c0e3b787028f731f2c3dc47b18f961ec23d2c7cb0f491e463e587908e2f1f2c38b47e98ffe1fa23eec7ff0fb91e3e3ff878e8efb1ffc3be47d38ffe1f4a364c8210d911f8e41087e28edb1db43fc47c78eda1f1a3cdc76d0f351f163e287f68fc31f143f047238f8a1c8a3e1c7f50f85)) (q (ReplayFast.packedGroup 6 0xd3492b48958a2205ac0d64539922214e4995831b003e00544a788ed03b2225499d80bd0162016c2728965026e123468748eda6561a44488894f0a720c6c02e801f002a220c7d488ed267204a49979341266d4ce602f805b09ca236c466813726714d0602f801f002a04a4997810f19de162467b4fa9a6560c6c33d8691110624444a78539003e005499288e91f524cee094932f021e33d27d4c8f5017a02c402d84e511b6233424681370b923cea4a7c8b303b22292488c5390162079405e87c9891a34ea29cd32b060a0c6c99d9341129e3ea448888a9110e14e4160810f0f914d0e3a682d8929f253c35c88d6a6833ea448881d911993ea600f801526560c6c99d812901621a440f2805b1f52051c0a68e589f533ea402f83db1f454cfe0a3814d1cad1f2616c874f0f914cee058932b0d2202f4272848d26754cf64b281d911b54cee05881e500b6413c99d8911119a22a448681d9026e3baa99dc0b103ca017c02d83db1e5a051c7d05339876a342a99bc10f19cd4cd61a186a0a0cf0d2c83353338a221a82998d2a522114cbe4a781d911ad4cb602f805b1e2a36240a38f8ea65702f4058848d2653079402d93271e3236340a38f90a64f016c9938d0f029234ea993c15302963baa992c05f00ba4c8e2a885b4a643175c1d3531f92221ae4466531d817a4c6e058848ca633043c9295317850a1de298ac28510391af635e820ea627197433081faa623040407b81aca61f0d1419e530d83d24c2e149820ea61311ec8b4d1690f314c1e84683c8a60b02d40f25303885e4c061bb8408a5ff03ac0bf8162a5fb0d1c83352fb89ee05921acc1c7052a0d62940c28325014be60de80ef02714bde02a81c50de14bd61c28662a5e70a2c10a52f1838604e2977c39f0afd4bb65c9861d172d4bae23485ef070a102a974d21125c12afe3f487b6940719cc4e8c6af11171acc57b45678e961d5436488190ace1a2a41cc8390216043c501483993a2043455f482b911620ac087883891170434085888aa5cf016c09e8025018113ee27d87b38f66061296ac07f25a94b9634086a4a5c70e3c322c5490ad5190e3218645215d4b8628b8542a5bf128c280924f09c14b761c7923ea5b7100422343ab8a920eac2ef52d98596046417552d78c1e152c2ef427b869a1824048827aa5ab062485e84b4a5a7012c04d519380ee01d48c952d18a9215b4922d2450fad4b3e03880750c0e09f28c0c07700e200a400b918108814b361a886a6a59701dc03985110a094b269648de9082a378a964c41708323c92963c28b0f954b1633e8692a587052c6cd4e0580ee01d48a880710052005c3008e04a583183435552bf90024af63d284b09cc714742224e619cee398c0be8dc69cbf142c7304e05874e111a700ce011c0a0c8472f52bb8fa61d4295cc2c102160b6295bc2c105b14ad61f583ed21a937ce6ec8ded05ee37ca72fc07100e6397c70249a98d5e26a2959c5490ad9398603b80730a09380603a8e611c0205f40bf8e729c03398403880751b8605ec70052b187de177a8d8c54904661782447c07700e614348d8483d907a0434085888e907b20bc087883ca17f19e485f52af8cf204dc08684d1216342c425952ad892a4aae08790aea5530b64952c7550f4d46ee0388025002e01cc8dd81a8a36312742834e5f9cbe0bdc7218ed5030237622c9c5930cc53cf61a4827c9cbf01c40398f3d1cbe06046f6498ba362262a79fc7d30ad53986038807500e637bc79f81811cc147b601a8e7988aa47b2732c4a30a11381603880731cca4a9473c817f1c093d0e3b087589ccb39947a152a7891a11126fdc18102f637ea732ce65030237ca952c17b02fa3722951c04b012d4a860fb81f90cc54a7e33181f906814a7603682830de14a6e926834d01291aee02b81e90d754a6622c836f0b1a0efa94bc40b08224a562879250a52701bc22b87caa5230a440e390f4a51f03240698cc4a4f707a410150f7866e05ba836c0df0181417e28a842d0d41402e8388503098214ec2794fe788d60f327e0c46309152efe07781bd00aa1bac87a90df0d7e1ca41db82149043208487549798b96171c5df49578b8217142de8bba9253128c9114821904249ec18e928f03ba24a40f2494b8a9215ba494c2a90d060d2c28b866b0d4243dc49486070bfe252a494c34b0a2e19ac35090f712f224a44ab834092f30aa4341834b0cd61a8430086091297469c4a589530c4e25e41a089aba0a208aa4bcc34b12af062c1754953a4e6030403983409297016c02e805f017a1384315865d0b6924ce20b84151b9524a62f5860b04d608ac02e90510c4e49ca410d27b063a4a3c0ee834b0cd6079487b851702f2089411182eb020e444c08f818b0236066c1a0823105421a0c35292510d4218342f585411042189c2cd85d324e6138401080230922093c1d3841120da24a44a5893311e21acc4d5494b92f21acc46f493389661e8c3f485e120be15244994929920e255c4a9895b1252252c239838d07de40ca410c60d0b7218ac2ec846b08d2181c30284e1092220845efcbdf17321abc5cb4bdf8d662d5635b8c2a904320845aa86b31c7e12cc3d187e90bc2417c2a58bde9c7f1adc60a4b5596aa2dfc3578b7c96ab12cc3d187e90bc2417c2a58b5490434a445ae8b4d16762d9c1f784731fce3f0480588211c7d) (ReplayFast.packedGroup 6 0x1594746803903d2081c9edc2d306394f6602f8cef00b6394c9e484f500be33bc1f18ec51d46016c72981c508a2034402893d921ea1bcc39487c727b614929eec18f03b94f6e02f805b1ca6017474981371d1a07a410653d98162017c00a806900de01ac6e68ebf1cd2063421780949d47017402f8e93050a089475153d7817a017c034806f1b9a4c0c75f53d58466414a9e9c05f00b6197432b84e0a7a34c749e88f9b898a3e6a9e8c05f0a82016c67793c91ca54f3e00f8177068e05c29e4c1471cf94f1e3d3875505b9393e9e38e4f1f354f1e9e380bd016212342a093389c9f4f1c05e80b1098a393c88e8e769c9f016c727814719d54f1e02f93c7098a33ac75483d91d594f1e9e38f9b1d594f1e9e483d9278d4f363e3852aa793017c9e453cb94061a2a9e4cf9b1d514f1e7cd8ceaa78b198432d84e08d9f1b3c25853c391b61acc4b753c1899e25b42e6896ea77f32bc1ef8ca4a77b182415e53bb803e00541a4834d02454ee60f6881ca4d30a2c93453b78b0e4c32877c28b21dd4ed605e80b1086a122a9d9c81f026a21929d8c01f002a0b8c0ce8122a75f14541d153ad868a05ba1d9c28503d2097c1d95379816200549bc43b3903e02141d986e10e52083a9d5c35d1b254ea63a482b29aab017414282831aa94e7605d802104ae093493c8cc704b2332a93cc25b24f13c9e4b688db055e2192741c61d0d4d261e12e8d6686e7008c00a86690cce0e9a0dbc98706e6017c01180151d064e742a0853b1b1e369469e81b71b6a0f4c79341b7836e08946c041b780b634440db80d3017a02c42458691188a4e9c6ce93a5082601746b1828500be369405d805100424e7c3048601087236b41278cdb08aa35d4020825b103d4e9e26293a6a73b3a0c1b98023002a4e746d883d11e4f3c9c6ce53a7a74e4e4a9b8c44f00a24ea46b6806d05161f2c36e93ab26e202f40588023002a181430380970816352c6698d9904ba105c04253ab8bfe4dc29d4c0bb00424ea412785ff0bda4dc40378d98a753181c137937100d2334a9d3c4c527094e8e00f80150cd64e8a67ad3a70cd633d29d3c01f002a04a433493a5a6d61a829d1c66902514e866d5841919b14e76741805f1b493a0e4c3939d1d054e7e05e80b1084e122a9cec3d507be017c02d939d0a823cbc0a38fa2a73b017c8214e83930e3a0c1b95385804600541d386050745449e7ca83d91f313c9e2628f269f37008c00a8f27874e0e8c30293929d07008c00f80151d0613141d383a302520494761c6670c0a419a741c05f00b63a0c1ec902e9d0740dc2a08f27028e3e6a67ac2e30d4121a61a68868930f449c29c89870d5e2602497c92f08e626021b9c37300be3b0a1b9ccf506e64c741ec80b100b6395c0a3938486e733d41ec83729cb3174c1d3437380b63b2c72c85411d050dc605e80b109150be602e8ce7050a0bd61128ce8801f163414990f521e60efc007837306e2437c17c82f527371a2c364880ea73326344d051278a5e449a9c5c3d31b354c5e98b83bea24f449c05e80b1091a4e2a9cbc5510af526362e285cb13194e5612f881ea727007c00a8129024a4e3e3359066a7174dcc6d85387850a014437890cd025e0832893d3730a72016c9c3912727160f549c79391a63a051c792538f8a72449c9c6c0bd016212347d48f98a71702f4058805f271612347d48fa0a71702f4058805f00b612340a38f2ca71312347665387a6e64c74765538583ca3a029c1c2251d494e0678981471f194dfe80e937d87aa404a9bdc00b077d4de60d280929c134de47a3817f1c114de60c0817b1bed4dde02f805b1dce050c73e52398936146491c53758c120244224537388ee14e498f53718bb208942c18d791a964dbe0f49314a6db0dbc1f8536b85c60c7249cc92d076a24e29acd35119c632fc0be8ce0a6a34d44662817f1a294d460c0817b19854c8610085708027004c3bd83bea63f1ac44d8494f8162079499c482380d201bc4118ccf085e362a29cc0b10a72253c348931f26a24c840f2935907b20f446c384c526714d66348932ca643017c011801526b23624990935aa6b3008c00a83d907a24d629b2d35b1b114d4698f853926ca0c34459d35111654d96471847711e9253e29c894f09ca4c7c05881e5003e00549b2936126ce05240a0933d02520c6c9b4c05f1b120f5c6c8533d80be33dc1eb8cee929f253c98f51eb8022000c8f5494f8162079429c936526c24cf49b38137129d4d9e02f805b1a260f5c685536580be016c1f183d91e624d8e0a38fa4a6c3017c69f83d71a6d22561a38894a6bf151c2b5535d87be3c829adc3d907be403a9acd3211b0d4d5e02d8d87028a34229a9c05f26a64d561ec83df1d654d4e02f8cef07a233b299cc05b26714d4623b88ba825f04cc09790d4a3df47bc041534f8d6a11f29a6c3d907ae36d29a5c67b0d254d2630386a0a68f1e949a0c10f096d49169229254a237446c15a533991324ce49a08ceb268b052466f534180b6053c99dc1411a094ce602d889919f6338c0a28d32a66f007c00a8125069604a244cc89902a6051c0a68e4e9133226473b814b1c8922660a181511dc104e610a86fb0271211e44c9067108d4cbe687814119e54cae2ff840aa4af05440a18f189f5302c40f24e838286051c741496580b6344469e814119e9244618d812891db))) (q (q (ReplayFast.packedGroup 6 0x16c72481471ca539263488cf498df017c73e8f8f1f4a31bc34893a49c7702f498d8e2f88621ddc1f083df0416081c02f805b203a3b049df90450d221cdc36385431bc74ec43504737803e005426181250a2e13ca218c77707be082c02f87371bc610c40f681e91f7a02f405d80b100be008424586090c02093c7d84de380be016c7298ec1104e4f2239bc77707be082c103805f26fe209c99644318eee0f841ef820b00be016c2188f31208a209c9b144318d221ddc01d820b036e02f405d80b100be016c010822508621cdc9cf848b0826182430286010872093c2ec87fd0b06378c7878f891fd6401c0e280cd0516115c40e4de380be016c0678285041e1c9c86686df1bc63bdc4148de49bc74bdc0a384571f3d1cde34d805f00b6150c363c4f30d8e13c2218c77707be082c02f88271f7a40243bb83df00b6082c02f88271e5a00ec0db80bd0046033c14287370b06083c39390cd0dbe1ff497b845708be410482385e90816104c2188e3d1053097c04248278a824c723fec8270d5e20a239bc0bd017602c402f8023002a00842ec86050bfe181c245840b0c56093c04b903f208e3fec39b8e3c8eef082c10381b70162017c02e805b201e3acc6528f211fc207143bb902d01a211441f190310d22378c7178f95276214f43508e491c76089480182850ffa083410782f70b0640ac2ec860710423c9a71dc05f00ba38ec7f04e49836e081c105805f201e3acc3bb8de3205a0f8c7178f950a7a32949d886a120621144068805b1e42071402e8fe1026e089480182850ffa083471dc1e91f711ff602f805d1fc20a140288729219a43d494e80691fe638ec13787fc8e6f177439b4e2f80be016c0a38f209bc7017c02d8f211f52051c8934777a63a017c103820b00b63c842a081471f290bd62a885788417081c02f805b07aa0f64724820b26fe3e34789420b9c92018c1ed83d907aa06dc22d820700ba016c1058f251fc63adc81c81c5099e38bc41282250eed082e72483d5040e016c2a0820b1ca2051c73d420b9c92150417a85150a5e018c03083db07aa081c0db93a31bc6133c0a38f9d04161a849c993bb09c63a4c11288651f0e0abc46d420b87aa081c1ed8e490a82051c7ce805d1efa06dc26781c508b64e7c7cb806f06de08941058f869bc7104c22d805d00b601447808f291dca06ec72784391bc6089477a83b31e19393e02d805d1e024e8c028801f002a1a8417193bb02464de411281951bc63c3476b8069050a204a724c3d907aa081c02d939127190bd610383d507b202f4058805b05ea122c79242f580c6392417a8e4f07b20f540db845b040e01740e284cf104a08941b88fe30eef3eec80281e90eed3e360a385411f19393e1ec8207017a02c402f848b26fd39261ec83d5040e392405e80b109163ada724c2f507b20f54103805f00b60dc480986911c5e13cc363c4bd0d8d38be1ec83d5040e016c792805d1fc6132c00f801509c604947dd81e91c5e051c7cc4e2f836e0f641ea820700b63c940e2901300ba3f8c22d818b033608947b48e2f200a01ac3bbc20b07624c5217ac3db07b20f5410380bd0162122c81c4207836e02f4058805b0046005410382f5074613143bb8e4907b20f6c72d8ecd1f361222724c023002a0e8c26283a5017a02c402e805b19be339c99e8cf7099e33cc2c493b50912496c9cb896a8eef393c3488023002a0bd41d184c5036e081c05e80b100b61ddc72483d90916395c26793c29c931ddc00a802305ea0e8c2628207036e016c66f84cf125a02f4058848b12da11cc6794777802a008c17a83a30976017c02d86c78d06138217ad3a705e90be602d81bb038a33ea17ac1b7040e393c17a82f90d8e39243bb83db1d9a3e6e2a081471d091dde26781c50a5e116c02e805119e6339c67b84250b1233c43ff91c30eed39260db82071c9e0bd417c86c7099e14bc22d8e4919e63e6c21b8541197e338c0638ea29c93393c0db820705ea0be436384cf038a116c02e82251c92422421b842f1d2a3a94763806f06de082a844cdd10a823a360a38dbc9c93104c36381c5044a39242a08e8d018a00d40a3805d00a239c41d98e6e9d1b051c73a4e499d1a3a92363c41300b6337c72b83db086e150472d8db91c8a06ec36382251c991b1e02d8cdf018a00d402e8e4900a20ecc72342f985ea081c0db805b05f2133c98e8e5685f30bd40db820708b6393c02e805b05f20f6c363931d1cae3a540e290891ba210bc763836f044a3a94037820b850a033c02890f500c243cc9c383bf001a082c86f5089a63a104c9c18e8d818a00d402e8e9500a20ecc74746c7817a02c49c442f9a63a33ca17ac1b7040e116c727805b07b20f5c66f8cf7099e3a341cc82f50a5e422217acf9b05f2016c66f81c50826014498f847f01ae0bd223fc6c708fd4c7e23c8ea29f3701a40378cbf085e33c2751c2f900b6337c0e2805123953a3610383d91c9e0f5c67b82f90d2206dc02d8cdf099e071402e8ce708b6008c00a83a71d1a3a4c23c85d90b061de467283bf03d2002c40e4e939302138c4b64e8d9c9e081c1eb83d919ee1a4474642079c9e06dc02f93d11f363b0467783e31d8a1a441038e8d88ee4c7a103c05f19de0f8c7628ea30d22016c72981c508a2034402e8e9300a24f649eb90f50e3e1ca410385d90b06083c0f48e8c840f) (ReplayFast.packedGroup 6 0x36843fe8415044a176449e8d7b0b0611e4142881a86b3114402e805f1aba02ec0588ea306b20a1472743599dae017402f8d5d0176014401080ad21ea1c2c3b58729218e35bc126824f063e17b42f58da11b524bec1ac8d25066e364a76bc0bb00be0084036806f1ade36842f6824e9d4702ec058805f01ae393e15e8d7a9c5f017402f8d5d017602c4028802103ba06841a3834d19aa093403480cb21fe35ba6f1c05f1b463694228853d00ba357461f80bb01620144011801500421a44274847f270a0e8c350841303ba05e40d08347069a33541268069007a032c0418d6f1b0b4b1c36e4d418416017c02d8d0b008e1504617c1411a6d2efe2bc86c78cba1322105c04700be016c68580b10282081e0f28d36808f02f402380b1091a082c103805f0d8e36246c383d11b191b1e103820b185e11fc348805f00b6011c363494780be1dde69a8d3b07a234da23fc05f0862365c6d183dd1b4d10c66728d9f07a236ca1b8c3d11ac106de66c83d119a506966bc83d11afd011e1058207036e02ec02f805b00a200842978431034a0dc45df8e2f008e365c69b8d0b19de15046f181c51b46450c22883dd19aa369c03480410196106c1128d7b050a11fc40f863704ae096c6d48d6f0bd6093a023ce2f177e016c0238ced1a1234d40e284cf0a82378c9d88ce51b36450c4a38d9f19a6032c9b8803f1a95011e1e98d850a8234fc02382251a61011e02d8d850a8233ec2678ce307a634fc348845b1c5e2efc14289870d4235043bb928f008d261e142805b19f60be422d80510e6e261c9cf928f0b0634e43bc87fe9b0b0f4c1e8845b0a5e01446178cf51a7636cc0e284cf228633641128d7f10c34f34373c069050a03243794371834a082c103805f1b12361c69983d10a8236320d2c4310a5e082c10381b700be06ec0d28c3b19d636246c3845b07a2363429d83710dce393c66746e78dce02f40588051003e01a406380410de60a44145848b1b0a35a4209808302f205f487b8d1e86e3017c6c4805b1a0a133c22d93cc834b10c41058207036e017c5df8e2f034a365c67788611b4e1a449b5805f1b2e3a8c66a8041018e06ec0e4854306e21a82751c1c91a82150c39b86a090c3017c1ee8da310c23354727c7370d4235069dd937890c3017c1ee8da30376031c020837110c21a821b8c0bd017602c402f80510042122c20986090c02109c1278da11ade115c145881f04ba35320d2c207041638bc0db81bb039210c42978d410a86069427484e30e6e0dc443684cf12de39262e68e9286e3082c1038e2f1a8207242a183710e6f02f4058843909150dc61b8820b0e6e33721b8c1a509c606dc0e48207041638bc6a08543086206ec05e80bb01620084112848b0c12180421c824f10da1cdc2678ccd1996331c12c8864834b0724103820b1c5e35042a181a519da0f4c1b884390e6e32fa0d2c431040e007c00a8129034a16e42c4831b09de4f4c2be93991c77017c02e86850b69069610581b700b6069426584cf09de1a4468941a5840e082c0db8431034a251c0e48e2f1a82150c22d81bb017602c401083710c12180421c87fd049e38ec15e81c900a231bc379928f018e3332637c28518dd38ee22d81bb0a5e4f32717c01f002a14ec2898517024a30ba6a0c1b7040e082c21881a5177e1a8267ac05b1a12339e1e88d0e99cb0f5c9c54c2fa6a633ca5dfc01f002a19ac3348129185d251e00f80150cca1a4427384e919ee367c4a38125071e0e2c28b8969035624b239bc20b003e005439b869109d20c6c0948cf68e6f031c0348207041610c40db81bb10da116c39b8d9f044a352c6bc81e9007e4c541d893868e6f06dc103820b086201041e880c7034a116c0dd80bd017602c40288021177e311c67b8db31aa61cdc350848b08261824300824f1aee0a2c12e881e977f0f4406380690376069443684cf08b6072405e80bb016200841128bbf19d230e46bf8d450e6e07a4350848b130e18243008583049e2074637c28b1acd2efe063806908b606ec2978051050a472a4c3c0bd01621a6c2a1848b112318142ec486d817a02c402d80511a1233041e883d30082031c6878d13091608942098cfd0766340a0d2c05b10da069466f8d130d224daa436c3d319da2186171933709d20c720d2c4cf03921a7c2a1845b0a5e02c400a886110da089494d842911220b8c0d28ed6912333a467880d300de3a8a430c69d19ee367c6a9858105c64cdc9dd84e310c22244100896890db1a4443682250d3a02ec0108ce91af2351466682e31dae4eec1a38861049a261a436c69f0d3a034c1428777008e33d467640478d3a014400f836b10c20d341a283491dae05bc6728cbf19c207a40238069025e2efa430c86527a6138c2bf8861071e21b23bbd39d06860d1c76b8ce504be32fa218c20b040e06dc02f805d00b6007c00a8d5d1ab233fc6738d5b08b6071426783d107a635846b2853b0a8234bc21882e3266e4eec09184e326f208941a38865273a355a218c05d186e02f405d80b100a20084350848b044a104c3048601087235046ab824f1992011c0698d552729082e02f805d00b6082c3bb83df08623c0c7f2931d0a82051c7bf44318eee0f84105805f00b610c47178e3b0a7615046378e491c9d3b5e00f80150245393e0a38f149c93017c02d8e49028e3cc2724c53b00be)) (q (ReplayFast.packedGroup 6 0x2c40118015074a025c04a856504ae05e4696804303d2081439086f727b6044a097c00f026a0f5c1ec83731046011c105812f0d8a1c6c66e843d1b251c6e227837300ba1a4438d843d085a15dc11285d91992336c6638ccd19ae160c0e281e901ae0a14037881c8e371a4405886a103ba0d2c18e46c5841604d41eb83d906e6011c0118015074a1c6c66e86c50086331a38dc0b1002a025c3038d928d8b008c00a83a309760e944118135089e0f641b9805d0aee378c3508501044a4f3c6c98cc319ae33246638ccd00d606f41b781e901ae4e1a097c20b07b20dcc0588023002a4d84662812f074a025c04a857720d104be1ec812f008634b2097c3d9198a10bc69c836f00de01746979361044a34c414280d7089e03a40288d2d03d21afc097872704190ec602e8d2f00a217642c186c51a59003e09a804701d2208c01e8d85001e0ec4271852f0046005438d83a5100a174c49c84731d260ed44cd480587ae0f646d7934d082e133c496471b819601e403483d7089e0f6423680bb00ba01440108413210a1824300824f0e3635946d78d77269a0dbc1458805038a1baa38dc06900ba0144112871b1aae36046be8d6718de07141b7884a8e3701446aa927927650ec67d483d91a72105c38d400f808e04d4411803d07b2003c1d884131f521c6e9b082251a620f6402e8d2f019601441d9c3b31a590ec60078023008e04d4411803d01d200541d2856500d20f6402e8fa91a5e4d841128d2d1a6207a4142825f040a1c6c86c86bb0762083a3fec0bd00460054216932b0749003e023813510463614065806907ae113c1ec8373017a017402880230a5e138c2748da926c235949a681c5099e25bc0078db70ffa102420584f50be614946bb87c3051602b26d4c047026a208c6c284e9097613041b98da91bc61ff621687fc9bc7008c05e8373016200541d284090aee140c9ee86a09b53011c09a88231b0a13042368542876707a4142882907661b8409990909b0b00f403c83d908da0dcc011801507464e146c28da91bc61a443fe842b0a851ff605887fd03b9378e1b983d9004601e46c28015074636a420980cb00d20f5c22780bb01620174028802126c2359482f934d038a07740bc834d068e020c12686dd258e35da6d4c4f30d223ea49b04d85a70a008c00a83a308da02c46c290850a3a13cc0ef869126c13616011801507464e1422246c583d21b126b4c2250af5351e29d86a090a301ac034806d0176007c01088511986332c198824d069a05ba428c06b00de02c400a8479253610a4693484b900a1baa41fd10d222e4a721b8c05d06e2356a138c0bb0162007c35082bd069a09c41a2816f26a2214441f884b099e17346da4d419a6a0f4c1128d3e9a0b14ec2464c2f86e630ba667c06900de386a367c4950d9d253e25686629047011c0839339026a016c4118d0507b2209c92b4823808e04d40a1894f1a82208a4a7c047020e4ce409a935707a2209c6c648239b52011c0a18c3b020e4ce409a80b100ba209c6c6844f26d2351c4a781dd0416363c0e28e490826208c66786a11bc6089a667c17900ba356405d8051004206841a68347199e093406580831b0a35a2724c20b187602f405d8023002a00841d183a524b612ec2bb892d0d4206840c7834d068e333c2818865049a105c204825d1ae136a602381430086351a6a0c4cf1b1d30be9da80bd0162005421b84892536082c35043598046005421d8c2e826b04d4023805b00be0d64237c1431e290d667248047026a35046d4805f020e016c4138e4f0d22050c0318f2d1e1e3bdc77a8f1d1e0237941ac846f031a03ac76c4f0180b6017c02e81431e0600dc028806904be1c34085927b1e5e1c7c22892908e1b097c76b86e10e3e4f6c93d446f80b6017c02e8f03050a0dcc4138f2d0162014400a8359031a3c0476c870d0e1601ac0df8749015a11bc22682b51e56095c21780969e03016c02f80bb004205e40c68ed9037e465c0b08f0b063e09341378d929deb1a447514ed784be0202751c0bb01620d740ee831d068e48ea727c14300be016c79683e31e6139266a08135008e209c0a1805f00b64d747964e2f9c5e0f7c1f090449c5f40b41f190309bc702ec0588023002a0af43048607074936a6112805f00b63ea42a08da907c6050c7964da980be016c0a18f309b2702c47d481dd0a7a46fa652c3e1194935060238d41020e4ddc09a4d41808e053409a48258a5e2092617c4c1074524f6412884288f302c400f8015032e4eb4049413580be011c02d8d891a1604d423c8c2e904b14cc9b9476b83021daa402c06d03da1afa3b5c0c7010511e67d4805f00b6342c29785411b4636940e28de308f220944b784ef0ed635ec1128e491b4d1dae02f805b1a160714228805d1aba014414280d7239511e602f854100b6342c6d281c51bc6368c22883590a2e01746ae80b109c611e4692893d08fe08946bd80d7100a1daa49ec05f187e008c00a83a3270a1ff6833831c8ed720846c9447980be368c0bc805d1aba30fc028818d031e33543508069007a032c9c28d9708fe460c11286dd1af60a143e5435981620772105c023002a144c9d7413580be35046d1820b008e016c68580e900ba35746c48c3f017a008c00a8137028204d469b853d1b4a11446f18e2f0d420d6430486070c060e942058d9708fe) (q (ReplayFast.packedGroup 6 0xe241ea848d19e9014604f8fa900b6003c09a8047017a02ec058805d00a200840768cff19f6055c684812f1a1e12246178413084a3304686803d030211541b7876b0dba1c143b783f107e613d42ed93cf19f203ac0da881302c20a2c18f82551a0104be007805b00ba33fc4118135008e113c9b3882501aa33f402181e9044a340c142812f198211e40ef8cf9069a05ec421412f904a011c0c0825f10d224f2076cfa900b6041c1ec931d0349027e0078823026a011c076812f07aa027c101853b0a82016c35093b5029a3b92101c05b06e6319a04fc3db07aa00dc2a08203029a027c02d805d003e3b9476e8eef1dda30bc34882250382071c6ed8edf1db63b54771832d02de05e4386420387b60f5401b854100b60174028814d1dca3b747778eed185e089422d8ddb1dbe01a406282850dd61b7c38e8edb03d2097c76b810b040504be076854100b6003c4118135008e30c467d8d1105f204bc6a3826d10a2082c660426d88b6016c0588015185e4a6c23c8d09082610a467c836b1a1a03ac0bd84f707e2434c0b1420b80b6003c0768c31026a208c0978d470a82344417c845b19f6011c00f803d018e06041058d1307a634241368257069a0d141a491e9105605bc36e84bb09d233e4382900b25fe13dc686426d801e016c02e8cff026a162422d80bb016233f49b782bd1a05082e02d805d19fe01441128d03050a1bac36f8ed719f904be2a0805b1a220be467d805d19fe4ed439b886c81db016c0078823026a011c02e805100460054089812f1a1e33fc22783d726ce1a441128d0301ae082c9c287fd0aee138c68683a500de10f43048cc119fa00f412f81e910f603b4432420b80b6003c0978d0f104604d4089837304164d9c34886a104da0d2418e426d801e04bc09a811306e6082c02d8d0f07ae208c9b38691008e0894681805d19fe33f40f486a102ae010c06b8285089e0144011801503be330412f887b01da219492d84e308260e9c41485650dc21c7c10241df82ae02c402d8051002a11e404b809319f210bc0d080eb1a1a33ec1b781b521a9055e05d805b004201b4034806b1a02330467c826d06620932076c285076a0ebc3389315041e1a2c393880f102e1afc3d4870101da055c0dd84d0825f04d4007811300b6208c0238107006e0f641ed8f3b025e069699f8eea825f1a4402d805d1e0a0dcc01180151df207a41128f11019e0a140978577074a1764209843d0b0637a41078a07105104be067805b00ba3c1405881dd1b2605e43868de88227016c67a83d507b23c92074c6690cca13ca022c5190991003e0238143001e011c0748823026a041c02e814103be044c09781a508da150429d8d3d186634d46a08d2f27a60dac02283d31a621b144c382850d4221442bf83b084e3194c32784e0836f0f446d841a5808e04d4411800f020e0504089812f128e077c75191a8825f077c05e802309de19a428984c9093a04bc4a3837107a2113c6ce81c5099e06dc13881a50c020dbc2088d98836f258c1e880bd0162008c00a892d0812366420b84f7036e348c1f3c18d01290dc605e8023003e36c46cd81c508b6133c1b58963034a24b42048dab09ee106469481b7031a05c20d2c37108fe09c411286050c1225b40d285d910ca160c158931684e3364c841412f83be02f402e802308da150469e8d351a8234bc26783d31a62258c36289870d424f3c68a84f71a721024214812f1989044e0ef811309e1077e348843108da209c36283d31a69044e08380bd0162044c279849b0992146c28c81df0912251a089c691263a10c2007c0470282208c089800f026a011c13880470286208c08988270a721a442dc800f071204d4011801507ce1df440a8fa91b62133c37384e31cb11b9e9e5896e8a731b9c7d4800f0712044c2dc804702860f9c3be881500ba208c4138d610d2204d46d884cf0a72138c4b5896f0b1e1a2a29cc20b001e0e2408985b9008e050c1f3877d102a01744118373104e358434881350162008c00a83a3270a14e4350858f0d1607744af834b021e2282373c8230226003c09a8271008d0ece24a84b084e3041c05e80b100ba01440a18d2f1a7630bc1128cc51a6200f4947812f0912104c1d9412f80ba34bc028852f12ca071422d84cf10c1044e0078823026a011c08380bd0162017408981430d8a1bdc09782710dce34bc69d8589134226341cc848909c625ac26789648dcf01744138d610b1226842e6899a84e3050c37b812f0d8a09c49da8d3b1f52138c9e08db084e3008c00a8271074a1a04992427182861bdc2c180bd0162017c02e86810b6a156413884e31f521f22138c37302861bdc26086a1025e12ec083805d00a213c438d8d2f1a7630bc2128cc51a72259413884550ffe0714698877b0dcd1c6e05e80b10046209c0ee8d93031e421428184108def0dcc0118015074e0e8c9c286f70aa24c9471d868f09dd1bde02e86c50a7216246b088271a5d14e64aa810f021a211a097c68f09d2139429c84cf025e25a436285c912d91b166d988271a7d04be05e80b100ba0e64992848912d636cc2c48d6082270504023400f808e050409a83d9008e03a44118107001e04bc7d49361198a1a4411284f109e634c42578113085e48e469c806f06de34b409a83d900ba34bc142882326c21a4402380e900860ec2089c05d1a5e) (ReplayFast.packedGroup 6 0x4602423c1c125f5210e28792da905700e493d48278b7a25e2412c0cb2305208e0718fc0902f0a6c836481389264aba11bc28d046d202606a8808900f115440347ff80b21ffa3c9c5110f25178e28685e28ed700f43b547f58a3a4dd239fc5151c091cde067928e8e2b16ec92a4701854e49fa37bc0dd25351af628889288c7f03143fa4635858e1af22f5c5ff245114de1a492ce8a6b17c4853441f853e4182132cffb1fea0f546b942638a6a098c2ff89930d8a1bdc034806f00da180c43b820104ca107c39f453584c61b1437b841300d601bc034806d134e1c0429a8e251bf217ac097860b199e18d43b2872111920cdc71c86a90d0622f493082f71bcd14d638086c504c6269c37b84130d3601a403687370c1618d438a87650e42232429a884d0c7e1cf484e840d081e388c23083771c4e38841e8891e8a6b01ac0348185030e04440e4810712ba20142308543130614d429b8e40900b1034205849d06ee132231fc06b00d204bc3fe80bf08d2119c1278251005e07e4207816b0a0637b46ff8df70cb218fa3fec40d081600bc1c1922304a51f8e34d86a50d56196419b85028f93163423c47018d8a098c34d87010f92037406c854313061ae447b47c9934e17ac37b84130d3601ac03792a30132025c024860b0c6a1d943db872111921e4c4bb84fd23f61244264895c8f2705ac28247018d8a098c4d386f7082601ac03687c9016a1034205801d0bd61c043c9809a8f93269c37b841300d601b439b8099012e006c00e840f081602fc12787938e7a182c464863505861d94193473d8d3a1a6c39dc16b0e73140c33083408e6f269c2f5c5eb0ded1c86035806d24091c0605980b5049e00bc205463f8b1a16dc477463580de01a4036878f0fd210842f283890a8a152c2be85d311dd17ae03780690c0e264c90187eb083f1e44210838d123d098e362841f0bd6098c035806d0d6e23cc46186030bfe0b0c31f873d064d107e37b806f00d218d420f84730d6e233a31ac6350bfe180c3c987410d6e18fe034806d10b21c34475463584c61bdc42488f30c7e18d490091f923fd18fe13186f70c7e1c044ac45eb84c61a7434d85eb02d6140c2828661068217b439045eb84c61bdc20986b50c6a17ac13187218d6e23ca2f5c69b00d601bc034806d0e4211b42a187370bd217ac712818d1eb11cde34d872108da150c0ed86030d3a01a403686a50d56196c32b835b057a1ce41a087371c5618dc70e473980d601bc19b85ed1eea18dc7ad47218c0601ac03780690e421a9497286ab0cb6195c477835b0e720cdc2f690511bf23d547b88f750b1a493406e8f6d002a118c939473991de1a74034806d0bfa0d0493887371c4e38ac71184610b1a4a2c70a802f04391cde2fe86030d3606342a18461249a007494547218c06019c037806900da17a42f586250c463ff4712924d01ba0054060471b8cb60cea386c20104c91c0648d806f00d211cc1c5841f0f1a1e849a0463f84c61bdc037806909d218fc2ff870d0c061c6c3908473071a107c3c687d10e011c8635789248e3717242e389248e0315c410087008e1b1abc4cb463f8d5e26b231ac6f70d3601bc034806d12fe180c2ff886b12fa0804132873b0e721cfc3a790b50f2210841c4838d0722254431f84c90c6a041c4c4831705b918fe035806f0922127427e89728bc705ac101426380de01b438686f700de01a43f58791083e11cc35782630bc6249403780690fd61e4420f84730842480431ac91309d224541c889088bc7181c42e426380de01a403686350bc61fb43f587410f2218fc131463580d201b438d863504c51c6e03780690e7e1e44319841e8def1bdc302893f0d6e235237bc6f700d201b449a86090c0221bc4c989910e36098c15788ea8e3701bc03687390fc61c362f192d70c1a4b9447746f780d201b437b870d127e18044d38877240608044ce87ec8e1b182449f46f78dee1c6c386860912051c6e37b806900da080413287390fc6480c481860112351c3637b885c8e031abc43e46f78dee1c04301860110bd1c0637b85c90d5e1ad43808609127624c44a192030fce1f4497184e912551c06439887d10d6480c3f387d125c613a443146f78b9201a4036820104ca1cec39c87d10fc615c4901838f0d5e1ad437b8601135a2564274897e8def24ac49884e912851b9e2ea934a8c7f18fc20f46c5913a1adc44246bd86860cea29cc0d922b1123e2a985ff0af512261638343067911fe23482a30be618aa23cd1eb0d7910c60f692f2875f124c85883ae87630e444a543af8926134a1b9c5c90b861734610437187b238ba1acc5bb0b92171c5e042f9977a255c5db426d83d20a44106420b95020e445374203893a140a0efc66306f606962ae803082c30dd483741578b3646da09ac5f3252d04be0f8848e822718042af83ff0be903b61228276813f012c049405180d603bc0de90d4808f1634985400f80b6003c09a809f008e01447d48cfa80a302f4058848d07b2016c7d48eea808f011c0a681c900a2027c0078135008e041c05e80b100b6008c00a80ed1982060409784890226343c1d1893d098206ca097c047001e016c0768cc103020724028809f020e04bc49e931d1a1d04be28e81b281db003c02d8c3100a2027c09a931d0226343c1ac8825223224ba028c09f001e04d405e80b100a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1274044506387f21412830d1fb157e177a829c05f04f1411e01784aca07f0c6c173502b8b7215b2805c35b21760a8c31a5007896a25ac3224ffd85820c249564ffb87de10727dcc30919eb08046644ae796722924573838f021e0c247dc493d87de0e441d9893d0f4605643f48cf506813ee6100889c8f5b125c3d64bd99b020d040158bd88f5b147c3d6910e97b300bc25692a08ae30ecc4b585708aeb261c2ba8fb917b23fd65af86b717dd3f961608495215d3f86239841c97b33ee47cb8fe11fc637a45ec8fe51f813fce5b686b718093f9671c892905820e2c71d83b30f4e1d544c0c10f05b1238e4c086b711c52f665ec86b716a13f8e5ba86b718193f862ba816b0a2249442754fc196821adc5da4f97868e0b1c7cb4f0b95da2a947858fbd85823eee0878c2e953f2a742388a9e9f7315d46f48fb90d721ad45cb8b5716fa2d9c2388b489f730d1c6f486670a221a84288816b0e7a14127d4c0ff02793e6e34086a69f3312944ce491d801e24727cbc31b05c93e36230840c9f131a4c33f84ea9f0f0d4443b4f7f9e22012c0d84f7d8c1a45c27bac65b0d2533160878cc49ee30a5c19d4f398aa215f2793c8110d1511c624a838b08e20fbc258841d0f1e1e8a788c1ad0362036404b4f0f892a416a786c01b005e0e8a785cb3f07162d3a782c07100ee02bc05c92a69e07003c4434f0180e6009c6c04e93862e0c4c7494575868e38142ba89289df3103477bc46922e13bd62a5860f0bc13b6e339867115293816163920e9aab0d1c72445759aaa0e7c1cb83470a36199c4c3867b0d4215dc2ba84bb0cc6131470282cf1d46423476d8ef522e10cfe19e833f00ea3b5a77ac0bb264a18aa771c49b13393b7605781e523753b6e1a38ed700623b660b38d809daf0b3416780309d4701cc03881b09cb3155c0fd4d558bc63552727c6730ce22baa6aacd550a36396426481171bd2261c2728e4e9d270c2457c4e599aaa128424d8de91c9f04f424386b90d6a2df457b8b4916e22d5c09b851f08e23ce2724c1ad036203640f24d558bc63552720c297049d38ee1848e389aab146c71d84c9020e045c6f48e390612247c4c38e3910ee45c427282c106a204f424382d90e961d5c7248d551c81392685f8c049c77127c250849b123e261c6f4840f027a121c71c8e41170e0c1c71d4e418d6e2dd45a88b4116da0fbc23981371e6538ee250849b027a19745ec8c0d180a0fbc09b8f170d2215f271ccb170d6e2bba715c687130d388615186a69c3b0cec29a86629c370e6470ac3770815381633382cd0aae198a6ffc5d1258937de2da85b31bdb11ac1e34de98cce181497e4de38baa1a4a6edc031059a077a3dac5d726951eb63da87ad2149308e1bb840e9773308c2e385cd1771308e61185cb178536de81b904307aa36c248ac10b122936a653f8b7f19822c4a610c54b1841364e2ae86629b0b012406d80929b030d0419e82a1049d10863f687eb0e321e442104d778aae15ea561cac3010935ce3428662884301fc21081870712041c2644d6581a64dba6abcd570c8935861c792e31aaf4af43ea4d5588d210326a0c3051a5f16e49a54d2d833209f2688c10f096533e624a838f09611ff61c8923e8fc7133c6e9473d8d361cf43fe84690fc533d611891fc976f2edc3ea4ce58582458c48d4cdd86a20bfa66dc2c10cee1b22667c5810af60e749104907801e241a664c2c105ad306e27f86628ca70d1c0b586528113022460d4cc5a5524c62661c2c1060e0b5a660c2c1060e080416b473b8a220d1c39d4c6f87064bd2617c2d9176e1d4a60dc1290361194e28186530d412fe63aa82da978b11a40604bc18faa1f5c3aa87a517820b6a45ec31511792f0632584b4976f1e9425b4adb8c1a0d443554a81895605b42814a0788c2102a4d6c3912141269e1be846708151c6e38d86a89343044490f499d8d06198a4cdc5c70b962aca4cbc1d313d5264e2e385c91789264628c839b243526363f387d10c8922fe49188bf060e003a4c4c767064d261e4c386b70d661ae460e4987930e1ac43578b86930f2e6c35a8b888bcb152c2f2498395b61acc556497f805a0074094497da54a12c24bcc02b02ed25de3598b9692df03840d741f583ea46124b5c7a50fa9257e23482a312bd25a634085b692cb0a8c355496383f215ea4afc255005e10424aec8110e9a1e7c16c864b0965256625380f309c1255e2eb858085eb174417a4955a43a1f9a481c6771205254633e85b0928f421c331494380620b3c49fc4a70cc524f624a91fb216e12c249dc0d7225924e632786a0926b2fe435b8b6492632a8435b8ac4925f0ed42c845e58fde1f9c2f2492d871e4282494c92912571adc35c8ad492532a9c492c6b5155d247e48f86b90d6e306a48fcb850d6a2e5a48dc307256d245618592b692270e742bf4909944a04445fe49038fde1f9a467caad0d6e2b62464c76120a522f61858af4913b4f1c25b487d8b924b8a43dc1f1053e095243bc67b0d51207e22f881e90e70aec13f486fa46e1f9a436c5bb248921ae0689308870313641c04869819244c2432c1bf21ad218e0df9062875f19c41d7413588d204d2430c0c92501217e06b926490bb015c948430381a20c0a428c1c521291b2e06886ca86e311b41b840ed8c0603b2426c0df03c920a601f882890970f6c67248498a2a) (ReplayFast.packedGroup 6 0x151446f82d30e2a1adc5478b23180e44b451747158a8a0d1c7808a5717362be447e8b73040219e416086f517da1f4c38a8b9491bf236c1a380891e023b6439e8bd9095a2e741ad88d71792237c35b89b115ba2bfc58a82ea91bf198c2a2834701122e741ad81591e02145c5cd88fd17322ac457f8bed172a16ec30782eb1aae41840c990b091b72da435b8bfc91af1cf445dce3f16fd21d6589912d1b51215e39e80891db20d1c780866517b212b45ce866306b6237c46b895b15b2215c35b887512da269447388ba90af215c47888a511ce236a56cc6650e7a0d1c7808089175e2fb42b1801b074e2e124adc4950cca198c4ad86b71aaa2d446a08ad89aab008401185631bc60c1448e4d41868e19945ce835b1e022d445f68ad715660e3c2df8d5692b719943318d4116a22abc4ad8aac9a83008401185631bc62fbe4668305001d256e24a86650cc615141a38089173a0d6c0ac8f0116a22fb45f78aaa91af237c1a3873d0cca2f644ad88d719f329c435b8a4a91af02241a38f011db21cf45ec84ad0cc6151410088d719871adc582915917c9235e04483471e023b6439e8bd9095a198c2a28b9d06b62d9c46b8ae916b619e4160849717da1bd45b187d30e29256e66186b7158a256c5a84cc391ae2d4455048df868e1cf43328bd91806237c60989750402293435b8a7c98272dec35b8c1292eb25d435b8bff0f5a2c424bacaed0f5a2daa46fc73d11be1adc4ba8b51159d237e39e88df16a22a92601cb5d0d6e2fa24b2c35b12ca0cea45fc8bf11f92fbe2dd860f1aae41841c483e916052fb60448aff17af1a94970862724212f2624a849717cd2ebe1bd838516052e9600788cc973b38743534b51868e3c04044900b16a240fa5c2cb031dee10425a8caff162b062c97044ad868e1964256802306f60e0c581835b1c420cea581c51715fe11040c692e095ff121424180c08e7b02241a38f010a2e05ac19e8d810f26194c1ad80210e7a42a483180c0957f2afc82d4ae7a112132254fca9f05ad2b363428663034b156c0d248018ce6200255ec55d043216d255cc39309912a165bf830716252a0e67c8ab494df471c2704a3da21611ea517cadd19822c8a4aac2c706820bac118810712a926364c69094907f0a0c41f491f81ae18dc14490c290030b0418586c9257e159c40782d70ad21a2a3d8c8110f3e42bc25940898112261a2bad2a509690ff633c82c110010ec61c8838f1741082e160830919890226044820b0aea2e0435b8c16841715d404486b50d722e32044c91f0d7a3e5c04483fd0aea13941058a83170a2a145f6420b89ca152458187b1076228bc53d820b14de28f424a83070582043c32192be876313943d88b031252080455c83b10fae1d545738abc87630ec45d24ab9959a2c3a3d8ca6715fe2f2455c82010ea21ec43e9894a9607293c5a88aa716be2dd41008ae787220ec4569c96b0fa9247e04486650aea0d1c48f851b232d2b365668baf0402330c54fd2bb1295247e7cb808907fa247c5418b8517da300c542cbd715a62c54605839113230804661875312d71e941d9491f92d63e5c1fe8549123e1adc8b18a8492d7199404491be8f630e443d8491f949e2a9c5b68b5f15de239e10087ac8f630e3c5ce408987fa247c71c8f9712521ec435b8a850402330c3a887d3129602242728bef071e3f02044cf9712520ff43d886b7150a08044c286651c72247c2a4867b11c63fcc8b187ad01122fba3d8c3fd1f2e247c5278b8711ce1af42728b031fc612543d848e79f2e24a41fe8a4f0402239c3328e390cf6238c48f8b6d0f5a2d7c04491428f6346045a047ad8582152424986790c9a1bd43aa87d305ae3504959447192d6252a1fec6650aea0d1c238851b0d42182c23886b90d6a199447a891f11f219ec2a48af70f5a13944948b71058219e40448b7d0a3e125c40087b12149022628d816b093a0224283899107f91eb688c84e502b205ac5b887ad16f911c67cb91c3221e1ae42388af5155a3ff45bd44719f2e470c8878d550d723c2c54f8ae708e23ff45724f0b95da2a941848f0aa387355433291bf8aea0d1c28891978c161a82887c6b91ac31ad45b34d558d721ad45b38af71aaa2df46b08ffd1251358635a86b916ce35545be8495123e2d246b0909d863634ba6aac6b50a3a1ae43328af7123e152433d816b0d7a2dc46aa86790926041c929879d0d920afc7be909c98072e145418ad304022c5466187530f4a2f5c35e8c03135a2fb25d2c94b071a2e9257fcab916a2330457f4abda21e2af28c1c0ad0f861492836c49523012c0e5af8abd1606080483685c9174946062e48d609db30d1c0158ed8975f2f4c1c68baea2c72c5c6068ad5180a456610082c1092e19e48b18cc2a28715245778b7516da2e1c5538b41092e19e410082c10b9244c636487cd256544b633c912b8582458a88cc51b023e3552887ca6f16be330458150ff80ee44aa87bc38f257d435e16083091301434e24b87ef858219e43f750b7a4c204f401582cf1b0142c61c483e9088142be08382eaa14f0c6c847509d868e35541a09091020e08c4248895592aa42562a485e0a1234a7c6c043fd87fa3b5a844c99107263b5a836ccc325764aca834c20125a1419e15190ba8dff1d3437f40898a3a418c1a38f011b020d0419e801b004200ac15092a10182)) (q (ReplayFast.packedGroup 6 0x2a0e1c18408927b198432f893c94fb35fc80283d5201129d614c85b294c303fc3314a5da0924d348274a5387ae0f8c6c44a3b822a00c2517c2c9059600c24d2c34b072e269226ec4dd09ae198a4d2c11f13374b6417582c9006126460488e629307145c8be497781ee03e433149758c061a824b6c5110a0125960f281a890c707b4431494b8956140a39cc34d048a252c0b585110e71252e6f485530c0609142fb85fb08d2102449ac3770afd247e301834d11af145c3504881866a1c6a43ad2250f262006254840a8f630094386466d9e4a34241ec8f2084f304dc78b422984f2022433682bf04521ec43348517068e1a843058875062e20044a5888110221acc50188d70d152206083934290eb022432d888110e9239e57a813716dd235e2e585c7169119b611488bf0452022413c84e30bc619b447386af0d66280c5b88b7d15ee295424b88d691cf15242e585c711ce2eb45d88b4922b22bea336c2290f621a1c4c182790cda022428b82290f62266c2718edb12d61a2c40887cf0c8a0e2426486590fca2204343831d068e24d419d86a70462183484a466d84f202243348517068e19b48cb48e78b96171c52f466d845219b445fc6af12ed19b61a3808904f2138c85b82290d0e1ec418e84bd1e0219a44b28317100222fc336868120f6209c78d868b10221f3c3f292b3240608044738055068e0cf41a090a91eca0d6c3519273057a06f457f90290896400448f902692d70c641888a9092cb022413c87b104522204343831d068e3c044b288e78316239a4b2c347126a0cf245fc347173a0d6c45f488191023c0c187888292b71764115493d870e3b5a3a0c375079508a63d88279011213a428b8741068e19a4350860b0452196c43ac8750d51248e7498922926315242ef48758a2e252c33092250cb619a41a3835b066a42a44988875035d24c628b90e9127a24c4352494b8cc20d1c7518ae6927b13140cd8440926311a487f42298112145c13c8669068e1a8430584e90f620c743a08f01126a0cec09788e7068e076c874896512620af41144935868e3c0404485170cd21a8430584e906b62bfc47381db057a08bc498d07b17ae1762491cab1061a2a62473c34712ca2bfc97048bf81120d1c7808aff162a424245ec5bf1851200600786b311991ec613c873d868e38122b3c00f124509e613c873d0cc20b1c3d886b316ca48942b347b18e7a0b1c330827910021acc3578af7155e48943d8849516f9200638a82788acf2ab45bd8a5315ea080445e82c1092a19cc16b87530ace25aa3d8c54910011cf639e87b104f222fc3598aaf16ce2df45cb8a55040211c41c78b48917f1abc13c47b184f21cf43d848a18d661abc52a47b18d5e1acc5018715068e2df457b849511420c443d8868a9143172c5a4487d892a124c5b547158d5e15c63598b66895b0e444b64279895a15c432a80890a2e0d1c8cb808904f21c5243ac5170d4210e49704279858e0b3c32d8661068e43ac8d4835b066a42a428b870d027613843a082788f5b0d448d44715858e0afc330922511421c543d6854910ea2f2474989811d261d2c364810f0c8521d6600849310e91eb65f38a7317f62c1c5b48beb092e256a386c01702523a8a2b8c08909ce1c341638661244a24d44678c130ae22a2c35b8a528ae308042b88bc3163e2e5c1c789908ae31adc5a3838f0b9215c2386c70d0a920b1c15f8661244a21f424a87ad117e1adc53b8a5f126228fa3d6c8e7040211c41c787ad0d6e2eb41898cc48f5b2cf43d68ae491cf12542a488e715962acc54b89318cf243da473c6b723022a7243ec54911ce29d451d8a7d14ba124c33c90cf10f9239e473820112e9239e55286b7159d1c36163870d11cd24be307892e91cf33e460185491262330c5ad8b3b16ce2ba424b85c911cd1c363309224895b12b44a588a1145e1c34256894b127925f65ac86b717c524f604486bd068e25f424a893d174646045f1497d8a2e26944be4a2f895a252c46d470d8e1a12b24aaca8f04022b72238c4710765252e2738088917f293452a906d148d1c3604484e70e1a22865aa8b988e1b02241a3896521d6183427388db0d7a25544be84950e1a2a3c8c08a608e8322fc450470d8a920d1c78080890e1a056483083e90e820ecc3d187d31296080438a474187120e3c4918b028e1b3b640448517068e36041a0801b046204a484a81b10fce1fb403c87a10e821c34541497d94fe2b445898bb304022a14160838f153d255635e80892352139c1a38f0112ca43ac30688bb092a25544be92e115fe26c647e86b7136125f60ed818b10420b9a478c2c12555239e33c88d691bf04dc186831b1e25235e2a48201058244c2256c4ad0cf613ba256c347095a237c46b8bc911e228bc4738a8d17322f84590839112fa3302473c549127a2d645358bd111ce2c02517cbe714e62fec5b4854911ce2c1a478c4ad11be235c04483470a2e236c47889a58cd6465a4b6c38f174523c655d893d1305237e04483470a2e182c8be48579e261a4479444ad90ae235c5e484ad0cd61c5446f86b711e1256e2a488e691e330ac5478c07145e2c8c2a4912c91cf19e48958cc091bf235c5e484ad0cd61c545b48b9916e6152457c867905824afc1c78b4a8e2b2ac435b8adc895b235c5e4873d01123b641a38f0117b212b45ce866306b6) (q (ReplayFast.packedGroup 6 0x87c01f81eb04ba0d7413a8d7d063e216c438886103a208a40ee8d38924f01d403b8d7100e6349c2c180671abe0a2c0f6918d1b59245e03b807119ae032c70590e91b55219e4cc89b50b92249a3aecccb1a86097c6b342378d0215648ff420780ee01cc6d08d25122e081c4cc875d0d36464c4d7910b12f6223c287823712c11d760398d2500ee263a11bc9452536267a103c5b90cfa1a4c103858300ea35bc6ae90ef0e4e43e46a680751ade07b40398d2500e2335405b825d24d208dc18f93aa840f009409d8d0b063601d46b780af00e2087c6bd82751a9a096442a8871026e15a44338d9709ce1d741034917922e24623aec025002e05043ae8cee922f265448b85bb124126562df85c313294a6e0148017128a0ea41f7888f12f5267e1c88d96931f1414885897a9233263c48c85c9133d333e3028ccea37b493c8de8444a52300bc01682d09f8318142bc47ef892e0fbc3f787e70bbd1b1e28c83990d8e38826c9c6811b253b867e08ee0a51f01d403b9150a51b181c977528b848a0d14076928184fa036c04a527f869209da935cc4724d632e263dc3d918f549ee3578aaea4f30fec2fa52718cca19a4277526b87b232c2932c0d1019e325292dd1390b6508460f48210a163192416b44298852037485850cfa19e15aa92bcb69248f1abc5b34c9985260a1464c523f83d248ee142820ea47310bc1d45237886e47c2918c54719b547be0658ffd082e47ba914c41710d52b4632a8699016e2b441ae52238cce19a489b4a0b9416043c4ec522182764876015821ca01b3f5c78d82f72019486e2ac861d0bed481e334834d2391480e950824ea403183496651ff8c3a16c28fec049013547e6303857aa3eb18748b84a8389462a0a497c5c3125d47b6029805500b2342a7a0c053019e0a0c0564df18d361a740d74c1b98360d020c0c1811be205fc7a051e98d7212028e6c25f01921ca4897c747225d472e3028580a38703d407c8502a37f146c2644181830237c2878d0f121dd1f2622e87c8a32f0314032517b854609527a2c4630799381e1c6856a8c97192c2694df59bea05fc0bd8e069beb37d40c08f44a2c7373473e817d1cd137c6701817b1be1450e7428dd502fa39b27a6c18102fe3d32898c99910fe0804451512d8056048a895c029074944a60778162a2374a841265119866e473a885cda509ee368287fcecd07b23b1287bccdf07b6396a870ced1099e3b1285ec4f502e142de12d8283056542c6230848a9c2b118470a50af82de429600c90a4a15300b400c86010bfe0e92726c2c50649053e0a790a8975f39345d78ce89c87390c0a38ce0a153072444c9345160537be036806b1bdd1cce0f582590e651cc66e28dbf0e62370a852c02d07494226017802d05a20dea836c9dd0d5e277a831c58303d2083a830c34d0c06260a4f9c9f30b92288282dc5510ba215ea81fc46706fa0f3a814c00b2017004440e489b8bfe226a697c551201529a622f861a94cf015402b830094cb10048fa4a638a16140a52cc10f268528e608892b6945328a451c8a6a9493033c88d806494731abc534447d889a11f2514ca4914522994273903e945334bc1828a591452299c5318a39021e04dc160867905b21d2c33d87571fe60bfa533d02909d2299a814c6b9149129662dc8a591db229aa7bac31b1eea0b9434e9028a0930d0c1755041821a12da52cca690b9a296281fc6b914cd40a69238692a017174c2bd4249880e140211ec249047a0222804c07301c24382009c0ab014e0294009500580a644a2800c5a120e53ff622a836f07713f8e128824d03f217d27cbc1c522f539360a681471c99226e2a985f684071434101488791c602f40588fe31ffa079444d848d1f2e221a452c309062622927fec0b103ca238c05e80b1062623d42468f9711993fce1a886a89fd3033c0324fe3974a1ae44714fc18d223bba7d7c5591c713bb60a1814d1dd93e5e23b93269ecb19649124f25868e0cf2789c5f308153c2e1ea90389e03050c0a08d3e8d7700e435d91cc9db749ac0324ed986364d2a731c6690cc612f41754e3f8d8e15fa71cc603240d217e144885e92271824489495f8be6257a4abc60712ad3886302923081db0d140764829819220a2421c601108505a628881689c3f181c6bb4a9986862a6270ec0f30279110e03792b48883110c34d84409c0b0bbc1364da98a16150a6abc04d23813556026909f024930060e88c009a8319ec35282a910ed34ce1a482e499f31a0431486a699d704448844cc386921a82609c04d0745300e0709104963f4a3458f43f987f21402600c495021a12cc85e90c497db012c02681a897d717dc20f85b697cf01c403b844697c3493c8de843e92cb01cc03880af12c92f6632c865b02092f5e2aa83970af1248e4918bc99d2625aa5d9c0c523d92ebe0a681411a052e8e2d58662973b125425a4b85851611e24d2c39f13492d4607c81b0964302cc0f24b15809a04a2589c03102ce0cfa130c23304c12c0e44c8d33267633aa573c34711ad20663aa88190d152b661cb849f099124fe342893e95a301cc03a834095773fa47d7825f1c3d25e64bc824c951b01dc546494b8696059c08a81b082d305a44a54aad852e0a742fb432384660c8a412c04110492a6616382e6951b0ddc0184935881e155449a4a8b85864ab2542c4572081) (ReplayFast.packedGroup 6 0x43cc9338cd587b632fa668d08b1b99333603693b8998f497c6dd4bb38376374a581c011008d217e06b829307b21f223f8c4251c291f7e9b78dbe8eff071c6e9453180160a2431b80d7089e0164379879b090214c46e947438e86217c31b82890b0a113c3bf87f10c311dfe31b858507ae1f7c35985ce8e8716141448637089e1d0c3bf8618856f0adc6e24a9f8f8a186215bc28901ae0f6431b844f1b7e00e403286d90db61d243cd91e9056d28ae07d8a059b76274e0e08dd2936b476c6dd49a3808e37324cfc0130c5e18c46e88dc505361fe24ccc32b069a428a2c9c5990b2526561a68087036506060c08e60931f136426a86629317262c12e82591bc1262e6ee825b1de526165b489f102222ac24b8c4df0cc525864b089bf021e26da4b0c10b021a28aa49bd38102a6052c772492792663ada490c9211d8e10646e84921883610546e7447d81a245a423e412b809204aa48bc04b0cce19a448b4919809a04aa48bc377247111f620a847c92231504279490f8096488a29fc53f21cd2416502810f13a52266080816e829f2264581814f19c6051467d48f987b20f446cf48a38af60e8244fc01b005e0e9a44bcdb107b6410a444c54b256121c608f834b0a363a8a427c605109d12ce24a810d096521860298eda90b701c403a8f3c909f14641cc8be6906f3ab47458e9f1d32035c399401380261cde35986af11f10ca603880752265081e31586a48027004c39b898a8027004c0148025002e009c98385b90cfa1a4c39b8013015e081c00b80b900520f1c0f2807100e606a401284e51221081e05c802900260f1c2728737040e009409d80af03c619f405c85b9091a218400b8025024a20f41948837267e3a0241bc3e311a2222449088370c7a21c2194c07100e633846718cbf19d233cc0be863d109d081e00b8025024a02bc05c802900260f1c33e86650e6e02dc03b807100ea16e4430883d10ee0d741c084d50cc60ca424682bd04fa47e430483a7040e216c43f8cf1126633ca42dc85b11a121fe1f183e11d6d218618d869290b71adc35c8984906b097412d8e888e6f004c05c802910aa139c1e342fd8c1241aa009c2fd00a216e40098ed91195004e17e8013213a2402009c737016e009c10e82fd00a246cc009835d106a4274460835310b6162478e813710c120d617e87370b723b644d1473785fa16e442a831b25890bfe32d865f0b610bf600982fd1202004c39b82fd85fa20c441a82ff068e46ea41ac025027602bc00b80730246077441a8143029a3b5241ace431cb90bf605b82fd05fe46ec1a3882e906302dc417c35d10ed1d1624b8cda85ff02bc0f282ff10ed1c362dc83db1c5d0bfe28b80b7004a0d741a384e90e190bf605781dd017202dc05782fd107a0bfc27292e685ff223c03b8143029a3bb47748ee709ee225a17ec017004a048c03b807100e60bf4433874507b6234405b8071004e07446de80c5006a39e42c18589043a39c217ec017004a048c41788350626009409d883110fe0b0416c874b0eae3e1c03b85b905fa0bfc066814705f6395472990f70516115423c42ff80ee01c473e8dbd176639fa17ec67705fa0bfc2c493c8912f0f6c487487f80ea39cc0a38e4a90e307440858e7490b7014c03b807100ce01d40398fc71ea638647ee8eff1fb63eb40f580c5006a03bc1ed836f1db5004e00985b910b621c42a891f910f302dc05782bc90e302bc05b8871057a216a438c013251e02e405b807500e616e48fc865f0cae18ac84c835d0d4d219e704916290b721c42b4886710b521c62b488670d6e21e2433c07100ea1d763ae9277198e09646664861a35225c22b4c07100ea09d2244c0b706b908d66df85691b95081e49b89410b922412009c013040e08d42c48918846b02dc013821d004a08d409d8cfe846b02dc013821d1ac601cc68c81bd00ee357c1b784550052005c26784f70a5a1f043df90f30f020ee41f883d308260e946ad40138b06081c2dc82370026122443b8999135e26d42e488c113320b4c480886110ce0c1c465805900ee01c4033807500e6230416091b306a633446ca8d211a0e35ac22a836f01de08d41dd87730d7e010401f8a9e90cf01d4039910290c324044da80b7015e0af443f9131055e3512244c5b909124d2c18d8897113e17244444489933226bc45189b50b92160c48080730912232c02c807700e2019c03a88c123660d4c6688d951a42341c6b5845506de03bc11a83bb0ee61afc01f8d4890ab240439bc6b71369014603a807306864902009c5b900264d2c4334013840e21842c180b7004a0144009835d063e04ec00680730e6e07ac68b8d51039a33f239bc07500e6346c6808d75039b1ffc8a2884680a3014410f8071039a333439b80d721d233620e6c0c90196031c6bf90e91a6101463408854802701d443081cd00e6346c0388ccb06de11542c18059004a35d46a1803f0276340407784cf0026014242ac5b910a90736430836f08aa16e411b86810b06073442ac5b50cbe02dc057807500e60d7484c82bd0455073602c80b700e2009403a807306ba087c09d8275039a34746668d451a0600fc12e80ef00a2215409b8012839b01c40e6825b04b2331a0e6c02502760c7c057885b10aa21c441f8229039a04cc0ee8cfa90c316e411b80b7015e01dc038807519ae35c448b89271a9e)))) (q (q (ReplayFast.packedGroup 6 0x36ec0df80a71b82015c03580a10d860ad487a90f30d82132c26d8dcd0b1a402c1df46c181f636ec03580a1037e029c6e08057056a1bc43e2802d1ba61b042c683cb1b991b060508a690bb61b02361c6c30d0a04fa360c0fb1b7606fc1a880a71b8203f4050802b0d811b0e2c18dd701f636ec0df8351014e370407f80fd014200ac62586630ab21b062d38dc3056a33322d3c255261e093a1ddc45d197e0adc1ec82210d8616146ea40a781fe03f40158c4b043a029c6e682358b4e16bc33140a7989603fc07e802b043a16946eb858301f636ec0508235197e029c22e80e7005639cc0678dd11b8a11841108dcf1ba637541b784f707b60eec66c87731b861c1c3c088470bfb0fdc2cbc31f1a41029e0538cbe846b32fc012801f0182030c07f80fd0056087407d8dbb0142029e62585a51bae11742c1806b027e1a1433185971baa0f6c4e986c281430a0405382351bae00ac050861d04390a3e2d18de0846b0a246e28235014e0284140802b043a088411b423581420a3c11a8dd6851f00ac3804235804a0a0400f82351b9e119c06080a100560a3c1448dc31b8a08742d0821f0576371c76a824c8753371c0a58cbe846b0fa405380a1050200b400c801f004a00ac625821d0e0215648f185a10b5e375c2f585fd0c02180c6ea8295051209346e48dc51dae267c3fc86631ba236fc65f905507c600e423e83a91b95029e050828101ce007c01280a71bae0a5414782891b92370c6e2887b025e0cdc18f8dbb1b7e088415d8dd5018232fc6b180391ba20f8c6ae8ce91b9a1b4c23387051ba6211c6e740a781420a04015821d0c4e0284140801f004a00ac06080a704aa370c31582351b7d029e0128281003e0284016801918963b5c053862b0b4b16945d140a7805a0c7c050828101ce00ac07f84ab020636e42088dbb1b9e08742c185ad1b9a07346e940a1850200b400c801f004a37041498291050a375c6e48dc51a36374405388171b7a32fc78e8ed71e7a36fc31580391ba61a8c29986c10b0602ac0508c4b0cc616a42c98dcd1baa0f6473c886b1b9e104c9754f3d9ba637041458dc30526375c2f98dcf0bb60a446e48f1d066e36ec18f82851b8a0094053801f102e36f468d8dd1015602a4073853309ee211c387872d0f8e0fdc1fa852506de24cc26591f31b993c766e0828105223bfe1ae8dc88d8303fc6be40a79b820a4c6eb84691b9e11ac6e6836f1ba60a2c6e182911b92029c052828101ce00ac3118255063e0cdc6df8dbb03d2211c38486c1007232fa68dc2931bae119468d4ef38d4617c43314eed8f8614b276dc4690bde4a5a692c1bb1a4935d62c38293041e1cbc3b68d74804300ac6a48583004208646e040219db2009c0108edb00da01bc6e18dcf052e119c773c0c1197e3b9606f8e8c9db70a4c2298e7303ce207276cc1c51ba524ee14984cf0b1a24ea76aca992696248a751c2211ba93a7e6e1806d1b9243f442ec85d1ba53a660098dd49d170a748824e898442370273fcdc300da09648614e7381a232fa730c3d1232139760a38e55a23a36f2721d2a104a938be12a8411063e466270cc0cf197d385601783c89c1714bc34384f09c13133c1de4de19b7a37760a38cbe9b5b16b47f34d9585e235fe10f8dc69afb051c6dc4d758526112c30c4d6f81a240126b5c46b079d359e01c8dbe9ac7004c050828101c644e43fc846508c237346eb8dcf0b0a32fc680cd011b7d357e06f919e9abb113c01c83e319d21b6c3cd80d11ba618e489e4d51854e08842ce8cbf1b8a36fc01c8d511b9a0f6467486d3220214846e282a70c56176c11c90511b85354601c859d08da11ac8398d511b96176c1ef8ce90da644043b782391b8611fc6e78921089a0db41f94d5b844237126a8c2a708d618aa68bc3e119f70f241ba8dca953f375c31b845301ae160c14080bf099633ec6dc8055038608546e0829f1b862a7c94e42158386015417b813921ea437c394800d042904e60038009027133ee1e190ca976701b40f693149277085437d92f88b5718dc49d42b588be374a11accbf03d616b46e6859d1baa160c06180b500720f6c0328e790da61b5436c8dcf220216ac38e87491b8a0a0c12c8239040a0ad42ed82350c7a0ddc6e88425081516ae0718dd10b56113c2298dcd0b5a375a2d5c0df1b7a038c6e880c30072160c0368c4b1766373418184cb1a2e0a3c6eb85a50b5633ec530c13d01fa298268bc053028e1f2c6dc81b51a2d2ece06f8dbd0186014c03685ad1bae0a3c5d987ca9a9f43440324d4d828e352609d8db89a8b132c2678cfe936b07140e089b51b71349e3b88d269a87052c6e34d27a0b241446e685830b3a0ef41ed8dd49a4b114483e4d218bb609520dcc1b9050e1f2a68ec06d051a43d268dc2850516371489d8dc29a33168c2288dd28a43336c02c8dc501ae00e403286d30ee214846e0828510be375c2348dd31b9e4a4c7fe81c50382132c6dc8d17a4c236ea290ccdb1b8a035c01c80650db61e6c36987710a42160c15b8dd708d2374c6e78ffd099e48846dc45218896035c36b8dcf08d2375c31b85210901341e2d18cbf19b6340e01c8ce89a0300e473c4cff827a36e267ec45b1ba533ee3f18db899d303440324ce181ae18f42404cdb87b232fa298c259056914861ec845d0fee0ef429885211ba533661b788070f06) (ReplayFast.packedGroup 6 0x4e46e6845d0d5b04e46e680111b7201ac0de80e701421f8c86f4619802236e417882231b8d0bfe0ac81391b9a00446dc801f004a16e410982a705fe112c227828f851e030217fc011027205642dc8213054e1b042c180111b7206f403581391b9a02848908cbe84272f6417f85b10cba041209cc213027237042d685af0d4911662318dd0827300446dc8ed9004a00446dc813905ee372405082130b0611642cb86191b8a1fe46e88e73199a370c92f8dbb00d6207430dc1e91b7d18660508e1908b2084c2c18ccd1b8600446dc813905ee37243ef806b198d165e14d82a11b8a370c70c8ccc88b332fc2258139002236e400f80250056051c15a8dbd1bae1c046e082f71b920aa468c80c0886337249398dc2842700b410983c8879f02848288dc300da4012109c139002236e4016802b017e02d410e8dc105ee0bcc6e48dc7079620846f04139802236e405080e7005a04e4225846708c6374c6e78dd1038a01bc73990df09960f2c09c8dd3002236e422581c508c6374473980a108ce373c03780550de21f14866846b1bae160c1e78dd50b42084c6e043cf8c5e186209cccbf027237440088db9028e36f42d1911c8273374c739802d0792160c1e384a7099600446dc80a101ce312c0e2845121be01ac09c8dbb1b82040411a41d5a00237520dacfe90006083207fc6fb086103ee0088d951b71028e384872903da015e17b820c8023028c0088dd7055246aa023c1e51b79004605180111b8a0a5c14c8dc31b82011c39380570b0643ba02bc0470e4e028c0088dc50532370414b8dc303da268c05180111b8a0a6c30680bf005a1ab41e7404781f636ec05180111b8a0a6c6e482971b860c8414c8dc103da28ac05f80a101ce00b487c8707047605942ed85dd09ea10446e74011808e37340088dc1014602fc016821b09b60f3a023c0111b8232fc02980fb1b76028c1528dc9053e370c1908e190166039c22e886502f2011c1b081dd1b79011e70c87331b7d004670c8dd308be28ac02b80fb1b7601ac05090f521e61bc486680ff1b9a16340238011077e132c09f40ff814602fc8c440a7807633ea051c0fb1b76274c012801f03aa03040da8dbd0b46028c6eb8d5f1b8a114c06180a71b8203ec6dd806b01fe1f7a0dac0a31bae0ad407d8dbb036a03fc22c8dcf0146375c012801f03aa030406180a71b82015c03580a101ce00b401580ad0de21c2c3e28ccd0c36370c2ed8e2e81ff03fc6e684591b9e160c26d903e81ff11646e780a31bae009400f81d50182030c0538dc100ae03ec6dd806b01fe0284016858d08ba1bb46de81b50de21f143f985db0c3511660518dd7004a007c0ea80c10186029c6e0805701f636ec03580a101ce00ac22c86c31b9a16343768dbd036a02b43788ccd0e161f146e98dc3108e165c30d46ed8186168c66d87c9197d1b0e0ea802d078e028c6eb8459004a007c0ea80c10186029c6e0805701f636ec03580a10996374c0e084f71dda02b2051c025003e075406080c3014637240538dc100ae03ec6dd806b01fe03f405080e7005a00ac62586a30cc6374c0e085fd1b9e115c27b80ad0de61c2c3e1872d108e14b418f84cb0d8609546e18ccd0b0618aa361c5db0ab20fdc6b5836f1b9917f62f787f283ab029c6e085a703aa370c22580a31b9203ec6dd85fd1b9a119c2358dd31b9e375c0e085dd22f117f63618dd1014e37042d381d51b86112c02b80fb1b7601ac05085fd1bae11a46e98dcf038213dc05687c30dd917f622580fb1b7602842fe46c38b4e07546e1844b016a028c6e480a71b8203ec6dd80a1004a118c8c58dcd1bae17f66e9858d038233322d3ce731ba232fc06684dfa1d236f20eac0fb1b76274c22580a71b82015c07d8dbb00d6028405686f121ea1bcc38590cd21e61cb40ea8dd709be119c2308dcd1ba2163458185a6885710ac35045a78fee32fa26fc0fb1b7601ac050844b014e370402b80ad0e161bcc39681d501ce00ac6e784df04aa0c7c4238dd289bf373c225806b0142015c379872d0bb617ac26f84f71ba5137e225802d00320fdc1fa836d08260e946e541d58896039c015846b08d237346e98dcf09ee211c1b785fc8147029c6e0805701f636ec03580fd0142039c0158351037e028c36086c30e16137c225846b08d21bcc6e68dd31b9e1cb427b884706de0c840ea83f689bf1b0c38580a30d8203ec6dd8351014e370407f80fd0056312c26f85830b5237343b985a71b851dce0df80a101ce00b40f68321199a43bc0b284550e4e13d46e790f90822176c11d45a78c3a169a26fc0a30d8203ec6dd806b014206fc0538dc100ae00b407e80ff0ee61bcc39686c30e160d44073802b1896374c3c28dcf09ee211c1908dc30b4e17c42ed866307ee0dbc6e684df1ad51e166dd87850fe71044205850f0a051e1602b85db0be6218c6e147739896374c22d84571b9a373c6b58edb12e11b0e01680fd01fe028c07d8dbb037e01ac05080a71b82015c36080ad1ba6312c22d8dcd0b5246da360c01f004a030c73980c108ca3742051c0fb1b7606fc1a880a71b8203f405080e7003e00940158dd70d82030c73980c11ba2118c2308dcd1ba6373c2c684f701461fcc3c28a69100e07562ed85a71b85028e7398dd11ba611846e784f701461c2c3e181630a5205e429781d5212e36f2360cdd701f6)) (q (ReplayFast.packedGroup 6 0x160c22c8dcd00be41cc89a8dcb04fa0f7c15e91a719d20a6c6eb84531d3d11666828dd10d3e1a6c65f8dbf007203ec6e085830b1a0f646eb8ce91ba6469c369827d0ee244d423f805b1b9e36e42678ffc856b35346de429983d200e467482050e461b620a9c05f02a60302108c583039a375c2c68dcd08c61fe40a9c029079103ee7518021997e004c010858301f6370402e81531b7e08446e685851bae007c37e4211997e14b422c40fb8042004c2c385891bae373414e9052804332fc010805b00ba017c6dc80fb1b8237341ed8dbf03d200e403286d30ee2436410780ab0dd9029e10880391a9d008637d8dd7002600846e0861b226a03046e185a7053601b48778dc90e520ad442e4021814e1bec6eb8013197e44e40108dcd1b7e03ec399402188960a6400980110ff20f041e28dd10c5e00cc010908c8c5f32fc14c80130ff237441f1862f1ce633a436c86db0fc21e6c2e78e0b0901029e0098cbf014e37040a982991b7e169c3998dcd0ff214b46e84733997e00e473c8dcf08c21bf66ae8dd0814f1bec6eb8cbf0526186c89a8dc30b4e43bc86c86d3014e373422e86fc814f32fc68b8cbf014e019230dc293002632fc05f844b0b4e1bf46e687f91ba218bc30d8d748dfb0f6c23c46fb802632fc00f829d1ba20304739846b08d237346808dce8d870bdc6a446c19b9a1ab600887748c33113c1e8915e8a4337346df82ab017e148465f41f19bae11a46e78dd319b60dbc03780591ce6112c00881f11b860a0c4da90f521e635141dc45ab9b8a18f470c846b08ce375c6e7821d03e236fc93e8dc28b2f0f8c029806f0512112c2d59005126600cc1ba908c8a5b36fc01c852d08d6119c6eb8dcf044237541f1862f08fa372c1ba83cb09b636e410f8d428a5b054c1108e9882a744e406f8dbd02a635fa1e7c5530afd0eee23f806f1b9d073665f81cd1b7a0bfe6be8213802204ea0e6c0e108ca44720abc37502ad04e60a58db881ff00448c740fb819a36f473990e91ba1028e0bb8dba814306ec949401f81c63a2a008c1391b9a33f46e980a31b76004401580ff1b820a9410e8c4b020604042d292e4802303fc6e081391b9a007c0128dc901f600440618e731c3237446e28e8b0532375c17f85851d4500466e481391b9a039c0088db901f63e5c37e877b0df203fc6e081c5099e0154050802b21be34740058dc3077e0a7c2c1821c81f703fc6e080111b72071409c8dcd099e028407d82f11b8a371c70c81cd197e36fc01c80650db60f3c802877b0b064dea0e6c22319aa375207fc0ff1b7a04e46e682131bae16340088db9014207340668cbe839b071426781bc81ff07346e281391b9a084c6eb858d01fe00446dc852d07760bfc17b8efe81ff04e46e680111b72039c14b829b1b86372417b80ff1f2d14b60518dbb02ce07348cd8dc4877704e46e682131bae16340088db9038a133c05081bc842707346e280111b72071409c8dcd099e028c6dd80a101ce0a74360821321be0eec17b8dbd1b92037c1ae816703b9084e0518dbb005a00ac036806f1b86084c6e743bb802237746dc41cd839a32fa190c5f322f50a3e2c681bc839b38640088db9038a04e46e684cf014636ec050802d005606f42c685891bae37540e6806d00de370c6e782a3042711a42f9825502da10420e6c0111b7202840e2814b1b8e04e46e684cf014636ec08080e721be0bdc3488dc9063a0aa4824835c837b1de481483be8147028c0e68dd7002236e400f8025053a1b0477381cd1bae00446dc81bd00d604e46e680550142112c23484650de6373c6e98dd10ef6084a051c1cd1bae00446dc81bd00d604e46e680550142371470c828f0de61dec051846908ca373c6e98dd104270dbc2678cdb0771028e6e28e19002236e40de80a100d6015414786f30f8e1bac87c82131b820c8417b8dc90146374c1dd8dc3042637040f681391b9a00446dc84cf037a0284016852d09ea13dc6e784110bb645ba1ddc1391b9a00446dc81cd1bae37146e984cf1c3206f4050806b00aa0a3c37987c7005a14b427a84f71b9e17cc20843218272373467e8dc51c321ab2051ce19039a375c1098dc1002236e40de81391b9a0284073802d017e0aa41518dc91b860bdc19080a30d5a059422a84f51b9e189420841cd842637040088db9037a04e46e680a10b1a11740e683bb1b8a386436182f70b2e37221ddc1cd027237341098dc1002236e414b829b1b8637240f682f71276374a0e6c1391b9a084c6e0858d002236e4073801f004a0eec0618e7305fe03046e882f708c237246e98dcf229207321ddc0111b72084c6e081391b9a11740de80a100d6015437890cd0b1a4c346df42ff827237340088db901ce007c01280c31ce603046e884611ba621446e742138056084c17f8e191b8a0ea614c821c85ff0a3c0088db9037a01ac09c8dcd01420bfc6eb83a9054a372435682f11b8e088c6ea8cbf0b0a44821d4c21324390bfe109802b054e0872147c13919fa3732109c159002236e409c828f0426088c1d4428f8776374417f82a5002236e400f802508ca0a3a1ddc15905fe0a9430c8583002236e40de806b0272373402a80a1089e0eec3798dd70ef616746ea83d70ddb38246e946198272004470c86c11b8a088410942ff85fe375430c8e191ab518666e482ff1baa16746eb86190d87) (q (ReplayFast.packedGroup 6 0x375431e83e306c6019207fccbf0006030c05a80651a0e03fa099cee51b8903fe6e683e303a9028e299852a808f36f4010c2ff197d000e00180ff01e1000e0518dd10266000c6e6805f0042011c6e08285197e386400881bd1b8607346e5803b07be054c80286d300de002486c8dcf041a119c93986c31b9107360018dcd06ea06f46e18075014637440018dcd00be00840e683c924e603041e38dc905462a7a0e6c1330006373401080471b8238642338dcf00de07341e585830fbd073601080471b820a1470c8cbf00a604cc0018dcd08ce373c03786f30eda028c6e8846b1bae18dc8618257017e06f46e18c4b0c2e176c26a84d9240506f60518dd10266000c6e68021008e37041428cbf1c32014c0368ccd253a43d42c187c521fa054c6e58375249e46dc6e78dd70bba18dc30b415380760f7c67440a3839a000c6e6846300be011c6e081f1037a49cc6e180a30f061ca407d90c68147000c6e684630146160c1e4836902a6373c6eb805f03e206f49398dc30bba04cc8a083f28147054c6e78dd700063734231805f03e206f49398dc30bba011c6e081ed02660084142801121de1c9c87c878104760c7c245841307ea13d40ae80a283e3054c6e7806f00063734231813300be00840238dc1050a38641088ccd03e210c2108ccbf000637342c18f4509b636e40a384de83e304cc01080471b820a1470c80110d86206a0dec77f1b91054e0018dcd249e160c02380031b9a00840a98dc9026637041428e192116132c10a82d482a7000c6e6837d08c604cc02f8021008e370470c92731b8641bc92785831766136c078413381fe36e42258cbf1ba6114472e8dd081ff1b04001c0111a923b6400140fb802204cc6a440f19db236e2001c01101e2463c67e80031ba200840238dc1050a386414780fa81e3000c6e880f101f707346eb40f18042011c6e08db9050a386422e87e3051d000e1d68021008e37041428cbf1c32217c29083d9089e375c23c858301e2370c03a82a30182016c6dc8ed90776014c87a90050dd21ca40018137041903c60238dc1197e008442f8dd7075a14840788dc9055203ec76c8db9233e01cc50240fb808e37040f6806d089e32fc1ec8021050a3864029801121ea1ba439484cb041a04dc67f40f1808e37040f6806d089e32fc1ec8021050a386402980110efe43d437487290996083417b8cfe808f00841558cbf008e0a9c6eb80ff1ba203c415b8dcc81e303fc6e88047054a372414f8dc3050202fc0108cbf01f640046e5803b07be03c207dc047054e375c01080ff1ba20a946e4829f1b860a0470c8cbf1baa0f8c6df806d00a600e412c81eb00ca1b4c36c91010e9208e488680fb05660d5430887ca81ff011c14f8dc3054e375c0108e19197e03fc6ea86311b7e43ec07d85db0bba1d1c6e790fd0fe2479c6e540ff808e0a7c6e182a51b920a9c6eb802101fe37342d0924f02a6373a07fc047053e370c03682a51b920a9c6eb82810042386465f805308ba03fc0de8dcf0fe2176c3bf86f11b7e445c11c41bd808e0a946e4829f1b860a9c6eb802102a7386415585dd0446371c1af873081ff011c1528dc9053e370c1408021197e372c01d83d501e3386465f822300ca371c6df86d906be09649d44047808e029e6e88cbf002243a415a404780ba008415580f11baa004c06080470b5637343a181f10439011e65f8dd50042386400880471b9a16b423383c51bae374c6e78219027a029c2cb40478b06112c65f83e3004218f43a18dd708d2374c6e786d721e61e6467088090a5e011a078c0f11b9a00841558cbf056e35446eb40fb850614c2078ccbf0022088c0788dc6814f07146dc40219b8a029c0108dd5044a16146e340f1829614b2053c0211baa3a2405380fb197e03c40668e5481e3029c0e68dd70526373422e80fb01e2004424685411ba636f40dd8d450379029e07d8dcd197e374473983d901fe370c03a9139014e370207fc0ff1b9e37346e880211baa3a240788cbf21e21b5a07fcdcd1ba2113c65f83d91ce603ec0788077227237040538b851b85029e07880211baa32fc89a805b044a36e46e38dbf05e6029a07dcdcd01e200846ea8cbf044236fc6e0803901f6375c986872f21b21dec36981391ba211846e98dcf0ffe4a6407f8db882730f6467440fb997e00e400881cd1ba2374c6a2830281e300846ea8cbf002203ec6e082251b8e36fc01c80f1027237342c68dd7039a469c6e883d919d2374c369877121b238146e4815308d2373c6a28ffc82a716346eb829d0b06312c31585db0c0645cc35082671b8504e607880211baa160c09c8dd108c6208c83a8f45091a493c22384e7112104e665f80211baa36fc01c82251b8e160c0a9844b08ce11ac6e78dd70422372c1ba83cb09b604e216ac4db1b71084623683df124211f41b68ce90c1e1b4c3b783f282a732fc0108dd51b7e00e407d8dc1044a371c2c190731b960f7c67486d321b238146e4829b02a503c634f869b197e00846ea8dbf007208946e380fb1b82116405f844b0422374473982bd04ae09f411885851b9a16342c7858b07b2375c67482991ba611a436986d51b9e1dc43b7871d00de0dbc7fe882b0d76133426782d50dea19343f480f1212a13dc1fb4585997e1ab409c452d8eea36e222ccd051ba239cc34f869b197e36fc01c80fb1b82) (ReplayFast.packedGroup 6 0x40f47fb85dd20690bce1798f1e937b296c51b8a270c5e26f2563c69b0bf52a2603f8dea906b20d40014a8795122a3c2dd8a86958b15644c74ac186920bb255fc06d050643d255cc0e30919111633081d485670e445db82b2813f111404f843e953f125c0ad85a694d316fc2a38e0694570d344f886b71449282e23e85b6940b35845af49d3a2121d4c38b81d1218926d635b8b3293471ad45be4819903244224cfc68306ea4a1c1e447259052439439249958c3a478a4c8cf4d1c1e05ec6fe498b802e44aa4bcc9ef02162aba4b8c025024525ae0e88a08830733ac8568182927707cc168823492671adc59b492da6624302482d27b156123e61a2887a917b282c086810b158d224608281a491030d4c726487b8d060f12434ce851e023bba146c291051a3f12431d2eb0a01217e96f91d924a1195632d86550cc2390a42ec0fd027914ae295850690a304040ba484788ee11cc5e9482b817e02e476b835c904f03848ab46fd8b461bf202bc29100ad208e22d8e0890430f5c47c481b819242da403c06d1e811ffe4388edc8453159411447e388aa4db23efc3e31a051c2e328870a8f93113c73041b5869206d23e2c0e3234d1e1628c8ab887f3142c1fc4783806a465a3bfc50d242d1de60c5835e8ee717fc8d0476d80d237ba3a3c5d71ee91d0e06e9236865f0cbc4404733868e2c4a398c1db10411cb614188688e570c5c4b546538a22194a1bfc37506fe1322394d08b02c21112391c0d923e10f9e06c83e68e3b0cdc059817712f203d44ca470fa6ca4072385c6570cbe0bfa37fc11d022e069237cc30d06a61be237ec0890df7182497e46f9858a42fa378c6f112591bd630492128de33cfc3d146ed8a8e16fc2c846e98722124c08692d4862b1844828833a830704440c1430f87420e9c025908486170c2c5578add061e2a5a185c30b15ee0c54591430b860e0c2c5cd46e38ab2157412a46c384fe09d41a2917a8d831314266407980f2262c6ef46bb8aa235ca356c137060119360e9862f826e0c0a30dc24b03f504a602684c5213e04a230bcf7b1dfa051c6ac4611854a08722d5c15b03a20d4c86292091c99169e1f78abf0bbd168e30092fc879f17fc1e745978946489a2b6c2010f9e1d34858856c87eb113420b83f487630ec45d4838d1799163e085810f13c9161e2a386750c99161634085318c4e1a92296c5bd248914ae28081748a43366c20b8d9889bf4b2479144cd809a25fc1d3407980f2262c778825f1e1100fe01a803f0082352a23ed1c7078d11e600d802b0249119e05981dc88b300ac0178f0d199e0e9a225c11b022a0692218c905021a042c56043f78d021aa21e2d1610d510dce1ea8372877706bc02481ac86e7451c7fe41e3815e078a1b6d21903d90d8e1a4899a86bf03d40b8435580920252181c10b0612055437f92b685ff471c1e5420d8d361a7c106924305d50be62fd827d08d24c0a129c60305790046008837304a6172c2e28c1e84a70dcc613856506e622f2089c02f049a094c151811285ef48642be42d58c0609141a2827c856f046c05342b58afa160432f869d05d50ace1c8856a85570e6c022429f86920baa149c60904ea09fc34f834512be1112147c02d003a048a145c28b021a043c4eb428b9412042c562426d80ee01741538bc4808f011c7188e1304b238a20a8ca2502162b720a2c1451cae3c640a88d0e828b0514679814b1d5905160a281431b19099e3339348847715642a985d884271824245421185163332106c397073e131c4cd41f18cd6330a0f6c6070afd07561a5920e839b00c42b0824b0379070e09080a6837b10048d241b582420baa0b1c0dd012504ce1a38669239103fe304899081f7181c69740f188a2071c3e540ab85520302002c4510196105c27b81630e1e1c2c39686e307e200140414047808e3fb412e8fb6808f097c12d8fb2804303548da401185f2209c1ac8bc6801b0f6c76040078c02478a001c2131b7232fc74680070006037c6e282831b860a246eb82851b8202ac1098db9197e00346e680110da61f8c69340118006037c6e2800d1b9a341c6df400d800e0a0c6e182891bae0a1482c8dc0800f000c0038d19008d001e0088dc1000e084c6dc8003018602cc65f80530296051c6e38dbd0b46037c6df835d1b8a00346e980a7063a008411191711b9a375468384cf0c7a1b4c6938e7e814f0b1c8244021802237040068003042636e465f81471b7a037c6e2814b1b8e36fc2d180c300a60c7411191711baa416431e8e7e802336fc0f480210da6436410680070006030c65f805301f600443e540219b7e32fc01c8007042636e400180c3016a312c032814b028e371c6de85a302a604e41f18dcb1b9a37548f9837509aa45dc406401180da01ac6638dc2801b084c0784007842636e40018cbf0266000c0618cbf00a6084c6dc8dc90386001c87a87290df21f2c36980b50042372c0088dc105ee206c0da8057014e160c030800d02724bc46e684cb22e9004665f8d67042636e46e481c3197e014c00180c3000e1f2c36980211b9600446a68dbd0b4603fc6df4007800e36fa010c003197e00440a985a30569001e0378dcf000e084c6dc8dc9000600846de81bd1b820bdc136872b21b2424c36992f11a0e132c66841bd800637240108dbd0b4632fc00082131b72030c0a58dc70446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348605a81dc99af119422044198832335c20b84151c65335e808841b1c69148629093a1082a106c66b44199c6e408c20c90129a3b36a4213877e8a631a0c2984d0382ee06c2674c11f15310b6e66182db09d2333e5a08aac999b18743774bbd869a2ef260fd29108f9282e32e86611415300e5a187d9018203748f0427384e608aa5f7c47905d52f4e059848a979b036c04c462f83a218ba007c00f19d12f0e0078c1e9763003c6664ba1801e2f4a5a2c00f1799224600788909057003c41546ff801e1bfa413c00f104d0d8e007836286db003c1b64459801e11625a1c00f25d1069600781a4959b003c566444b801e112a106c00f04192cfe00790e2803f003c00f40ab801e02aa59cc00f2431250e007894295ff003c6014a8d801e402249ec00f1279291e0078a8c945f003c51749a5801e26924f1c00f15fd266e007899a935b003c76b433f801e0cfa4a9c00f1bb523a60078cce83bf003c0ef48df801e49ca468c00f12a5205e007881690eb003c8fb47d9801e4842060c00f018100c600780308c8b003c82a462d9d663ae42678e5087631f943ec42db935a0ec45a48b4107622d245a18cc31a062e8454e887517422a744f1811116861994681862d0a2a139c37a8b3d148e4c6410087a30f4e1f4c3aa82dd05b60c14324902b269518b65d08127153a278c0888b431a060e8459c839111be1e8c3e9856b168a19145a388e90c3a291c75e862d26411916007839111a219ec32286390c761a9475b801f1d4121d65a486650a2e343c59c839109ce2cf498c87a30f4e1f4c3aa856b168a161443a9061148e3ee457248758cca145c6878b39168e2eac43a8b3e9743429c68148dfa082278a1d8c3b111bd2b4e98c8313278d0ec61d886b7198627d40e8810d09ce2eb492987a70e062bec18690b887630ec446fc6b717dd1cee2af8f988763340c66186650a2e139c5698d0f07421adc1d888df15662e84830873a9743199428b8d0f17422f0c5d58d1d1761237e2738bad15f604fc46f4d1d8f263bdc43a4d1b9e6e1a4478b4d198c1207c268bc8f51c71343e37a85a30451200653188010a0934263ce82c50d91217e341885e9a0f48543524d05a1c2396a681ccc31a0321dc6a0835c99ff497c35447fd8ffa3c9a67ec50b0e6533ee3ac90be99a70c447934beb8ab22faa660c35114750c960ad82c5064a1d8c3d084b297df1ae45da4b418d6a2d0229cc04b0a712ef6304809104f92eee1f783aa97570fbc1c883b30f461fa47be8930974b05740af90d496831adc5a04b518056411a569c6b717752ab65da86b91691297e569935e94771a0474149b197621adc59f49ad97521adc59d49378d5e2ea2497d03b206a247627b8f6a921b026c96980490991241e96983ce91fb2ab48d7486d868e4cca39dcbad14be2eec5d08afb1982194e95289ac8bdf080443644018a1e10040de91190a0912b65d584ad177909260078bcd049200c21d2c50b0cba195c28085ef0d4907363c986530bda1cea0b6c00f074a29940b681cc91eb003c82548e98c3a3eba471c35b0c4a1a9a399c4ef0d0649448ed92de85ef003c17b438384821474048873306f20e0c8eb4733801e0d1c3998031066e2d42469c00f0e7648941208bcc919b187497248b98c0a420a45bc18b03b922ce19b8172915f003c08d8a3a9157038c89c45218a42334a454c54b125d008e01182ea914b047c0ea8661237d221e30185f6910719a4378c5130d41159e1ea8fa082970e3c2a386f0817b143491e405f80be077202ec4f50811008e33084c8802b181c903400f802a0c14007805d0046159c18d88a91e060b044438907198a1ae448684e711c502c61a680910c1209fa02fc34d0c0e260a00ac05d0d6600544d8405b926e361a011c6b300b900569a585d70baa220c45288a91172008c27384e9115e0ed400a4023915202f4058848d11664ca200ac8a9116e017c02d8023002a0e9c455838f1b2e052c79048a591060c3402e488789d2221a441c05d0d6e247202ec05d110622945d24149926e34240a48d348177196c354405d97de02ec058805d044e0af45608cfb11fa1d1c05880bb057a23343048cfc919b23a44668ba511ea02f4058805f00b6008c00a88d309160e941c68473258619b267ec0b101760af41a48a37272533ee35788f485e3151c15942ef85e20bbc78342f385e63f7a2b5c5470b7615aa674c661179a092c1a04cdb893a415a66cc6630672446a66ac4690d490dc61b88db31e164112410c5f50bf60a8c88d4655854219521b8c3711042369a5dfc605073214645df4cd182063c42612c4170c7d2ee65dc817f02fa3a025dcc00302f63832597cb370b922cba4c9cbb9184a264c6154ccd80e60302663c07f0005330e6618b490d5e2d2a661c6b3178f1adc5e3485580d201bc6fc40a18a66028239bc73710a932fe5c786b7184d117622e83bc86770d1419d4c4b80da01a40378e24983f41542644bdb97b63cac22b8f2e97b7116c22a8f3497b3125c5ae4bd38cc62f3625584a900612f2e5918b9b06a62cda5e2c1d11c892ece35986af16ad224632e889089bf4b2426f8de708363cca5d1c4530c6e12025cfc9190afd2e160598b5f86ba1aaa599c345048a44ca589c4691e252c0e035911e8143113406a80a122b5226619a889894b72e7c5e5838f17b528de334916a944f) (ReplayFast.packedGroup 6 0x261c4f7857121d635f425984651a4236a45be4adb969a0fbc5ae4a198d661714339872b0d1620443a683110d5e2abc4bc92b686231acc084831102aa1a0c7158517235243ac6be8465078a150c398908e86231cac2e2867311ce20443cf874d0212286435e831121821abc0878aae86230c445524a19821238ac271924693d71a1c4c0c8d7130d239e669868a902b376c084464787aa364218cc46710e90c46160898082131714084866f0d660c6457a88e717222dbc188868b102a203c3ee87570f522d1c1da864b09a60d4432392c10b210c6635783190d5e1acc57b85c5021219bc345880f0f521d5c40a87dd0d5e1acc3438cc317262dc41da854b0b222b6c3254581a0a2089a2abce21109e155c363436d93de076450c41ed83b2279a0dac34925b20db40f6865f03690d8e29b860717ae387c2c0839f06c5265e4f581d1132e2e021c0ce050701356e72f870291a74b2c4694d0f8a3a343a5d1c0d71745267e4cf874088b3009c22c40a388a2028a1c2c65d070923a62aa88e8934b269445244bf8cb6356a07cc4bf01f138ce18492b89c0b1a0c94345558aaa381242ac06b10a9195619986548f0b127c3c24a67833e130c09345fd850a473217cc2f90bed0cbe19c832e86e700ec1b94459803611620dcc0d3037100860dd8020814706ec051421585220852002c1c100090e161c285fc942f180c94548bf8a6e08321b6c53706d922a633a88a882131acc3578af702aa1cac2e286b31c9e1a2c408874d101e1abc2c18aaf0582332416c88bf11ee04245b8456d8d661abc5c6856d1141042602187570582299c08449eb93d6076450b4d678d5e359a505c5d31e71269643889a490e7196450548138c12022c4394635843207ea0aac81302aa38c40538051024219ac163834925b2069431a86810cc5386613f827d05720952409c15501f6204a709c12d040537563438dbda0ba261a6adc6611baa298a409c2db0b8a1abc4094cd18d0233425eccbd909dd334e357831897b30d748d441558d0205542e993970c0a15442be866b1c620b1c0538b978cc60dec25f8c128ce3278c2a1431986220c620aac6af17b2334c33881550452356a0aac6af17b2334c2c186b30ae22e3457b8b9716e227bc18881548ce319c42e28d5b0ae21acc57b8b9716e22ca4188854909260b149cd4cd38d020f140288343058e029c96c8121034a398a668c1a51b792f6635785c505b6376c409ca030ae21acc5c68af725ba334a18cc31915ed156e2ad8f988d7f138c4c3464b826e192c85f454f97b22d6a24cc69b0cc625dc668420f8432384a084c1090eae04dc85f830103d20a4410787270d7e153c24c86c890071d6424b88028e071614972862916850ebe5c685bd17250846016840a82ab1a040869253026e204c3d1879d0f4e0ebc22d87e90eae1c0c97286a902aa18341a881bb039e425410882fa9c2709040fd46358c6a1912706c60d25c935f68d4920d21d519c6338867316152fbe1608ae08c6b09045f7423d8c6a08f406048639a4236a2337c66f10c52fbe10c931296130d2c8e282ed023628ba49bc2c917dd222e2d6822a90c719c43398b088b9b142c2e645e3822230ba2e2c5c51c31173632b88628b8b17142e68d7d0bc63862344c609146d178e7188e2b0b9a24dc34385b91c1a15446ba84e31c26222c3598689172e2d5c5b886810b0a178c7198137081a2df418e83ef027e3c5a719c347058e398a709c5b9126e38346ba8e2b1c62138c2a885cd0d0e222c3598689172e2d5c5b886810b0a04dc7098b7d081a0fbc71982c70686398a719c31d12f23c5c70e8eaa9c27144c7094e318d020f12709c8010956375644c86a89aeb15446ea484b872e0b246b0470d8e1a212c6cb83dd1b45294e5298d8d07b6407249bcd7501f6384c49b8e130b9a15c2709ce131c3138be3338e298c0a4172709c5b91aea384c2e686671e724e5c302909f0d6622843408e29078a0b1c15b91c09c532d5c96989ef00fe27bc0868003009a0492709ce131c331a1c6614e138d0e17341858e130b9a359a709c5cd1aea16e43598af705823ce41c48fba8a57142c2954e0d8b9617346ad46bd8d7a21ea431c65d10c61a92705c34d04cd382605a82bc9c0f1acc5944e05872a3f026fcc68709dd358e3578d629bdf226c8a88de18c4610226efc977024937762a8932306ea37da6edc4e31c55375e28692de9bab0e647e04dd3968a140207cc0f916293746303827e9b9f004c2dc857d056a155e2aa85571ac13736690854286c735841b14dcb87b60f5c6794dc9a15625da6e3c50b0d41371624d84e09b873f8c2fc4dc1817a42bc1014dbf893a1434283c52b01ea141a6dec6450cc536ee02581b29b73022468144ab8cd2127433144a9895212ac205816f0a0935860908d609b2b3c640a38d8c9aff118c23e4d7d8d662e4a6bacd5d0b960b6a6b9c0f502e935ae3598b709acf1acc557431786320c5c5574d638d6627ba6b0c119006135763578d5b8d662e32313c6290c4e0302078c28701e12b362528acc9aa303d40924d19892a15d488446218a2a346230fc61f0c4203024c4c2c5046626226a7c1d1060520368e3880c978742945e14d4d858214b24c4c3ef092e056c4c484fc8f671ecc27e4d4b8c0228da6a4c28f140d351608282ab0061350e21282e30089349e15c82bb0181)) (q (ReplayFast.packedGroup 6 0x13bc40a839f1c0e2b1c1188e391d0f4f2c73fc8110ec31d844f7c6af0d6627443fe8b7d13de0b148594e39893a13c40b78a629c0f08f40848687079e123c5c58225120e13bc1cb83890056381c6f790a3049a18943554e078b720c149e588110f1600ac3bf83e91c0e11b435786b3083a2d5a703ce990d0e13c46d48467049a1abc45086b313a201e409b8b70929f20d4743437b86f6253a5c5c23d02120f3c9478b8b102a13141744dc19d7210225c5c23d02120f3c786909f0eee0ba402689699d16291c452c24d0c4a17aa3bbc65b078917061c5838f13f51126224822e83b3076477a45718bb208b2290c88f0eed08f611e8571211d0e1e28984c51b9a0e1a11ece2b021215c433585210696145c77f86a112d217041a5811f114a21c417390a90479170666985c092d3145c72f8169161200bc00e8248928f10046e0452199a6042446685208ffb1abc70345219c56042429084e3128e10044b445218b8214846ae45c182121ff46ae43af875e171c2e08b8a9653126c33582e10232048478345719c5615c40848f091c722ca46ae4e39858e0d0c028866b0d02156471c8e7f0cc52ca659483050d661abc5ab8b93075e1f3e9e588110f9e29a416d4f098ae22ca41828947078a196c0ea494789c637044a38d5c9b83144c24e8503025a37024a3c109119a251a783c8f513392ca659481090d0e19ac781c3431e033bfc4c34b299c5604243008571060a138c9c78401000e25a66ae89478d66251c3578b28928f19bc3578af716fa2e4c1d78b71058a125c2a3939a800f1804340861d000e422c5f5457182121a1c4a38d5d060a15c408487fd8d5e280c35987fd119a0eba2b8c3050a4110061d2922708021e1a290c6af0212176c2b886b312d216e42de83af25da1a042904969a796204496e82da928f029c6ae89470cd60d0c4c38eff060a3c04028811b022a23d4163866b0d02187477691c712d2088c2d84947928e029a76ac50b1daa09224a3c987128e142c4668732928f35743358987024a0c1416389470cd60d0c77f8f018d663c024a3c6810c3a156487589469e031abc50183af0ff93bfe300905c801f3d940b5800f0cc53bd60e889c294a301fc5284ef1a1fe33da777cb4703f20d7a6c0d24f0efd0d7e1af8d808eef23d425545678eee449c1ef856697f73bd45fd4ac78aa607ec74549218aba083a165c2cb047a102456345218ab249bc20f85b289bf2484290814309bd3bb602888af1c73156471c4ee7a49e459c2fa4ee58c0649fa76dc0e3235a3dc415e4ed99a4e08aa76bc07902861d7271cc2190c35187e028855901da38e415d861e9d3f0e347504d0d86e2263c2774c01966e28945918bfd064a30525f9cbf3181e2cd450f8c01171d109e6a384270a01340e7918f2b07aa3432434c8691d3e33da11ec34b047a012c6814eb3978e2d2a6e6cf451b9a0f3240ac39f10293a668ed82029b4b384c7c64d858ba6123a224cd85057a038c224455f9b82308a1ffcaf914ae3a645b9423d85963acc0bb8f1081cb0b1c028833d047a064c0c580e48227157c08983fe912f225c1f1934d1b49398e731822e97bb4a0413b4bcf979e2f745f943a9845e0ea41164bdd87160e3c5ee4bcf871a0e3c5e74ed58a162a025eacb23026e301a598c5d9045d11c61c7847093fb2cc44fe484b90960b92598cb3116022f542d58b589c1302fc7044eb3858e28bc0898eb29d7b0f248db924f017e370a6ecc07f02b6376275cc6230d551ba63748a8e9d6b1a0c8d14eb38cbe0ffc517452b880e14aa374cbe317fa289461386e9180d30864988c210bbd0ffe1ff91a485e32f8c6138c2905e22ff2608c39117f92fde60890c117ed39f673e83709d1b269c3bf4e7d898a35526d7c4f71b5d399e7d383d91f4921a6434814d028e396a689ce8d1a2537d687584651af92b36433935907aa37d40018e7d02fa399a49fc93f159a00c2755d3551d6e0f547604ea388b611446d1492787be0f6480149219242249c75a4e7d9cf60f5473e4bd7805a0e9a106c20d17ad3a867ce8d9f028e3ca274fcf011a25027e05a809e9d3304dc03c4e8d9e760f7c7944e7f8cc2127c6b082ea9cc716741134ce79cfe3562336c66d1cc6339c68540c59ade40140628e369d170f3c52391509cff3f3c1ec8fd2836f36740db8da485470a8c12645f98bee17e403b88f49bbf01346ef4d7b809a0e9a092c02d003a0492176d19505d935e61b882da8e1b35e41e88d7a86e31c341b84e6387be0f547964a5394a639fa387c70f1cc64df46c64e898732121a2fec1e90bfa48ea741c605146d39fe6c8902707b2408273ccfe722e139ce2858800976f0e3c5db92e29cc74d6c1e88d869cc32edc2b54e5d821a39562dd82f09bc719f418d8de29ca300b40b74e4d854e1a9a721c5510ba63f0271fc07500e209f271acb6716922d5c86e8b7c9bb7497c35546558cb645ec32a86a69b931a7c34e8e3e97af2b64011839f13352e4625f86628a9f21f42a748bf917e14dc0da829f15b20e7c5174b6f859a09045a3c35f06812bd61c88bba949f074c5274a198b521382473c1d106d9213e30388d68ffb2d9c3fe8b56902b0e5c51746c7827a053a259c11d022e2ce2188c6c71c42047408b884f1671042608489d082ab372409241098d6620542e2867311ce20443cf8a1902aa0c4408486870d5e) (ReplayFast.packedGroup 6 0x1bc4289860b0aee008a03cc0a7001e0c6c11e82df130e088c03c81fb90f613ba03cc69f00f20f1405e907b0efe0e5c4028a0710c501e62ec84e30d3e37242b98ad9073e01e40b9813f0942041203cd2d3027a05d403c81fb006212242c0407982ea04f496990c90b01003e18d800f069201e4301866b130101e603c8225001e0d241948ee5048625a2106c107022b25ec4254079801e0d241758079097e0c6c08a831b09e5045645f85d880f308940078115063601e4076823d10410456335800f0692180c37880e58636261a03cc00f044a3b9411f80ed063622fc5ec400f8cd601e4072840305c20834028823b056e045447a800e92d32b1c1e789691aa908ee11d8ac692fb251c4c3423b880601e433585ff04761a82201c079014e0bc63bb82ea81cb083416382f1056e0754072897d06360b1c0ea823d13de029a072c23d063616e410680a7020e0b1c17881d5044a01e40288223056e045447a861b115e27ac02882b7014e045447a866b079e17fc1bb88d7080617ac24380e485e3083405381070b720c6c11e8a83024a2e2c178810712f52e2e60983ce950708341638079014e2d1c12580511ac22a0c563c31b0bb12a0e1cb83ce94ff041c4f5420d841a0c6c03c87610bb20c6c33585ff1715269628b89868ec326942ec420d8ec20c6c10685d89097289459b884b1735208645286b713e220845c748a597963002106c0790cd60f3c2a9820d05c22e5a106c3cf251e0c6c335820d09de2a0c8754761863608f403c85b90cb60bac0838761024201341e789ea87ff1adc1ff476180f2196c175831b047a088c3b0811f022a22944f7c1070b7227ae178897b8d6e232e5c78b9516b239545b448a5879e2b1c6098f0d06ee2292460c8531196230448085ab12f51d8618d87610bfe17624d5ca57148a29044e385ab14fd212e59185ab18291d8603c865b05d60c6c33586a10bb208ee1e784c71aa901e6111831b047a0d0c1a582e300f202bc8d9848910a6232c46081dd1c0101e603c8343078901e603c834b06861a7418d869f003208ec32c816f0a0508ee3b086a504761cea410cb9516b239745b447618cae1cec3b085f68e77007400d86250c46093420485fa80f301e416f831b0e76208411d84aa90430b7c18d89aa8e7701e4352834300f20c6c16f869d0cd6188c425813f0e7610244f5823b104127ae253813a9097188c1a1834b02e60b8c16f869d0cd6212c39d840913d617ec32e810511e927ae425862506360d0c03c82df0cd6446c24d89ab8bb225f633591c1079d212e3128343069605cc04d8223063608f41ae85808beb1a7c6ed850280f30d2c04d86830cae1964171834b06861a7c34e8223044a0c6c11e907b09de2b6427885f514c6140474c80791bb617da03cc68308fe0ffc03c86b7151d01e603c86b717a917d66f785f50ec3497435545f58d061894351824d005604f40ba8580853f0a7c5ac45818b022a3c35b8a568b0325f414f86b7144a30545ea8dd9166d0a7e4f88af916562dfc03f8df2847b0424466866b047a042430183491baa08f4084860306920a7c33589ea853f1a1c4c3823d0212180c1a4829f05ca12fc560858105760d5413e82310592423c1d485b919a63a1a2c0c29f047a04242c08ee4853f08f433581090c060d244f5829e8807100c31185f4853f08f4084884b053e10ae50b804905a90a7e715823d0cd6042430183491b8e212c182829f0ec210ac15d835504fa08c41d78e868ec308f433581090c060d246e383050b7208949e58ee5102208c43b0485b8de2261a425c23d06920bac053829f1c56197c18281090d0e12fc425823100223a1a425c60317ba17ec2fb801d1bc10ebe35983ae8cdf2ebc73a8d3102863b7a215c23d021226ac772429f847a0424301885b06920f3c247829f072a0e745178d33044a374421d826685db1abc4f7922b0a550a7e11e8109079e0d2414f842b009a180c42d884b0d0e19ac4c082ec885708f4084848f079e180c42d8349044a3744772824312d235540d3c1a704cd0a7e11e8109091e180c1e7885b069219ac560829f060a08946e88ee5009608c411f8a2f13d610aa295c6b31c6910ae45f909f014e0d748d4829f0cc2029c084848f0b721a1c215852b130d10ae3378e7f0d150b2e2ab84ee847b08f43358109251e0f3c2ff848f0aa60b2c1ca839d145e377c1a1908f014e088c30d803101ea25dc19e86a3085617d26efc23d05963b0c6ef4e07807204e26f9c15b1be5377e11e8109251e0f3c1658395073a28bc2ab85530d0e19ac70382e91bbe3ae634184ee9c0f08f4084928f079e0b2c1ca839d145e123c2a9866b060a088c703899d094e2b1c1188109047a165c71cc48f0b723a1a703c23d0596155c6fc42cb847a04242a9848f0bfe0f3c947866b05960d0c163908f014e0894111804d0c3625a484f8d552382291c46b85eb090e188c072c6a301c925a61cb8d60859708f408485530bfe0f3c94786870cd60b2c4b490eb15060d2c5c5c8d709e52a0e78685530c4a188c126915115064c044ce84bf09e525a633588151dc50b2e11e8109079e2e2c4d28f0d213e0b2c08d896885970f3c4d28f0d0bfe0d2c2a9928f05d6196c16585f721461a9a165c66b06960bac32d866110420ddc190862326660b2a5c5c23d0212123c5c58223060a16e41e7928f0d0e))) (q (q (ReplayFast.packedGroup 6 0x5d633d866282db2f3c256402390f6008a072cc1117c5026604c86b70d72305a04ccb810d6a2e32011cd010132008c70984ee813334044c3800f004612fc17440238046340427840239a0208f40728099041a08f40728023001e2b040b688a481cb003c274809901ca01fc69940e589d208f401180e482db1adc0b6411580fe0ba204cc0990e8e13ba072c16d0d6e05d204cc00f01321ddc11e8747020e2304090811916720b9434e84c50afd0266007877705d102566f7837722a1008e3bb802280ff0b242ec83a88047340403f800f01ca008c11e81070132003c699809481cb0f3c6aa82e880ff039403f802302320484290867b12f903960728023024a08f40838b8b1a020452072c0230242046433580e50cf612f4331883111e9039611e8023020e230403f800f05ca046409088f5001e17641d4869d005e0394828822c81cb17e46f085fa80ff008c26283ce80470ba4007c31b004608ec0d3800f0e7a100c279400f834e03941a482c7014e444c11d80230d0619ac00784a300fe13844ce8e8d238e24dc2b1400f8636261c00780e5034e029c1a482c700a22dbc18a81b5222608ec0118683063619ac2718d7d1bea38142a18d5509c21a6c32e90771a1a0b6a108c4bf130d03960d382c70046084433584a3133a17340724211834e0b1c1a180230cd6084411d829f05bf3bbc7718248853f100c044424988f20d7a11dc23d0636003c01181a700a20844594848f002229fa108c0a7034f21ec011c023034e047c14f41f196e6494c5b441c3a67e4cba0d3c0a700460d2c17840238636008c4c3407f85c2003c335860723f20d8c83b86571aad008e03f821105c2008c1a4800f063619ac6e38603034e13bc28582671cbe1dfc10189a705b6070c6d48a0708c200bc69383150455069e33583491b8e180c285800f034e36a411d8937024a07c450386590a0d08ee6d28dbe80ff0c6c4c3831b09de084417080230692003c33586f100fe2dbc5a3831504d608aa03fc24905b60c6c008800f042208ec11e810705be38744fe807f071a131475042df88ce348415ac62b16bd092611e8023063608ec1088e1d05c2041c1a4800f060a181c29b8e1f23f20d8c83b89350cae0e2402681d503e235445ee81b5067a08c41a8824917c62e6c5ea8a25182a30ac0e883ef1dd1092612487590f560ad435b8af9172a2dcc33b864b026e162417d42b58d6e2be45ac8b7316fe2e6409b83ef1e6d09263cf87e517ee12dc5fd423b8422008c1a4800f063608f433589870856041c425848f0c061bc44bd42118046029c1a482eb001e0b2432d81f183aa08ac15c807883ab08743088e4c8387119c5468e7c836b34843bc833d102e08aa0d3c50b1a4212a44008501042205ba0b6ca5713e22be45ac8b7316562dfc4c48b988133232c5cd402380460a7a04ac6b7144a07443744023863619ac01182e302da0b7c01181210232003c04a8051034d025611e831b02da008c09081191c3a003c04c80951b9e384c0ba8c230d6e0ca204ac09517c62f545478a89144902560da8d73012906d644781a7898a0bda0b6c31b130e008c007848f0242046470e82e101320c6c11e851302da223c2e68947049213146e6824b0c36004416d821f197e011c73e8a6b0a823a7a0b6c66b00460b8c378800f091e048408c82e101320c6c11e816d00a22d1c47a824b0bda3584322838682db041c6b9884b012a01fc2dd86b7172901fe50f8b8f1636303c2d58b34804719ac01180e502da182c378834300fe08ec05e417598562f8c5918c07151e289460a8989166d05b6011807f017a223c24e89470efe070c203816c80ff008c18d8011001e026418d823d02ea2f8c5ea8a8f144a01fc09f8dea82eb003c04c8175014e08f418d82eb10a2025204ccbcd0132026c11580b3003608720bac23d0636003c1a18173012b1adc52b89f116b22dfc595815b00fe37f2011c00f056a029c04a865b0046205204ac00f056a0e7c1cb80a706360bac34e8d770af6197432b813f09e217340b981050062008e24486a8801f08f418d85b9012a008c170800f03aa29fa04ac023001e05d41718225034e3742007c31b0bb2003c0118175036a0b8c1128dd10092025405a8d7c836b0c6c277802302ea0c6c2ec8607036a131c0f843ff91921d620bac00f063605d41ff8987080746a46fa873125c10ffe1ff8175001e0c6c01182e105c624dc4c3887b1afa37d4431835e87ff05d418d86be82eb05d414fc31b09dd05d60118e1d001e0c6c11e811f02ea36042788eb30efe0fa424e8a6302b214348fe829f07fe295c4f88b99172a2d6421092d687ff47f435b829f97c630a45ea8c07151e289403f83b51bc905d6011831b001e0b8c33582df063613c401182e30cd61bc42bb800f00460b8c08f82e10cd608f418d82250446041c70e811923fa05d41af802f0796103c1948bc70d6e0a7a194ca5713e22be45cc8b5916e62dfc03f813707de379a14fcc2b17c630545ea83ef1a0505d60ba829f05bf182c42d429f89e2144c37885771b9a330c4d5884b07fe094486480b3017e119c14f848b055e19b42b38a7d028e1c3211dc55f0efd07ee37790c90d4d008e011834905d60b24053800f044a0c6c32a927f0c0e1762011c0a70636008c3b081fa80f30d7435440238636261c03c80a7001e0c6c43d84ef0cd6) (ReplayFast.packedGroup 6 0xb9e5238dd285cb1a948ee92e0856f1abc3598a030ffa2abc4bc88188497012415b41698cba12cc8df410592ee2e7a053c93f006219841e184e0812b013c0184051801e1cac4e88687130e04143338051069a213a028c109020a145c00786670d0e17fc94783cf00a2235c04a8347083e092c1cb831d014e17ac31186250fb2150c00f822680a317fc08286670aa60f3c94785db056a19cc345880f0eae20443a68179001e1a1c17282e705824adc664804311ae1ddc0b483c50cb20ba43bf92ef14c6014418e8a47032e063c2f9815503ce36a472c80e304120c040a08e031f021cb47c242e98bfe041433382e510f637e2173c00f1acd0b961a38dc685a30444321895d0d15090e367868a848304442ba8a3884232b240ad89ce820b04242ff8553079e08446978ee7072a0414489928f0cce090c168868311f2090401884a709c203f44ce42df868a091417c4243837a090c5a2922685a3084408483cf0d0e0e64277427f8d3e09fa108c109079e0414108829f942e012c16a42118422199c0848553053e0f3c786800f213e0b441718df8853f041408483cf012a091408483cf012a084411882ec8423042424785d3021204141088e2b093a154c94685ff079e4a3c3338dc70efe0144202847f053e349c13a429f8dee1c8c6d44211801e1a1c5e481050212154c9468a17079e0e5c6f782311c710416082800f02120f3c2ff928f0cce1a1c1088395073a26b41a78dbc8423003c3438bc9053e041415a8687279620443cf86af042214aa14fc109020a0f3c1cf928f072e26b43bb41058d0e261c007872b001e0424082829f0d0e0b2c717834f09de0ad49e588110f3e0c7c2a983cf073a0e547178389091e4a3c00786670d0626748d488e31286124407c832b13c6186c11086b3106e163c2588aa085971a1c18e429f82120f3c0828389001e0ad408485530cce1a1c357830b279620443cf829f133a128c295429f8d662dc48508b66849717fc1e785531e1a427c14f86250e76093474541058d0e261c33381090bfe1bc42a98ee305961a1c24783cf1c424b4c1cf8397251e003c15a84bb098a1cac18e813f279620443a681051bde3b5430d82210d5e092c55d8ed71069092e51889c5122a28fa082c24b0662041401842cb801e1a1c333834f021217fc42d42b797ba0d540598254856b16e424785c4853f226c2f5824d017e4c02124c08712dd091e2c985a91af1090612182f8847b2d440f9423b8d5e2e4a0dad28f02ab189431180c0826b08c4092c3e922a1046e08d89ff092e2802090c65f1121046e24a8493141904667bc8efb028e354a053d25d1b8101462fa889a801f003c6f1808f058e0144007866b0232156c090811b024a248445780a6824b19ac007808f058e04642ad80510242046c5848343014e0adc776844b115e022431a82472352161446b8731066e2d0c6f889e324990486335800f011e0b1c08c855b068604841a08e65026a43aa090c1190cd6023c16384a302aa003a08dc119024a444c4c3800f036a03ec335808f058e156c02889211ac208f430f8343168e08c487581210c1a188424882db02da046c4c98cbf0b9242544378bfc82372d1c1188cbf023626345aa41b5811e0b1c1a1866b001e233416f4155a3b604863408a1921d50466277866b001e023c02882c7024a048408c8cd1097a364a092c0a7011d047e36886f882372d645bf8bbb1731023e718800f801e0c6c8478d01001d008e53e89270e19003e01182c700a2003c33581b50d06023c28e811b056e02440588bbd014e252c69382410706444c537908c8237003c04781b50476008c16383430cd6049414f82e719d2046c08f41258cd6168a047c1b50d0608ec01182c70686003c33581250c12204c053911304920ad40aa808f009a09fc13e82b90d521a94468847f19ad0ad612486830936375c4ce8b6f0ac6471c6e242498b2e09145a34125847606d40118343001e19ac1658f01058e0d0c33580a7126e049415a824885c7128c4ce42cb8d7e06d6007866b036a0bf401181b5047608f41718229197d06d601181b50cd60d0c165800e836b13bc4c382e30cd6008c1a1800f0a3208ec05382db0bb206d424e8d81098a109c1b841b5814e003c28c82c7068601445a3835f20a2091c0da867085c719ac0078f03004508ee0118343001e085e7178986823f1a0c6fa8d7d05b617648c38e0506e1008e43d84ef001e008c1a5811f10e211143c282ab133507c609b83b51e29008e007866b00460d24165407f92662caa011c87b130e08f4007823b00fe008a08ad0210c8e405a03fc23b03e2045410b807f05c9085e2b885d9001e145434e84c50892085c1d442cb8c1236f215ac4a30ac626720f8c87b04760ad4007823d09da008e28a8733114a2fcc35b8af9172a2cac5b4887d004607c433b85471a110ad635f800f09e20b2c3358401093a1dfc1fc82b51a3a36a46a186f0856b119c15a42e1a35a1aaa165c23d04760b6c1658b8f15f22e545b98b2b16fe19dc2a38137076a0b148a542cb8d6e30a46038b37184e2c8c60a85470df219e41628802847708ec0078557047a13cc28a91a910be0d4460086b713e22be45958b69064a2dfa11dc2cb001d008e4f8810d16d1003e007908f004508366a0862a834f037c11340238046003c1a5877705c9008e007908f0045)) (q (ReplayFast.packedGroup 6 0x167e2498fd31faa11441d480c3016a01a42cf8efd00aa07143e586f30f2a1f1c23d84130836105c7e68fd120f213d429284cb23e5167e2498fd31faa11441d480c3016a02cc057859f1ef6357c6ac8fc9006a019443586db08361e6c7e68ba30c3f33847ec81571fad17e66ac803509263f4c22883a92451167e03484931fa63f54228859f099617e401080531ab1186e12f8faa8bf30ea42498fd3018602d43ca847b083647cc7e6459f9faa06ec03484931fa611441d480c30bf21f2c8c1879509ea11ec20984170b3d17e61d484db12150ea62498fd307523f5c1f18d588b3f41e47e843a98bf2124c05a859f0b360ea22cfc5f9016a186c7e690730b3e1a9230dc4931fa618461ef8d588bf3124c67344ad86ee2c4c2058fc50bb608e611c8faa8927038418a43bd9ab23dec30b814d1d22387426584db077a3f3a21dce1d1d210ea66ac8fd319ce0f7c8398fcc862b3dec6ac8617029a444c74842b998be1a8214cc6650df9085e92a92bb220d06ae07d82171c3e47e432b81ab068a0a6441781d5057208aa14cc4ad0bf106ae3338607042e472c8fc865f095a123c70f81ab01f6095c2b286a11c5e10cc21d827d1c32003c09381e1062a0ea418e849305160db47378e811ce2338c74283e30531124e35b812703c221dc4cf83370d6a2d0424989e8842f175c3088345042d184630886570789186635b8c068c2b242456e46119c42175c33389871c5217e647c84ee836b06d431541ab869a06aa09acceb0e9642d43af91fb026a48121a4c349172911160858e3303a61112092c231024a13f2212c425090e13a41d045f593be044458345c7898a2c522e2c1370d220f2e2e2874107963d14016813d1a25171609f86911e6116ee0f0808906b916ae2e485bf15ad16364c782fe89733b5c210c421129d127e00d912c85e716ec17983db07ae34ea179cfa107c634da177d00d05de0bca1f9c61507e50ef68c883bd203216347e642df860a4d2a14fc015001e0a7c35b830915c90a7e35b8a9c802b005466141f583ea44220dec6070aa61ce412283cf05be06f414f4015893e2d2400a8ba915f60c1c160867b0d72435c5da874b09ce1d5c24d83539fe642fa00acafb06a62cb416d84e909ca2ed424d864d13ea04cc00a85ff01110d4e5568b4915f60d4c0078ab3060e0b0c27384e9093616ac5d4449f801e2aca24dcb3d0d6e2eb217ac5d50cb213a498282f50b8a127c24d86610cba19a425d8df708fa16c4153865909d24c1424d86610cd211f457f8d7885eb128424e85d109d212ec25c81e105ea1dcc34e86071b71171627480af03c916f66658e2307b2389a2ddce671a7d16de2c185fc8b57296467d436d86da074c4738b868b531bfc8df45939b16363c27b8d1e8ab7156c1e983e11a6d098611982612466425221fd08b1e8a1d0421f4581840246722bacc1f078d15c620d907f0c31159e059835c8ac7166c7f3444d889a10544054561866a49b22afcd7f0a85156e7ca83db1a69155e6378a068a6f4c14873452d80322f5a295cc6f08111486982914c8a0f0a6c85d44ed9d0234ec0a18eea89274d6424983d910cd131e14783ca896b3f9c35244b388ca45c2256c399239512a63fc85b68357199c0d5420d841a45c2249cbb91e962ee46fd8e6a836f36dc0db83d907be40ba244c66505f911e62e684bf1741119e3c786cd0846097c320444b912e2972224c25d1fd5111e38587410af106ae28e81aa888b42b40c4442b8c3a2faa210c003106a097c74b437f8d6a0a2a0a4c30502910a3e147837e881f056c84d43fb851e1e121fcc6b7154d09c61c7827086931adc6144271876a19d485087a30fba09c435242b7a1161ca4223427b8aca296c1c8834884e31834376423f871e0e345a64115802e00a41d38be6822721d484240ff8476044c0848601240e0424466823b021238ac089873f01fe003c3008687022903fe2a080ff07f61f64693823f04f50456048834d0a3a23b40d780f523b625fc58a87f517c213bc1388d46822708ec08486871c56159416d85cb119a003c18e86010aca176420781150a8204cc08983f8822b1764007831d1f26180409981131d7a0adc08a81a91d5e476c0a08f1a822b1b0408a42b78226003c18e8071056d103e007831d0aca1764650860109de4bf443d440582ce0d02201d1110f050ade2ec8601045e0ea4116840301c6158415b9138880717641fccebd14a50f0e23586aa872b476c09d82cf1e490b4649e83408477003c11d42b78c02055493c423b8e56003c084823b0b8e16f435988cd172508ee4e88d67058208ec08486010bb61a1c15b8d630d5e1acc4c3851505a219a46a59213114208042968b9325da486c1958f9a85a31acc35782d116cd0e1e0f5883e870b0b0c5f7423b80a208ec6ae438391f20d3a125c24b1c310d8e1c884b486bf19a424e85cd17210d5627a90788477003c3438bc904760d2e2c181090bb61acc35792ed25c908ee5d98051075e0d2c359823a869701443e74349871a2e9a1a1c61d21d50cc60878ad285d71594175420f8aba083a013c01b004d0ca62348384864b01ac5d2408f811e24ea17bc7851a89035606a8d24841f0b34107414b8b92052a013c02705ed0c6e38e88b285f7394450342f98c561aa4234865912d90bc61008d4c85db4aec99042eb871a0b6a174d29118dd) (q (ReplayFast.packedGroup 6 0x860508f7b22263a4401e91db1ea205fc09d80e70056002c0128fcb037e21947e2829700420e540ee40258276009440b846921d502a60508f7b00160772051c0f30b8d01063088e171ab2106c02080cb0102054c43586db0f364d3a040c4511fa900d60078126804301a4126832104ae3f64040829521b5002e18a8fd5001602d4059887501be385c7e480a31d220084384803504ae096c0dc8fc51ea207040fb824d02fe03ac8b6403580421b8405980b510ea385c6ac80350152124c7e980c323a230940428fcd1fa2104c980402181463a4405980b510ea385c6ac8fd500160ea487981431dfa03f409e83bd09963f3c06a8ffd0041028e0548fd50ef23d440e080b3016a21d470b80691ab200d406f8fc909263f4c7ea84510752030c7d58783018a097c36a828905061b7c7ec8fc5184a02140518fd0815313d405480f11ea204ac70b817d034e3dea095c00b0cc213d407885030a1e1a7c34d82030a123d440548179015e03647bd817b1d2203dc02491fd02560b1c51782c9080e092a078c0f10472385a078c00b015205e4080816f06723f1403688991f960a347ea81c71ab2124c7e98fd508a20ea401a8d6e8153124c7e98fd500160ea406182391c2e01a40508f7b01be35647e48053006a02a406a8fcf06d20ef477e83f122523d440dc83cd01023f2c07886dc87e3190c38443cd9ab2002c44c818b02863a421dec0fd0ee90da606a8fcf1faa07040e28f5124c63bf2054c0a11ef608e470b8fd506d202a42cf85f91f9e00860108fd086d3030c2498fd307523f5422882391c2e35641e683691f9a002c29284cb077a217477e43cd8c861f021decfd5016a132c26791f31f9d0da620d8a3d104908e6005823901fa04ea11cc0d90c2d06e6005865f0cb619840598c8304ae096c66c8fc48017124c7e980b50166320c7ea8451001614cc7bd887501be356470b8fc901aa3f3c0dc823906d2158c1e688730b290da626c84d5101908e61d484931fa6030c7eb87830c7a448a0dcc00b01aa3f3c05980b509263f4c7ea85331ef621d470b8c830826105c20d8fd11f9a269c8f98ac5249d035605980b509263f4c7ea85331ef621d470b8d59006a037c7e483a903723f4411c847501aa3f641448a490c363f2211cc0b3016a124c7e985331ef621d470b80df1f92186c05980b509263f4c2998f7b10ea385c6ac83a9080618fa0dcc4931fa614cc7bd80df1f9202cc05a88751c2e356422883a906de105c30d8c250dc21b74879876f1ffa147c1f8400b9faa11347e7800b1c2e02847bd80210bf23f42010cd59006a00842498fd308a20ea443580d581be3f242498fd3016a104c20d80a31f9a3f141bb840b0bb608e406a87348147104c20d8b1306ee3f32050c1c90629008602c84931fa611441d480c31fb206e47e480df1ef635640108fd106de105c23d80a10f321e5c1b4878107e500867ec81b91f92356406f8f7b00b20ea42498fd300420ef440487950f7a028c30b814d099610ea1dec1b91f92037c7bd81bb1ab2124c7e984510752030c05a86130ae23f341b487990f8211ec2948413077313d49804369875243cc22e882309963bf40a6843a804335647bd81bb00d2124c7e984510752030c01090f50f2a43cc23d814d08263a441de804d098a49220dcc4931fa60ea45d1879901ab43f4143400b889a3f3c02c8fd50752124c7e980db01b23f247bd800b1fa201bc0dc8fd9051218dc06a41b99faa3f4406c8f7b0376036c7e48d5909263f4c1d480b5016606e47e282830d96160c315915105b506e67e880d91ef6036c7e48d5909263f4c0dc82879ab2381c7d541b986de01bc02c84931fa611441d480b50166320c369877103721b5c1dc8fcb0b06132c267862b1dfa1a8c2f88a60801703647bd81bb01b63f2402c84931fa611441d480c300161b4c36d90fd0ee21e6c55f840908f62e8c7e2836908262c4c7ec400b81b23dec0dd80db1f9201642498fd308a20ea40618c83050e11ec6708ba308263f5c7ec84ad1f8a0a0c55f800b21e61022256cb1308fe1664637400b81b63f2402c80c3016a002c1b586eb1f9a43e425644098752124c7e980db1f922e8c7ec8451018611ec20980d91ef606ec6ac80b507721fdc26584cf0b063bf423f8fc5100e1f0c29484f5081200b409e428781b23dec02c84931fa611441d480c30f321e54879828700422c0c00586171ea20ee42659260850f036c7e480b519060a1c14482831f963f647e285f30c3e102c3518c6e8c3f356424986351fa511362498fd31faa1144226861f1fa20df43238e1701b635647e48289050618847ec8fc50f322c4c87e8635885e18d2323cfd5089a356430f8fd109263f4c228864b1f92037c7bd8647029a3a42325c3a90c421e64321d0fd0f05187e2498fd308a2187c3cc879721fa1b7c3218fc901b6037c70b8f7b082e1dac74886478c2e191626d8e1c8c870a242498fd31ab2190c7eb87df1f55190e7ec84931fa6055c31ac1531f99187e1d484931fa6030c23d8417082a385c7e680db1f920a2430f444d89263f4c7ea84510752167c70b80db01b235647e48635174633843108fd91fae3f440ab844d1f9918d66ac805309263f4c22880c30f2a2c0c30b92631ea118861d484931fa6030c23d841320f20ea42498fd319062e8c6708fd91fae166c97582e3207d) (ReplayFast.packedGroup 6 0x3c09c8839015221a209cc3a1000604e42ad80a902aa07445288b5282ab055450d40a98b9216fc2d5827b01522fd41208a20834f04b4011801b09ce0134332867b14c2053a0cac6b70515064e33d88770bfe45f40bac32d078905be073812d004636a4056820d0a1614142f4801b1cbe350406080dd14c6278c026866509ce19ec5308e7909d205bc348814e82df06a491a88a305b62b34434815513e6286a0aac5bf0b86287209cccf71d76341476283731d9101360118da9015a195c1d2804c825b003c18e80230036142c3998e99029d039e8b880e7001e0c7472f80231b5202b411688ab045d039e07391710bb1039e8b886ab0d4a1964531925f0a1614040118da9015a006c44d81c10e6502b6285846108ca341a00dc50b238602b400d803502de080a00dc0ad0036127401a401b82720e9405684bf003619940ba401b8a1604b409c85010bd2039c05680231b52100472f801f0c4a0e948e181a70246006c977821d12b504b609c83a5015a12fc0118da922e21a94355800f0cb2298c92f889b0bee221c096869d1db6071a09cc0ad004636a428581390906013432c864f14c6109c0aa86ab065a04b20aac0231b5204e4241820d001e02b48ef81af054e0c741134139815a008c6d481390d4a119402641399b52142c32c8501001e3522026c04d040d02b60118da90a1602b432c864f1eca14045318461032a109c49c81550272008c6d4850b0cb2140423086a317a60be20aacda908c217a409ccb850915038665883d5195502b605680d982d60f12056c023009a1aa417281cd0ace01340118da90a162cfc28240239cbe142c01180ad0316298c282865919aa0152056c50b015a19642808683207e195c0118051001e470c2a080c5063a049c2e3870f007e067c24d8afd156a27dc3178b4a815b008c007850b238601343528d21024e171c1af81930c55014627480348047014401180ad10ee1aac354865914c6397c0aa81090a16140413691a924c20fa4306800f05b600442ec80d9063a0bba06cc349163e2c8c58688a907623082056c02323521aa432c850b0a0240fc43b800f00a20384062831d007f0b6c2ec8a52804701440dc850b0a5e06fc05a80c303b6038406c8567097e2a0409d82130cca19ec27484e722e239e410682db23da176c20083a516660e843318371004619b40db8691153200fc19b85f30a0900fe0e284f5007e13fc3b68139015a3a8c2288eab1c7a099412d8960815b1db429487bf0f861c1c05682831eae16f497f8e9a8273071422d84cf0a52460c3e0828321e609943e483d91ad900fe6258a850a521f043df87c321fa1e0405682830b7a09941fa803f1ff204e46b84213801e071e18e8b30837f397c0df80ab055211a40e3835c837f01440dc81bf054a45c44ad41bf8d4a19645318e5f037e03020dcce5f01be06e493a881704261a947b281dc842711a40e3c79303b906e606f850b0d521aac32c829d0a0211a40dc40518a16014406f81c704ce0d1493a86ab053a382c69081b8838f469c17040518a16014428285010cb21aa41e2804d0d4a497c0b591511a4218aa0c7c18d0631014602886ab0d4a1964531925f113606fc0c781c19c3602f20dfc0bf1a4205ac5af418f80a245c467e40519cbe11a423f818f0fb218ac2a985e90372036402885d70af501662c789ca80a3100402886670aa612fc1718275001e142c02c84b914ae29045198a790c5e271a0dcce5f176202ac3c38a62831f11fc234850b009a189415486590cb6298c0c78e0b067605bc01681ab0815063e234804d0cb2298c6a086250cae196c153847f0a16063c4028cfc831f003c2858e2f0c0a063c1a78a81037e06e43f8857e837f14e42bf41b99cbe142c45c839d1cb20b9a0d7c4010c55069e6d4850b12fe13bc3998343140d068e7d28f9d07aa34fa0d0c1551a2d067e71080508327210c24e80bd012e29920bfc5150de905f633d8eb882f70bec8e741419a6e04d60a08d0a8257153c36440f3876a1712078cec91d8e0f8c67840ef82b604d206dc0db045503ae33386ba81cf19ac99a40d5801e2a5a065c3dd19d90326086810b152500f60d783bb01ba00f2063c2df018b003c49140a98b7e172458e40a1818e03247c54097809203d40c9812281030edc2a6859080cb1be47a193d480b3476c7d4850280ab1f64026c6a505521aa2020c0b3053a496a01ec4390426493201bc4f5082100961a68974804313d4838400ba11e049a002c0051fa602848748f7a800b02a40508f7b0016079400280a11ef63564068818d1ea206840d180211f9e113c02c800b19063f5435081c1004a3f34025843d24b2025c1438fc904de43f455f8fc4804b00140508f7b031a3d440cd8e911ab23f540e0852f006e00842368ce701d601ac7e7836b01a2113c032900510d6218436d8281082a47ac3cd88751fa2120423486131fb100866ac800501423dec00590ed1d22050c77e84db027d00160208fcd044e008477e80551c2e032c0508f7b0016320c6ac81431d2201340128fcb03ba22dc0bc819d033e3d443508fd501de114400288651fa23f141bb85ed052e09ac19f8250804b0a6c93a800f03ba213445b83470b8e235c01580f704a60d041358e40804304fc26d8e1722263a4401e91db1ea205fc11380810996032c2368fcf00b200847e88ce723dd))))) (q (q (q (ReplayFast.packedGroup 6 0x23f47a78f491eb60d8442c8885040223ac2eb8962832f002400786650123065c0cc809c801321dc034806f00da389492f885480031994037806900da00040048091040a389442a887722e235040bb85610056040c7798254840b3bdc00480010cca08143b6867b091221dc2b0852a840b0244004895f22e1024614c800100de01a403680911c4a215419b8876813b098c35040918012000477b8067081a349c5994009869a0922000c34d0cca003c11c8001001e091c048834d0cca01ac037806d0012146c903897504de3be47ac400980d601bc004897300363fd405e91fb0ece1c82004c09d0012029635c88e0801301ac037800923f5027635c88d88013002435c888480131eec3b487210d72230a000c247010e02340488257013a002400080a500ce01ac037806d04ca09ac77c8f5904d209847a78f5b0aca081438f912e84c3091c1358261013109ae04688d284c3019c046808704ca0244332806b00de01b477c8f5904de481c892826084cb48b416781a084c301ac037806d1df23d647a482691eb60d9c46a88e111b22eac479424783320d3433282470d41094e0068ef884a3003c27484e704a60d1c12882611119094636280d5021e487c128800d118d098646c8949118a1c843b1875b0df222b2129c2631305094691787208497043c90f42498cca4ccc123c00f04c508e61319332845b238400688e4843b03f426e42138cd213ca0a5c01712e103560a580d506120c34492414b818e035418480c5017a139c18685d7053e084c5578aa9154613a40a58aa08427031c06a8309018a17541868aaa81ab084c06280d50626031c2ea8af28427031406a82130626031c2eb8af1018e0c4c2eb829f043a139c57584e902962ba210ec4e716322c2c34684e904e22c12109c0d50626068c71d40d595221adc06a4207838613b2069c0cd01a6360a0f5c41912821abc4a241e38ffe078a0ecc0311dba048a0e6c4e50d7d07260599114838f0bb467a40c98192276c08789c88383128c82b41bf886a121a0dcc28f078d06de40b86a8835f1ae460241a7853a141a0d1c6b515ed002e8e9818b0015064e35b8c188293076452789ba80b7052402d418f8d6a02f20c1c34d0d3634b20bdc28303d64a120bac18f031a34820b7c00f063901562a8805482cb1ad47fa415590720e341c789f902162ada09cc5171c1504c616085ee825b156c0d140818cea0202078c34d049101fe3fe807e804f00ac01340e79ace2b72053c685014d037e34e8498811f16bc04740d98ba23ce205ec3f915a902a62ff905a80ab19f42e88ddd0af901462e183b5079501368d89201064500d676683df1d75008e3488eac803726d4593400d9cbe006c972858507ee2334314800f006a013425f8051001a19a424e82030efe02f46c9842f085a417c060832d069e008c361400d801a0d2c00d400d80a2013401a800d001e006c972860d0c5223341fb85851cbe015453181590182278c0118da9039221d406288bd01b2037c1a790c91c5e02a42108a451466060c53940df801a397c00d92e507ee18a40288a6313c603142858501009a12fc01a800f065a0c747178c5920be091a06cc04d001a003c02888bd018a00d428580d90dea0c7462c40d99c62006a054c9e113e228944ec8a23143e271c157820104c1015600684a309dd014602891d500360134340835f001a13ba028c01b0b0a233473983f70d0201341e2832d0212497c1af85cd097e00d4006800f1836031445e916518b1013601a801b0d02397c2c28055112a0f1201ac00f00364b943148e5f0a16470c02680510efe02a46ad89e3006902a648c8a0a80a3006c0288d5b001a1af40544051803601342a8800f0d0212fc2558126809b142c8e1800f00364b942e3805101b212fc0938669093a013412340d980a2003400d86bd1ab602a6026849d09dd0146285800f00361a043bf850501b2049a026c00f00364b9431488cd0d02397c1e289e3244a352201ac00d001e006c466897f09de281c8ea400d8036161472f84e70d02199401a8055097e11f49728629018221d41fb88270392008c27488cd00a204fc3738691001e01342e68e730cc6497c27f82750972258400189bd1de203c45148417001a33ca026c01b0a164b9446684e91cbe161431480c1004600d4340805507ee209c43a84bf09ce199423e8051078a04fc3738691001e2af4540831f018614bc20986f511d2093c16d83710896461c019822b009a1692042c0470842013e41c85c90515013627a84b912c2000c77880850dba1c143b787bd009a13fc02781c50a4e04c426781651cd1013e72b83e319bd013654280f10a521f8c0e28e52806b006c2ea801b0b0a233497286291cbe36a44f18e730d02036400d86651cbe142c273868125ca18a46d489e30b9a29842c288cd1ce6030406e8023018613a41fb84bf02f6198c2ab855f24be003c18f803509222af423c8275009e0e2402684b9015102b635b858e8153031c4b091ed0cde02a4056813714da090451640ad947e1adc51a40a99c8a392c7238bdb03960e1a026c275097226dc4df89c1041626e2011c0df01c636a200dc12d10ee19ec0b78175025a008c0d38691060a142c6d4801b09d2397c27380ad041a01340738d4113c603040b7819305b6037406186650cf6298473c917d180625d42f485010922) (ReplayFast.packedGroup 6 0x68609b813f1e2903660f68bf0812309141a3860304fa01c4043808d04ca059c0d040258d0e261c06c80910a2e382c3438109119a00940fb85d9018a05bc65041f78a2e04244668e0b075d03fe28b87b081231abc07f800d012103fe35780ff01b21c540078d6702120d0c24a822d043a07da116c00f0d0e0c2c6b38385255503fe08486af0e2a08b407f800f0d0e0c2c50183cf0712090a07fc71501fe3572116c00f1ace042446682b503ed03fe343800f1ace0c2c6b580ff0d6622844e88b570ca633d210ec6670bfe2b9a108c6af01210366669800f001a1abc3598d6713a2358c06c8714840b0cac51d40d981b22df208ac515022907e654a8aa31536084444041f79aba1abc35988a113a20c5c1788b9283e31ea43ab82c10e8a04dc180858b09a507b635b80a083af08f40ea40a5814a0dc2086c9cd021a2ada0b2d10f1fe904ae7608cef07c63b12088c5c70d8d03660888fe4814305944f28a0501422d8c06c8b610a8e1c545b48ae90cee003c0068aa1058238cc273812b0e95059657480d916c21c545b4866502ca343c59282c501422d8c0e98b67001e122455085ef1495059650280a116c603645b085470e2a2da459d8ae9169a29a43e6800f09ce00345508b5b0e8a2d7206cc71516d22d9c59d80a116c6170c57485d7269603cc0eb8b5a8143495c5b3816501b219f45b385d501421a4a06ccb6701f6003c550867d01b2075e273816481b32ba45b38b5b09d603642c7819883a7003c06a40d9827e2d6c09b800f15420b04525800d01aa2cec0e9874b0f1233d45b085d7091e2d946808de9169a3be456d8d1b1fc2170c1c480d916c5074e00780d50eae3e1c85f41998582003c06a92b70e961d5c1a940f3899603ca050c0a116c2003c06a84e716b62ba409f81371676172459d800f15422d843488efb0402292c24483a1047e215a050c00f16c22a8435a81270b1e3fd459d85c90142139c5ad8ae9027e04dc72d40a196c2003c35a8ff51542003405089e50baa2ba45b18e330a8e1d2c3a284e716b504d6103886905e60f8c1eb813519dd065e2b68d66831f29143578a42820b199c0824001800235920c3c00126dd061600092f68267000440e41258002430a069c75f216a056c0929204814b1a4438740a180362dda037c6b700dd027600f917080df0274588800f159e139c2748bff04162fa200dc0a100de003c56780a51362006c5f4838f1f7a2c42052c3071621028635b806f803602845be89b10b92003c5ae8aa5149a0e3c10093210fae1d545768cc9060a01ba050cb7d0036014405082c115d902864d88b5d071e17240378305021e178c4f386b5176e2dd48308b7a80df26c45ae838f269617545bc856b268e1f52028c00f1549006e050801b09d2003c0c7401b801e03544d8801b2696139409f85d51cf201445b58aed03e22de2028c6b70141006e27280a100de26c427480a10b92006c3488051026e1adc5764051936211dc33d813f001e035479d80a50a420f14770829903a607b200dc9b109d204fc05085c916ea2c3c09b8d4f0d22285402880a505321224003801b14f6019460540a5908e121c79d4051961e04dc0288c0880df139403740a189d202765be86b9181902463598b7c80df1adc5b5406d868e260a035c25b04be3ec201dc03b23c901a609f813b22ca0872033c00f095e261c39b88bb076612543d187a70f4a1e3c3f48755083a11b403380e718560c2c03485df0c1a43ac60383fd164501a600780e70c92152c16c83490e061852033c8bb07661e8c3c7841d08da1fa439b8987001e18cc35b8ab11732019c444864906921c0c4f880c50bc5019e96b85df1c1a0d22004c0d30142383a000c0010d66000435788f6800300040998091026601b405281330012019c272806b00d201bc47288dd0a3e125c0e984fa80df04cc004806709ca01ac03780690d72259c24b81d10f65019e099800f00da0004035806f00d202744498885105a02f4033849503ae1eca04ec13300da01a404e81851fea11144564185934202960528972813b04cc000809c812302444194133801213a4004806b00de04cc38987110e9e42d40c291fb09fa125c2738948830b003c036800110822384449894d0222246c4584133801e01b4000806b00d2061409988411126482c4a64185800201ac0348833110a482c46c4133800201ac034813303a20612099c00f105a092c41d406d80da003c006892b110901b60348133032e11140cb813309ea01ac034822d03321d4c38b806d030d0666036891a832f003445a86b9114d04ce000800d013b211400086b91065024635c884480db0034007810b0179019e007888c80030004004c8ff0d6e26ca000c251001e00041a386650012146c04e4009801e019c00486b9017a25cc1258ff480cf003c000866500cd0026000866500122384007806784c621b2004c001001e2214131813304962362000c06700023bdc43b91710ace02aa000c00f0cca00240488197000219ec007806b00de01b47ac81fb054206641318dc2833301bc035806d1eb200040cb90a303f207dc20f8f550cf607ec004866520ca333489288fd1e923d6c0cc83651ec223bc33d866500d601bc2c686911eda16247b9419991ee1ad447241978002002433d800f0cca01ac037806d2176065c7ac8f6703f60a8c8328535224a)) (q (ReplayFast.packedGroup 6 0x8d600085a2845f000437a422d80021bea111c00108f908860008234842300044c741f78002250a0f9c001211107b6000911a83bf000457341a1800247020cfc00112ed066e0009090833300044a941978002077a0c3c00103e50616000866282ff19e4356415780021a820a9c0010df9050e00092128213387409e84a1099101be23181b880a301440848553033e0092028c6b3004a003c00080151aba38ac11d8109123e172c71584e31c9e1a1c062868b032e204201cc00105f9006e037814300de00e400d8b7d002a054c2398b4f0c0a014482d8b7880a301bc01c801515da139c5b581370cf213a42a780a1076a134c3d5874d21ae01420a9c01500de00e400d8b7d02a62de42e18aed0cee139c2748b6b0a9e04dc1da84d30f5e1df43ee83e511520e241e78b7a82a700e4037801b15da174400780c709d2139c55280a10a9e23c200dc06f00362dda0a1c9a316e9006e00d803881e7170c00a40e1821e0662068c67b096a170c1da80f3034101be037803880eb11cc00a4039842222ea00fc00102fd00167fa810f0179000600a8039003e000400286670cca19a403a8c43186e034461e822b186a17640f48583247617f43978c2d0ef6243c48b8c3f1882113c1b7815681af132c27740d1800201d462183d1187e0f7462386670cca17642cd8c4908a6160c01c80d7003e30dc61a822d030e30c40e28c4480eb00e400f80010cce1994334866b00ea32240a98ca707aa03446578cb90bb2160c1168c7d18d617f46288143028e038462e4153800201d40a98caf07b6199c3328001197217642c18153195e007c64480390cd231f491f85fd0e5e31443bd8917196a0dbc22a815789de132c1df41538cce19a41d08001003e322401c86970d2a0dd448791bd18a216dc63e40758072007c333866907be0f641f180751916321464383a1121e055c2098c4f18ea323414486370e4901d601c83df003e000400286670cca19a411585d900ea08fc63c8375045a35ec630814318a901d62c1828507b20f7c0029265247e1c9c86686df00ea4efc2cd822d195a319c2298185195101d633386690cd60e8429684cd082620a403a8c5b028604ec63440758cd219ac33384cd07421a5c34a890f056e000c26d8143189900e600f8001000a199c3328c951872320493280390da6436400a83df07b20f8c6488c93192e055c2ec8c771932418a01cc0050072455463b4039800a054c64886970cce19a434a83d90742324c1ba890f1af60adc62b84db0286318a00fc0010072199c3328075003e004465c40e1824e066c638401f8446007a03ac03901c201d482882230442001464b8c7f04b2323a03ac03920a203841118005000201d493280390d321a5413b81f7192e31fc647822f24d607b49278cbd250632da117c0e10446001401c86990d2a09dc0fb807518fe000493291550da6440411741f78cce19940fb8a86845f00143278c9718fe323c0bd831f0789038600280390cce19945984075807201d462381f70cca199c0028c390002310c31e8c270cd61a6434a8c3512aa414413b403981c200e403a8c46807308bc000866b007216842ce8223002a08f4332866b07b232cc64e8637061500e6000822f01c232e401c8cbd0b5a08e201cc6510c9e18342d88c7f0c6e0a24333866900720f7c65583a1121e104c3928c52807300e4332866b0c6e039c144866714923fa410086db184e1e6c3588ba2847f31ec63e423d81aa327a11cd26b002908be0708001000a325c64a8c390b42324c10dc3d90029038610d800501c230e40008c9507c616e42c18c770fbe1b6411787e10471086e00280e1000218e464a40e18002086c07086310c7a32ec2d6821d195d038610d800101c108e62e7866b059503863338669002a03441ed83e3195e329c2d683a1121e32ec2098c5101c231f210dc0010cce19a4621863d002a03441eb8c3d187e0e8448785ad082630b46248c3501c30a24392404184360302000c0010b7200148b2822e8003193c3528001047200143338665008217648b28e628083119400a8005045606ec02080e0837716b470a8700800308e46238c33188a000403ac22300e900060dd86670cca311c2ec8583186a001461c8c370bfa000461684570852310211cc6650cd22442116c6650cd2136c27742218cca199c008421d87b6005210ac3e10029084e1ea801481d30e3c00a401f803e327a070c0e101d2329461f40e987a60f6c61e40d187c20f746214075803e30ea002c00524e1010634b86990d2a19ac6238c73029a051c15c80a318d9007e33580d4800b01d411c8879003e088400280e3043a46b467c400580ea007c00a8221044a08e42c184cb0d2e19940628c9f042630ec00280d107b208f464e8c9b0b36136c6518c6508a6085200fc23900ea21e40209081003e08b407440418ca2193c05f8040803f21e4328864f01c6007c53a82bc847b46e48d680e30a8508e603a823915a214c4693423987ee01d2116c6970a850876328864f003e12a203ac0750cca199c2ec407580ea199c33290eb0022007c0f641f78cd2009203ac6510cca1a5403a8077016e02e400985fb191e32dc3158cbd0bba26a44d741ed9972311c00a926b22ce0f7c6554015801e330c00a86b7053e333c54e8ae509ce13a4160849b198a028202fc05f03c904ae7788dcb0255) (q (ReplayFast.packedGroup 6 0x341a182490036082c008838f14bd09c64c3801517be1afc007800d0492006c1c7849500ce09548c08203007209b2033c0150d7e09241c78987001a006c5ef83ef00cd08ee304823a84db261c006801b092a003c073830b021a09040654255822a1adc08d4253859e1012028c051197d092602888da80cf0144033423d80a21862114c0510be9089e0288614841701441a4420380a225520fcc0511211039602880e482db01440b641dd80a22cba0ebc05114550546028815083a301444c241b380a2214a0d8c05111f5069e028890083130144603417180a22caa0aac051171104d60288b9a82570144580412980a22f4208dc05116b104560288be2821b014451240f180a2271a076c05115f103860288a8e81bb014452b40db80a2307206cc05115c503460288a408197014459140c980a227c2063c051142502c602882291bd232fa056c49d003502ae2cb801a814b16a40c2409b8a02006a049c203003502161c5801480db00ac5e1405f8c1608f2027d295003500960128bfc8083405480884f71eb900d66bd85c70aa6067a014c04f0bae017c8e5804f0bae017c3b980c709ce04fc6a0917100da00542748041001e094c0528ded08d600a400e897f168600d404d828b015a137c086405f809e175c273813f00da0054007805f0d36145429e905b025239e409a405f809e175c063867b09ce04fc8b886a91a8201b400a84e900820034007854323720f1402f909f025208ac6d681d7091e04ac2c285511a5e04bc43a82490d3a15840d884b912c1017e00a800f1bd218140939397088e04ac14580c908621adc068826a809f013c6a091710cf61aa4036801509ce13a4020800d001e017c36083a10a2a21242a191b9045636b40eb8459025616148fa8703049e258443a808480bf013c063867b00da005427384e9001e017c28b83c5068e1ec43818e790149017e02780c722e201b400a84e7008219ec02f80a5096a37b42d6801d01b6024a02fc4e9001e049c02791710c1a19ec036801509ce003400d80ab096a422c6f691f5088200b40b8805f006902ae027806d1af1013e273917100da0054274800f0ac602ac2a185150742013a055c00d0d2213a433d84e70baa075c35480412372089a036cd01001a02ac27384e9001e25fc843812722e211946a0867b0d5214ec2a08041068e01b48dd803d13c615840c285e7041a154430540ab815635042a080b1019601c44f140b18cf602ac29d854101ba02c40d940cb835201cc4f140c184020b72058c347078902ae020867b22e21f142a084e709d2003400780ab018e04fc05888690cde030406c863b01c2032c5f28b050c5e2822065c01b092a34447f280cb0f4e2c2c0e887190662097c0c440e196e22bdc0708b6681b318ec54b8aaf1596275c09b8bc4818318ec14540b1808213a400784e7015604fc8b887c50a8221a4337863b14e229dc518820b147d02ae8b880410f8a19ec274869109ce175400681f88117348c27b8d9880bf20e40aa828b13aa17241d5891d2075010602082bb0082022c8b884e909ce145429e853b015611ac05885d700bd02c60078517024e005409f813481571a6c34f8e3f0155022e05880b9013a022c2a1834d1a4102c627480ab016200a427480170746139c1e389570916017a058c60903560452055c1a70181022e8b8867b0d52055c3048267015645c4232846b00bf13a41d08015001e013e06a80a480830034020826d09ce022c8b8801509d2013c232846b0a860a4c02f83a10161013e2b4804104ea022c02740cb93ae284410589dc811713a405a804109ce09d400680ed0116032c1d08485052645c2045c67b1cf2022c11185d5066608ac82c90ba8197010413684e709d203b400a82750462003400d867b001e02c42368541090a1aa48b8831b0c1a03c40938acd0236032c2ea8237025a04fc43480d90b8212c43d1878f0fd2077458f88cf0416283a0eed0951ff627ea065c0b50166083416a835c809f030446f90668083005402091710a76139c28a8513001a03b41d080b11cf2166c44540418ad2003427384e9002a013c07683a101ba032c0588087069a39e40ab85d50b0a010413940cb809e13a427380ed0742005400680dd019602c42c28e7881db003433d85d701f6075c11540cb801e049c00a83a1016239e4845808b0baa03b40a1822b04de36b40ee8035806a21fc0658cf2806b00d467b41dd90720a2c0aa89d50b92289a058c67b014a0dc41828270811719ec0078254809f08bc058808b0356077427484e7001a19ec027869104e317540fcc1d7044d013e00784e9024e0054273800d0cf6031c11581d722e204fc30e82190e02150c3a1812d04e22ebc06c804f001a006c00790c10f3a09dc3af81f90c5a0d9c31d838f171909de006801b092a3f944968b1f15c2460456f40d981b202842e4896a84e3003c274812710d1037606e84b3091509b634d827e84d7074c134c00f15462dc413580a1021e09a4136426b84d62dc4274826d8d6a2db2135cb710d5e2dca134c00d00363f945754265801a006a000c0011301075e00081d684c7000448f426180020ba212ac0010ae909460008974814f0004053424b80023bfa124c00106f5091e00082fe848700048a9423f8002137211ec00111ad037e00080de8477000482e423980023362047c001011d) (ReplayFast.packedGroup 6 0x6ca010c41304ca183418f85eb0bfe0d54143820b0d6e104c306860f17be17ac05d807521d609ac132835501da03fc06282a102de04dc80e8f150042042207fc17d0d49016e02d85ff000103be007828505260b040778051017603fc5ef811b01420fbc24a8107020a082a083c54b12064b5a082c69b1a5d03be12a82930492125400789a507221adc07781d117be0a7c80340ff8d6e003c4d28115021a009418580e7130e0a4c24a80cb010a0902072c0ef017601444d286b7004a039413640ef801e02ec02889a50d36046c09a80ef02aa144c149817d03a2028424a839106c61e8c3e9856b04ee082c100921b01ba091413040ef8d6a04d205dc9870a2602ec077869b001e154c4d2817d020a03240e8811b02e206f44838cc701b903be05d80ef037a01fa077c0c10d36003c2a989a50a2605f408289070d6e045408681f9198e0382060c00f050902ee0078285018a0a4c28989a50176030435b80c881830a4c28980ef049102ee08680ef0049016e02d898680bf043c060405b801e077c03b8051007a0d1c132805f00b6032c073830b04063324160875504e6062424b8587119a082a02dc03d068e077c03b805f00a202ec08f81df00ee016c0288e9304aa1adc07680a107220a7c0e340bb80b60314271811f0d6e080413480ed0cf204dc66482c102621d2c105875719ba28ea046c23d04d501de01e86010161016e01e80e1007f1adc06e4001868e000201ec039007a073400782850432261c749805102de04fc01f808d00ee150402d407780ee1c0a046c0510022176478d901705d604ac09b812880ef01c403b81ea80b705bc0a7805b020e0bac0b0812a807f05bc007803f214a1504088403f93161c0c4cf803e807b003c1428219130e3a4c0ef826501760d6c028828f0bb60d1c07f817d0d4a1834129816f007a076c3ec85410c4e11ac105825511121f9c3e887a1011a0e242b583b3004902361a38419011a0f9c13782d0807b05bc4c3817d0d4a145c0ef82190a8611940b683a1007a476c02d40bb845a02ec355415984ca261a05dc2c504620864028828f0a92003c142860d0bc21f9c3f587b9017605640b5824d001a0b2c2d386b7092e0622165c12b21a604a2126c0ed02361fbc12640bb868e02ec19e424d9e1e0932162c3470e350a3e0488bde84a711a414d424d81420734135408f811e408a10cc3470c0e000207ac0f5217907c67648ed109ee39b20d9d2e5041505860948265092e0b0495b86790e961d5c91886c9217e082c2a48160834b021425b41818aa2174c2bc407381aa01cc03881b3029606020c3c49703e105866608bde81370a3c04d41419b6a36bc695412182423e847d3821d1a750486090821b056e34fa090cd37055e3e92059c2af056e0502049cecd1d4e18dc769408fa04a13dc7b14019803212ec2a8867d07320e5c1cf80fb25a613940c280fb0cfa16e46ee8013135a107c10c8031020215440cf8dff043e023c1e3882b0785023e0f082c900d609f200cc0fb0976154433e818500320e5c1cf80130b7226b428d867d072e139482d83c71bba1a749829311011d006628d867d07320e5c1cf80130b722af401884c5003204047bf869d20b500662a8867d0032416a02ec2c509d23a241628093059616e402e801302c202cc05f846509ca254409f81a50dfe04840b386e304a505860b082c481670b1404982cb0976146c02e84e90026061c32f855d034a1bfc272806d027e453424682f7016623b412981670499094e129882e830f0b1404982cb097616e402e867d09d2004c2da818705b101ae3ae821d00d50b6616d82d903090b6e1c9848685b3146c0188101033e43a403684370351024e162809302c313940b04093858a13a40f08093058a13a416a409385b2024c01082dd05b608747cf84f71e8d0b6e68a84f71a710b6616284e9090e06fc16c82db02e50b7669e821d1f450b6e43b832d146d0b661628cdb084a0b1a16ac997053e0db2165c2c509d20e6c24342c9a6b2087443342c5930e05bc16242c7852a026a02ec2c700ba3a2400842c7802616e433d809d097609ee13d822a8183030495d858080bb13a483a85b90416004407983970732045427184c50a820624150826500ba0b1c2478bde858f0fbc6d08f9f029a3afa162c4e30a82131409f814e8577086c813405d88c2017215cc5150ce109862c2899504c2017200ac3d100290ade1eb8014856b0f7c00a406380c60052030c06100290abe1f1801485530f7400a42a787a60052152c47700290a861da8014853f172400a429b89ea10320b9c4f502e505de27a81768037141400d42998a12006a0b5c16b00350a5e288801a852b143400d42938a16006a147c4a3003500f634e803c83cb00a40f241bb88d606ea146c0290531094e1a3825281bf2c842dd40a7834a029a01ec69b0079006600c80de850f1a04215428581ce047e35b890480d7047c0358e2304b238b2035c06b08910a0e3488f8e825b04b400a41f3801e07ca140c45904ff075411541f383e60e9a13ec9c30d7226ea13dc18703a9013610091070ea21d2c3f4875f05860132138c2c30582036208fcfb11c22096c7da40f18cf2047a063c0c9018e41b48ac80f0801b00544c382710d7e09cc006824917be11c400d427797822e742b787a70c922fe2138c27104e7261c00a85650d7e)))) (q (q (ReplayFast.packedGroup 6 0xf408d8399002205a47104011800200f408d8011001a0734000826b02b2125c01e811b026a007c003890517be3a0c1a78037041619d4150860f0a9644fc16080ec807b104c0104001930e00041324011800e00341cc83ce8003008400886b701ce00340e68189092e000400381511c42151407f401f801a001c2dc80f31aea082a008c007001a0084302851902ae0c441a74007801a0734003820b00220a8404640118042007c01c803f001e008400f8285007a001c00685d9002203140e685190c1210fc02686b7021a003c4c3805b04c90136064898704ca056c0b98f6e807f00f403f401f807a01fc06080070022082c0078051003e080c1858216803f0304003820b00a200fc16180c50bdd001e032801f000e00e40104007930e014401e800d039a00840038bdf0a92030434082651d26125c1388067009a0774834406781ba063c07880d0803f003c01e8051119a019c1a78bdf018a1a0400f807f0d6e0a1402680e0803f00340108519001e241406e801f02e1019e0078285018a003401081cd130e099411d81d7021603bc06c89d301d900f6010803d0c02019c90d8987040a092a033c00f004200040068519039a082c2ec8011098e02340628066807b03140108001001a146400781cd007a082c2ec8011098e0194033c2a102de4082032c00d039a023201ec00d039a023400681cd00a22f7c2a4800f004200044c38265092e00dc11d8285018e042c077816101fd00de0b7802100020fdc1ad869d001e008400683fb039a13c41328585006e00f48a78112807b008400780730571009605682c6801b003c0068284803f00840ab82430c0a00f2000c0770001003627980d70042003400f815501190036007802509e6035c010808d070600347178050804b00842798039004a09940e9807f1516092201ec14f00a1009611a80b0804304cc01e800f0042045407380db04ca01940e680250616043c03a40658042062403380e101b6099400780e7007a04d4185806517be01ec11880cb0df21d643a68cf500a20f3c44d91510c460ee203dc021026a00f406583ff0df1019609a818900ca032a03ac0851a31019e01080db00ce098c5ef813900a2152409a8265092e00f400780e7058603c406540678042003c185813501b6099401e80e7021a016e0a889d28043016c010898700ea014412a86b700f6019c135407b97be01d4028800f04aa1adc48282650a9201ec3f780ec80f72f7c30680ba80eb095409c8bdf034a00f413283ef25ae1fb43b4854b0c1e003c35b82850192103c54f83512352023202dc021130e00fc01e805b05862f7c11980c500ea0924662810f011a1eb40fa407597be00f402d831f04ca09541f780c504660b0c0e6808d092e041410586810b0a07ec14d816f1fdd016e007811e8043003c4918987119a003c142820b0042099401e82c300b601d40eb807b00a20d6435b854704ca046c1358675092e0bac867407b8d6e09ac24b80d30e96042c88440758c06094444180e480b7073447c80e504a10086007811f130e016c24785b9007a01ec88387510d9a1adc06e81b100b609540108265058601d432082b1055a01f41c483ce80fb1d2c3af87510f1e17fc2a9831f0846107412d807d07d20fac1f683270bd617ec19281e7054501ee01e88cd04161adc06e81b100b609540108265058607fc0fe83cf091e0e242dc807508ce1d9407680810c821fec3c58423083a01ec12e83eb07da0c9c8c283570649020623387b70eca07f40ff8265007a0b0c15882ad04b2097c1939185084605740af83510f1a110c8d487db011a020427c85230649016e01e82c300a2233410585ef007d00f60ac816f020e01fc095810d00b600f4065825517be0fbc0aa808d001e0c2c09f81371e2e094c4d38f1525ca077a083c07f0256030401e81550d6e032408d826b00b6125c5ef83ef02de03b416081070416161414d80c5027e09e2099c52f130d04ae007828502da00f403f815501df0b040e98e330e9602343ab87a9092e19e485f813702fe1b2414881ef060613440c381cb039e148c099403d83d601fc5ef80ef007a07340078285068a261c12a808d04ca220c24b83ef0c0e01442a480ff0d6e03b416087ef020e18340d940ff819604d433c8ce4807b003c01e80ff0d6e054207fc00f050a00f408580c881df05644c3803d17be03bc303805104aa0fbc2a4800f01fe18342ef82490fce1fac24a839115ea1e843c88ffb06c618e411340ef868a2f7c0ab812b01de1fac0fc860d01fd07e61f78931111201440d2c0fb041503be0078285007a0d140ab80ef025609243d281a481df003c11380ef045104ae08a80ef025507ae007860300fe0a141a281eb01ca055a0f5c603068a220c4c341df8542082a0edc4bd0316023c16341d1843611bc754417d82fa04220e3d01f1ebe13dc80d41bd837a087415b8d8c837b0aec6c8417d82fa361c10d900e82fb005415a8d8882ab03040aa816d8196058635b80ec82ab07340aa805b01120314124810f02c105560aa80c1039a07e4065898705a60c2c0e6802502c33f94132415581820b4c0e686b7130e09240e880ed04ca03147f240ef8a2a03ba0a7c04d17bd04c67bb904f09ee4132094ccf31d9a087476041119b5613dc6d84109a0263634109901c820b19d42f240218c1a00845ef80bb8c1e) (ReplayFast.packedGroup 6 0x18e04081cd00c6073409f802300f600542628011003901ee01980690046020c24381c90a3208bc05a827a8023020c00883470102078c03493050066001c01181b704f501a604181cd0cb2198425d808100d2001c0f0824700820052034c0690cb219840e680630b0a088a034c023039a04fc25e80810976020c00a812d00d2010416a886880f3003c0424077817e0d740294069977e121a00ec069003a081a034c121038602cc434400b80d2002a03acd69001501ce0e98c2e80cb074c2f1405f83a6227201ec21f001500be0e982d68047008c005401181020782003c007002200a40f040038006007600e82b7055e33ba00eccf704363b12008c029007a0734032801100ea0e82008c8cd260a004428e82970a7e064414d803e80231484007803d119a00444b2801d005e0634718808902ce083c04a402fa60a4a5c02f401d805e00b400e813b014d017e01f809a80230734982801112fe4a5c02f809a807b4c14275851b00ea14dc01e807300ee004400d4077811e132202fc011007d00f6982807509d62334032898b098a146c01d808d036e014c02f8087007a497c13a407582a638c2035c06b008d01ce0ba801b80360052032c0fb0052233402fc0df00a500f61a68e48802b002c01180150079016e02b846500cd013647c8812807305dc05190bc803f1ae402c400d859201ea005c05b00ee002c00f91db09b601f40e68007027603f42968039090e074c11f90ab0156003419480568073003c06a817c8037422c8f9803f0035007e09f800b80ee00a400f800b00721adc0e6804c8073007c01481d30d6e1ae400780bd162e305c160807280170194265806300720a8402d85b90052003c06a84eb1e2a002c03f81471b11002e00780d521d23624005817d098a074201cc01f00ca00a435c8192803f0194014807904d602c40e68099001e24a405080e90a8e016c2dc800f01aa043c02f80750566295400f803916ad02c65c186b5172501e6014807903462bba03cc00f01aa132c0328029026e00cc0318f1505422e0c55580b10c9a002c4f681c9008201e205ac0e30579007e06a801e81632e4c1528b82815b040c080818480df0dfc002402780de009a026c1af04d500f6056803d009902b66cd9039043a40b2054c3a1014607ca04ec00b00463f0a000c09d0001015602a800081470a34000408f85ea0002046c1e50001020e680800080cf083400040639cf20002030cef70001015e8b8800080a721dc000403b8cfa0002019c67b0001008e3488000800700ec7528cf3019e014c02b802300c604a476681cd042a136c75b8e571d9644dc1d0889f038a00cc025822b08261c0474780031d9e097c144881e8047000400583050045015e000800b00ae1a4476640578002015c7608cf3042a3adc1ba8ded22e1015e2dc83ad025100a601480008077000400582250076139c2748cf31d9a0184094821521163adc1ba91f307420c3c05f80b5277900ee00582251d9a004c10f8e951d1e07a401d86d321b24edc7678083025211ac0338e5700ae3ac440b820681170e041084083827e020a01dc08d001633cc1128ecd0076022c0948eb7039a47cc982813f040d02360008cf3018603340f28e808117002c112812909d6136c041c84d040d0186000800b0d2204a40008cf300161a440308ea5019e3b34347821521163adc76387411bba03ec2d680a9025e3b3c7478e9d0c6249f2031c06300cf136c09440638252395c7528ecd19e6033c0298ecb038a018c74a81bb1d1e123c76782890c62117c092825704b204bc74e4063841208aa030c0011d9a018433e855100c616cc991829d19e6085475b8ddd09b603ec840820680c7087c00540619d9a33cc0948215133e3ada01bc5c70d8203dc075400b801e03546c68061028a018c005908b0212171c360803700021a342b9819e8017000400780d5011a3e44030814514ce019c274800b011e006a033c063001e03540468f9100c2051427581db03c1018e00084e7039a3e24000800f01aa02347c88061028a139c0e6808b033a4c144bf8a6702ae018c6ff857700cd018e00081cd09ce003c06a808d1f224c14030814512fe1b04944817c80c3000400780d5011a3e4409f84e716424c1443a8e37109a3ffc0e6808b02f219fc6c6806100c6135c26d810901463ab400280ad0742104c0a98039010607b43728ff10e921ae440d40ad8002003c06a813f09b636342eb8036811b003c06a8d8d029a365475680a30c8a05f2045c00f01aa36340f081271f22053475640739fea03a47fa8073017901fe0008e79054201fa042c001005224a2040c4e9000101fe1418fa480fb139c000401f8516007a03dc991228501de3da800080eb03a47304073800a30ba037c5d70001019e1e4817c804f1164013401980320002032c6e70001016e9a5800080a30734037403d842a0a9c6d14015802a0abc15482b71b2d005601e8d9f002a369a026d045042636ca020c153090d00fe01f8041009a014410a81111a51014681984f71ed1013615782a90115010602082af05523672020cdb1042a40da01fc141125e0ad4098403d856a086c818400d801a010201bc1bd20420abc80e4021868a0d1c0a4401f801e07841b681271ced00460c581e0801b164c10981c6800f1754000c007000206ac0104001801e00040d38007001a)) (q (ReplayFast.packedGroup 5 0xa4426803301463c3413f402187661e9c3aa800f005e021200dc01b006605ac1e2401b8002004401484eb0066006c75a8021007205dc1d083b911c602442ff91510aa648d411c4021800200cc29685530159006e014803300420004008802900660e8484f81770112382c67f8182802300a40198011090e006c010c1530789006e00080290022121c874800f024e006c00c80e9004220e44cb8ce3042a3a12010c7731c86016a00dc001005205940008011005213ac8ae848d090e43a40078029010a006c8e5809904020134000800f024e00a44b081491cf5006e0008029001e0214037805e80230004014801109d500660008164801700cc00584e0802b381400c4011802a381426a838104220024008801986fa493c46687f2802300fc14c400980a600cc19a83c48003000400c8063004635d40418519045e002400d8081002204844cb807905aa0524100809d1f7e086c6a9400180d2000400c804500c6008c0418519045e0aac0e6800f00360fec8f980b91c1226b4110822a8033018c0348001004213240e680190b0a47ca00cc0690002008426480090036008c03181cd0102004400c8071121a012c07d812100da0b5409e8868803301a400080210992002401181cd0022020c00c834504ce009200cc0190056018c0e680551b0a04ba00cc0690002008426480090056006c0118063039a02040088055003200f40238149024100ae034800100421324004802300220734012d0a5027a0072010c057039a008c00484c1002a422c14a801b1bda00b485e803e8013008c00080630076020400d800f002201a4041831f090e07242098519045e0fec155804500a202d40b1805d037e00247828199135a00ac0c28559049e01ac0a48e851f163de47078f8300862b0c0bd40018046004403184c50036003c0108025025a00542618097029602040418001046e121c115822f025e01ac0a440258042073400d908b01ea0092010c02300c6073400784c3003601040dc84c500921a740c08083010200440968997004201e410082d51c3a0462024c041010601a4031803b00920b3c0cf855903361a240e6800f0036130c0408487098a06e400a40498046130c0418157039a003c00d849f098a02040088123009201040dc8015025a121c0e48ab9045e18040a4824f00d501062c2806280370044041851b068e01040d681170035010603e80828037018c007808300f6006c166808100820d1c08e84c503b20f0400a401b8106006c03ec167065e01ea00dc0830046020402083470a3600440e681ad098a006a03dc063001e00ec041834701023b7428d801100d202942628dbb032d) (q (ReplayFast.packedGroup 4 0x441c4808b057e02140328073032a0162002c001000e00a427581c123b600cc004808b09c1000e000800f000e00441c4802909d6013c00280031c0a267c89b808b00ae16b400b82bf1db20064010808501320194100827c8007000401484eb002a004400183790015000e0008005010600a4275800703c2003c093801100660e9c025800d0006457421981bf1572050c140822b119a04bc0094015800200140088029006614b409d84eb0cba1382009c06b04f9001600080290066009c30281ab1a5e075400281c9016a08aa002c0010c0a001c01484eb009e020c0138011073a15540028d2f035600cc009865d0cbe154c0cd869f00ae019c194809e80270004697800f004e00a400381e1024e13ac019807503ee048405780b70172004c41e836d036a024a002c001001e049c01484eb006613541c0801503ee004c41e81f0800700040148007001e049c001801f0009001e000802909d6004400d800717da00cc05480270056009428e909f034245fc09d93c4805700a400784a5094e03e44b28030804b00040198011003600a4275800717da02a4012805700a6003c013802b035a1a741a3899900ee454469780668057000458a897f006e46dc4ac4025800200a4275800f0066492c0308377252e00d40d4400780660f140008011000e) (ReplayFast.packedGroup 1 0x23000200a40b28001000e003c0148011000a000c84f813b090e0784093801d0002001c007802909d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33875 : (runProg 6 (evenMask 217) (s33875,get4 s33875 0) p33875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h79 h82 h84 h91 h96 h100 h108 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7695,(R u1 Z4 1)⟩,⟨Z882,Z5013,Z882,Z882⟩,⟨Z1905,Z5794,Z1905,Z1905⟩,⟨(R u126 Z2806 126),Z6934,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z268,(R Z4254 u91 91),Z268,Z268⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2055,Z6406,Z2055,Z2055⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7077,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4464 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1365,(R Z5462 u91 91),Z1365,Z1365⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6752 u68 68),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3437,Z7219,Z3437,Z3437⟩⟩,⟨⟨Z663,(R Z4662 u120 120),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5632 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u82 82),(R (R Z6836 u68 68) u111 111),(R Z2612 u82 82),(R Z2612 u82 82)⟩,⟨Z3663,Z7424,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7752,(R u65 Z26 65)⟩,⟨(R u84 Z1003 84),(R Z5048 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5855,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,Z6974,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z305 7),Z4306,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5342 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6562,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7120,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4504 u100 100) u120 120),Z486,Z486⟩,⟨Z1461,(R Z5504 u91 91),Z1461,Z1461⟩,⟨Z2408,(R Z6770 u68 68),Z2408,Z2408⟩,⟨Z3493,Z7265,Z3493,Z3493⟩⟩,⟨⟨Z692,Z4702,Z692,Z692⟩,⟨(R Z1759 u100 100),(R (R Z5660 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2649,(R Z6863 u68 68),Z2649,Z2649⟩,⟨Z3710,Z7469,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R Z7820 u111 111),(R u1 Z42 1)⟩,⟨Z1054,(R Z5220 u91 91),Z1054,Z1054⟩,⟨Z1972,(R Z6006 u68 68),Z1972,Z1972⟩,⟨(R Z2901 u54 54),(R Z7028 u111 111),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4364 u91 91),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z5377,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2173 108),(R Z6714 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z547 12),(R Z4544 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1498 u125 125),(R (R Z5591 u96 96) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2498 108),(R (R Z6793 u68 68) u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3534,Z7297,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,(R Z5700 u100 100),Z1803,Z1803⟩,⟨Z2671,Z6888,Z2671,Z2671⟩,⟨Z3753,(R Z7552 u82 82),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4214,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5256 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6178 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4439 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1317,(R (R Z5428 u91 91) u120 120),Z1317,Z1317⟩,⟨(R Z2241 u111 111),(R Z6732 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3375,Z7192,Z3375,Z3375⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨Z1614,(R Z5611 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2551 121),(R Z6813 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7356,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4977,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1834,Z5748,Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),Z6906,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3799,Z7605,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7713,(R u1 Z13 1)⟩,⟨Z917,(R Z5018 u120 120),Z917,Z917⟩,⟨Z1919,Z5818,Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z6939,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,(R Z4268 u100 100),Z288,Z288⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z6430,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u64 Z3089 64),(R Z7084 u82 82),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4475 u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u12 Z1397 12),(R Z5476 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6756 u68 68),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3445,Z7227,Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4667,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z5636 u96 96),Z1712,Z1712⟩,⟨Z2623,(R Z6841 u68 68),Z2623,Z2623⟩,⟨Z3671,Z7437,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3967,Z7768,(R u65 Z30 65)⟩,⟨(R u84 (R Z1018 u82 82) 84),Z5197,(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1954,(R Z5866 u120 120),Z1954,Z1954⟩,⟨(R u127 Z2869 127),Z6980,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4322 u91 91) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5346 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z6618 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7130,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),Z4514,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1474,(R (R Z5518 u96 96) u120 120),Z1474,Z1474⟩,⟨(R Z2425 u63 63),(R Z6774 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,Z7270,Z3501,Z3501⟩⟩,⟨⟨Z699,(R Z4712 u120 120),Z699,Z699⟩,⟨Z1763,(R (R Z5669 u100 100) u120 120),Z1763,Z1763⟩,⟨Z2656,(R Z6868 u68 68),Z2656,Z2656⟩,⟨Z3716,(R Z7486 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R Z7830 u111 111),(R u65 Z66 65)⟩,⟨Z1064,(R Z5236 u96 96),Z1064,Z1064⟩,⟨Z1976,(R Z6026 u68 68),Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4411 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z6718 u68 68),Z2187,Z2187⟩,⟨Z3327,Z7161,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z552 12),Z4555,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u126 Z1544 126),(R (R (R Z5595 u96 96) u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),(R (R Z6797 u68 68) u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩,⟨⟨Z758,(R Z4937 u91 91),Z758,Z758⟩,⟨(R Z1814 u100 100),Z5710,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6892,Z2678,Z2678⟩,⟨Z3760,Z7578,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5265 u120 120),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6206,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7061,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4446 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u82 82),(R (R Z5433 u91 91) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2280 108),(R Z6737 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,Z7196,Z3382,Z3382⟩⟩,⟨⟨Z632,Z4598,Z632,Z632⟩,⟨Z1659,(R Z5615 u96 96),Z1659,Z1659⟩,⟨Z2576,(R Z6819 u68 68),Z2576,Z2576⟩,⟨Z3596,Z7372,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z4984 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5765 u120 120),Z1871,Z1871⟩,⟨Z2748,Z6912,Z2748,Z2748⟩,⟨Z3806,Z7633,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z7742,(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z5026 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,Z5830,Z1923,Z1923⟩,⟨Z2828,(R Z6952 u82 82),Z2828,Z2828⟩⟩,⟨⟨Z293,Z4278,Z293,Z293⟩,⟨(R u7 Z1146 7),(R (R Z5314 u91 91) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R u108 Z3117 108),Z7097,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z459,(R Z4486 u100 100),Z459,Z459⟩,⟨(R u12 Z1404 12),(R (R Z5485 u91 91) u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2384 126),(R (R Z6761 u68 68) u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨Z682,Z4679,Z682,Z682⟩,⟨Z1729,(R Z5643 u96 96),Z1729,Z1729⟩,⟨Z2634,(R Z6846 u68 68),Z2634,Z2634⟩,⟨Z3677,Z7448,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),Z7801,(R u65 Z34 65)⟩,⟨Z1023,(R Z5205 u120 120),Z1023,Z1023⟩,⟨Z1960,(R Z5962 u68 68),Z1960,Z1960⟩,⟨Z2885,Z6990,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),(R Z4339 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,(R Z5350 u96 96),Z1198,Z1198⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6646,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7140,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4527,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨(R u64 Z2462 64),(R Z6782 u68 68),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3517,Z7276,Z3517,Z3517⟩⟩,⟨⟨Z703,(R Z4722 u120 120),Z703,Z703⟩,⟨Z1768,(R (R Z5684 u100 100) u120 120),Z1768,Z1768⟩,⟨Z2660,(R (R Z6875 u68 68) u111 111),Z2660,Z2660⟩,⟨Z3722,(R Z7505 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨Z1073,(R Z5241 u96 96),Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z7045,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4424 u96 96) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u91 91),Z5395,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2212 u44 44),(R Z6722 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,(R Z7170 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z560 12),Z4563,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1553,(R Z5601 u96 96),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R (R (R Z6803 u68 68) u82 82) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7322,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z770 12),Z4946,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,Z5723,Z1819,Z1819⟩,⟨Z2694,Z6896,Z2694,Z2694⟩,⟨Z3778,Z7591,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5274 u120 120),Z1116,Z1116⟩,⟨Z2041,Z6330,Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z7069,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z410,(R Z4454 u96 96),Z410,Z410⟩,⟨Z1347,(R (R Z5437 u91 91) u96 96),Z1347,Z1347⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6742 u68 68),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3388,(R Z7203 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R Z647 u79 79),Z4616,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1674 1),(R (R Z5622 u96 96) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6823 u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,Z7383,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z4989 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5776 u120 120),Z1893,Z1893⟩,⟨Z2758,Z6922,Z2758,Z2758⟩,⟨Z3821,Z7647,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7747,(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5039 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R Z5844 u120 120),Z1931,Z1931⟩,⟨(R Z2850 u63 63),Z6962,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z297,Z4294,Z297,Z297⟩,⟨(R u71 Z1161 71),(R Z5325 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z6530,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z7108,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z476,(R Z4496 u100 100),Z476,Z476⟩,⟨(R u12 Z1413 12),(R (R Z5496 u91 91) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u126 Z2391 126),(R Z6766 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,Z7252,Z3458,Z3458⟩⟩,⟨⟨Z687,Z4688,Z687,Z687⟩,⟨Z1755,(R Z5648 u96 96),Z1755,Z1755⟩,⟨Z2644,(R Z6857 u68 68),Z2644,Z2644⟩,⟨Z3691,Z7463,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,Z7810,(R u1 Z38 1)⟩,⟨Z1046,(R Z5211 u91 91),Z1046,Z1046⟩,⟨Z1966,(R Z5986 u68 68),Z1966,Z1966⟩,⟨(R u64 Z2895 64),Z7003,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4350 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),Z5366,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2163 108),Z6682,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7149 u111 111),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z519,Z4534,Z519,Z519⟩,⟨Z1490,(R (R Z5587 u96 96) u100 100),Z1490,Z1490⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6787 u68 68),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3527,(R Z7284 u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R Z4922 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z5694 u100 100),Z1787,Z1787⟩,⟨Z2666,Z6884,Z2666,Z2666⟩,⟨Z3739,(R Z7539 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5247 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6130,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7050 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4431 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5412 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2223 108),(R Z6726 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3357,Z7181,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4575,Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5606 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),(R Z6808 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z7337,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z777 12),Z4950,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1825,(R Z5735 u120 120),Z1825,Z1825⟩,⟨(R (R Z2713 u100 100) u120 120),Z6901,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3786,Z7596,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z247,(R Z4244 u120 120),Z247,Z247⟩,⟨(R Z1125 u82 82),Z5283,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2049,(R Z6370 u82 82),Z2049,Z2049⟩,⟨(R u57 Z3034 57),Z7073,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4460 u96 96) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,(R (R Z5441 u91 91) u96 96),Z1361,Z1361⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6748 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R Z7210 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z652,Z4642,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5627 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6831 u68 68),Z2607,Z2607⟩,⟨Z3649,(R Z7409 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),Z5002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5783 u120 120),Z1899,Z1899⟩,⟨(R Z2769 u125 125),Z6926,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3825,Z7667,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,Z7705,(R u1 Z6 1)⟩,⟨(R Z885 u20 20),Z5015,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1909,Z5798,Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z6936,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,(R Z4262 u96 96),Z269,Z269⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6410,Z2058,Z2058⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7079 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4471 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1366,(R Z5466 u91 91),Z1366,Z1366⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6753 u68 68),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3439,Z7220,Z3439,Z3439⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4663 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5633 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6837 u68 68),Z2613,Z2613⟩,⟨Z3665,Z7432,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,Z7754,(R u65 Z27 65)⟩,⟨(R u84 Z1005 84),Z5052,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5857 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z6975,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4308,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5343 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z6566,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z3255 127),Z7121,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4506 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5506 u91 91) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2412,(R Z6771 u68 68),Z2412,Z2412⟩,⟨Z3495,Z7266,Z3495,Z3495⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨(R Z1760 u100 100),(R Z5661 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2651,(R Z6864 u68 68),Z2651,Z2651⟩,⟨Z3712,(R Z7471 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R Z7824 u111 111),(R u1 Z43 1)⟩,⟨Z1056,(R Z5232 u120 120),Z1056,Z1056⟩,⟨Z1973,(R Z6010 u68 68),Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z7037,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4371 u96 96),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5378,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2175 108),(R Z6715 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3322,(R Z7155 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z548 12),Z4547,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1533 126),(R (R Z5592 u96 96) u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6794 u68 68) u82 82),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3545,Z7298,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),Z4930,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R (R Z5702 u100 100) u120 120),Z1805,Z1805⟩,⟨Z2672,Z6889,Z2672,Z2672⟩,⟨Z3754,(R Z7559 u82 82),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4215,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5258,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6190,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7058,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4442 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1326,(R Z5429 u91 91),Z1326,Z1326⟩,⟨(R u108 Z2269 108),(R Z6733 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩,⟨⟨Z621,Z4590,Z621,Z621⟩,⟨(R u64 Z1615 64),(R Z5612 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2556,(R (R Z6815 u68 68) u111 111),Z2556,Z2556⟩,⟨Z3593,Z7357,Z3593,Z3593⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4979 u96 96) u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1837,(R Z5750 u120 120),Z1837,Z1837⟩,⟨(R (R Z2743 u54 54) u61 61),Z6909,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z7607,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,Z7718,(R u1 Z14 1)⟩,⟨Z932,Z5019,Z932,Z932⟩,⟨Z1920,Z5819,Z1920,Z1920⟩,⟨(R Z2821 u120 120),Z6940,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z289,Z4274,Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5307 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6442,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7085 u82 82),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4477 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1398,(R (R Z5478 u91 91) u120 120),Z1398,Z1398⟩,⟨(R u126 Z2377 126),(R Z6757 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z7231,Z3446,Z3446⟩⟩,⟨⟨Z679,Z4668,Z679,Z679⟩,⟨Z1723,(R Z5638 u96 96),Z1723,Z1723⟩,⟨Z2629,(R Z6842 u68 68),Z2629,Z2629⟩,⟨Z3672,Z7442,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,Z7769,(R u65 Z31 65)⟩,⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),Z5198,(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,⟨Z1955,(R Z5869 u120 120),Z1955,Z1955⟩,⟨(R Z2874 u120 120),Z6981,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4330 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5347 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6622,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7131,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z491,Z4515,Z491,Z491⟩,⟨Z1475,(R Z5519 u96 96),Z1475,Z1475⟩,⟨(R Z2426 u63 63),(R Z6777 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,Z7272,Z3503,Z3503⟩⟩,⟨⟨Z700,Z4714,Z700,Z700⟩,⟨(R Z1764 u100 100),(R Z5670 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2657,(R Z6869 u68 68),Z2657,Z2657⟩,⟨Z3718,(R Z7491 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u120 120),(R Z7834 u111 111),(R u65 Z68 65)⟩,⟨Z1067,(R Z5237 u96 96),Z1067,Z1067⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4416,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5387 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6719 u68 68),Z2189,Z2189⟩,⟨Z3328,(R Z7164 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z554 12),Z4558,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u126 Z1545 126),(R (R Z5596 u96 96) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),(R (R Z6798 u68 68) u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7302,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z759 12),(R Z4939 u96 96),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1815 u100 100),Z5712,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6893,Z2680,Z2680⟩,⟨Z3763,Z7588,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5266,Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z6214,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7063,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4447 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u82 82),(R (R Z5434 u91 91) u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6738 u68 68),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3384,Z7197,Z3384,Z3384⟩⟩,⟨⟨Z635,Z4602,Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5617 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6820 u68 68),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3610,Z7375,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z4985 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z5766,Z1873,Z1873⟩,⟨Z2749,Z6915,Z2749,Z2749⟩,⟨Z3808,Z7636,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7743,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z5027,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,(R Z5832 u120 120),Z1924,Z1924⟩,⟨Z2832,(R Z6957 u82 82),Z2832,Z2832⟩⟩,⟨⟨Z294,Z4283,Z294,Z294⟩,⟨(R u7 Z1148 7),(R Z5317 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6506,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),Z7100,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z465,(R Z4487 u100 100),Z465,Z465⟩,⟨(R u12 Z1406 12),(R Z5486 u91 91),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u126 Z2386 126),(R Z6762 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨Z683,(R Z4683 u120 120),Z683,Z683⟩,⟨Z1743,(R (R Z5644 u96 96) u120 120),Z1743,Z1743⟩,⟨Z2640,(R Z6849 u68 68),Z2640,Z2640⟩,⟨Z3679,Z7451,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z35,(R Z4071 u96 96),Z7803,Z35⟩,⟨Z1032,Z5206,Z1032,Z1032⟩,⟨Z1961,(R Z5970 u68 68),Z1961,Z1961⟩,⟨(R u64 Z2886 64),Z6993,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4342 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R (R Z5360 u100 100) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6650,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7145,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4530,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1484,(R Z5569 u120 120),Z1484,Z1484⟩,⟨Z2463,(R Z6783 u68 68),Z2463,Z2463⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩,⟨⟨Z704,(R Z4723 u120 120),Z704,Z704⟩,⟨Z1771,(R Z5685 u100 100),Z1771,Z1771⟩,⟨Z2661,(R Z6876 u68 68),Z2661,Z2661⟩,⟨Z3733,(R Z7510 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z5243 u96 96),Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z6094,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4426 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5399,Z1288,Z1288⟩,⟨(R Z2213 u44 44),(R Z6723 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,Z7172,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z563 12),Z4566,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1554,(R Z5602 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2538 121),(R (R Z6804 u68 68) u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z7323,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z771 12),Z4947,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1821,Z5725,Z1821,Z1821⟩,⟨(R u84 Z2696 84),(R Z6898 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3780,Z7592,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4239,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5275,Z1118,Z1118⟩,⟨Z2042,Z6342,Z2042,Z2042⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R (R Z5438 u91 91) u96 96),Z1349,Z1349⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6743 u68 68),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3390,(R Z7204 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z649 u79 79),Z4623,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1675 1),(R Z5623 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2589,(R Z6824 u68 68),Z2589,Z2589⟩,⟨Z3644,Z7386,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R Z4997 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨Z2761,Z6923,Z2761,Z2761⟩,⟨Z3822,Z7660,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7748,(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z5847 u120 120),Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z6965,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z298,(R Z4302 u120 120),Z298,Z298⟩,⟨(R u71 Z1163 71),Z5331,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6534,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7111,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z483,(R Z4499 u100 100),Z483,Z483⟩,⟨(R u84 Z1435 84),(R Z5497 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2393 126),(R Z6767 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z7255,Z3488,Z3488⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨Z1756,(R (R Z5650 u96 96) u120 120),Z1756,Z1756⟩,⟨Z2645,(R Z6858 u68 68),Z2645,Z2645⟩,⟨Z3696,(R Z7465 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R Z7815 u111 111),(R u1 Z39 1)⟩,⟨Z1049,(R Z5214 u91 91),Z1049,Z1049⟩,⟨Z1968,(R Z5990 u68 68),Z1968,Z1968⟩,⟨(R u64 Z2896 64),Z7009,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4358 u91 91) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1220 84),Z5371,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2164 108),Z6686,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4539,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R Z1495 u125 125),(R (R Z5588 u96 96) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2491 108),(R Z6788 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3530,Z7285,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),(R Z4924 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5695 u100 100) u120 120),Z1788,Z1788⟩,⟨Z2667,Z6885,Z2667,Z2667⟩,⟨Z3741,(R Z7541 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4204 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5249 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6142,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7051,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4434 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5413,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2224 108),(R (R Z6728 u68 68) u111 111),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3359,(R Z7188 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4578 u120 120),Z609,Z609⟩,⟨(R u127 Z1594 127),(R Z5608 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),(R Z6810 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7347,Z3575,Z3575⟩⟩,⟨⟨Z799,(R Z4956 u91 91),Z799,Z799⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨Z2719,Z6902,Z2719,Z2719⟩,⟨Z3787,Z7598,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z263,Z4246,Z263,Z263⟩,⟨Z1126,Z5285,Z1126,Z1126⟩,⟨Z2052,(R Z6374 u82 82),Z2052,Z2052⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7074,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4461 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1362,(R (R (R Z5451 u91 91) u100 100) u120 120),Z1362,Z1362⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6749 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,(R Z7213 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z653,Z4644,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5628 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u82 82),(R Z6832 u68 68),(R Z2608 u82 82),(R Z2608 u82 82)⟩,⟨Z3651,Z7413,Z3651,Z3651⟩⟩,⟨⟨(R Z859 u82 82),Z5006,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1900,Z5784,Z1900,Z1900⟩,⟨(R Z2770 u125 125),Z6927,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3827,Z7668,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,Z7707,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z5016,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R Z5799 u120 120),Z1911,Z1911⟩,⟨(R u126 Z2815 126),Z6937,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R Z4263 u96 96),Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6418,Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z7080,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R Z4472 u100 100),Z436,Z436⟩,⟨Z1394,(R (R Z5470 u91 91) u120 120),Z1394,Z1394⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6754 u68 68),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4664 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5634 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6839 u68 68),Z2619,Z2619⟩,⟨Z3666,Z7434,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R Z7760 u111 111),(R u65 Z28 65)⟩,⟨(R u84 Z1014 84),(R Z5054 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1951,Z5858,Z1951,Z1951⟩,⟨(R u127 Z2866 127),Z6976,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4318 u91 91) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5344 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7123,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4507 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5511 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,(R Z6772 u68 68),Z2423,Z2423⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z695,(R Z4710 u120 120),Z695,Z695⟩,⟨(R Z1761 u100 100),(R Z5665 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,(R (R Z6866 u68 68) u111 111),Z2652,Z2652⟩,⟨Z3713,Z7472,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,Z7825,(R u1 Z44 1)⟩,⟨Z1058,Z5233,Z1058,Z1058⟩,⟨Z1974,(R (R Z6018 u68 68) u111 111),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z7038,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4383,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5379 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),(R Z6716 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z549 12),Z4548,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 Z1535 126),(R (R Z5593 u96 96) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R (R Z6795 u68 68) u82 82),Z2507,Z2507⟩,⟨Z3546,Z7299,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4934 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R Z5703 u100 100),Z1808,Z1808⟩,⟨Z2674,Z6890,Z2674,Z2674⟩,⟨Z3756,Z7568,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4218,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5259,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6194,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7059,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4443 u96 96),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1336 u82 82),(R (R (R Z5431 u91 91) u96 96) u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2271 108),(R (R Z6734 u68 68) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨Z625,Z4594,Z625,Z625⟩,⟨Z1623,(R Z5613 u96 96),Z1623,Z1623⟩,⟨Z2560,(R Z6816 u68 68),Z2560,Z2560⟩,⟨Z3594,Z7360,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z4981 u96 96),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1839 u44 44),(R Z5758 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6910,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,Z7613,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7739,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5021,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1921,(R Z5820 u120 120),Z1921,Z1921⟩,⟨Z2825,Z6941,Z2825,Z2825⟩⟩,⟨⟨Z290,Z4275,Z290,Z290⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6446,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u108 Z3105 108),(R Z7088 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4478 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1400 12),(R Z5479 u91 91),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u126 Z2380 126),(R Z6758 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z7240,Z3447,Z3447⟩⟩,⟨⟨Z680,Z4674,Z680,Z680⟩,⟨Z1724,(R (R Z5640 u96 96) u120 120),Z1724,Z1724⟩,⟨Z2632,(R Z6843 u68 68),Z2632,Z2632⟩,⟨Z3674,Z7445,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4059,Z7798,(R u65 Z32 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5199,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z1956,(R Z5954 u68 68),Z1956,Z1956⟩,⟨(R u64 Z2883 64),Z6985,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4331 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1186,(R Z5348 u96 96),Z1186,Z1186⟩,⟨Z2131,Z6626,Z2131,Z2131⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7132,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4518,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1476,(R (R Z5529 u100 100) u120 120),Z1476,Z1476⟩,⟨(R Z2427 u63 63),(R (R Z6779 u68 68) u82 82),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩,⟨⟨Z701,Z4715,Z701,Z701⟩,⟨Z1765,(R (R Z5677 u100 100) u120 120),Z1765,Z1765⟩,⟨Z2658,(R (R Z6871 u68 68) u111 111),Z2658,Z2658⟩,⟨Z3719,(R Z7492 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4111 u120 120),Z7835,(R u65 Z70 65)⟩,⟨Z1070,(R Z5239 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6034,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7042,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4422 u96 96) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z6720 u68 68),Z2200,Z2200⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z557 12),Z4559,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1546 126),(R Z5598 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),(R (R Z6799 u68 68) u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7305,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z764 12),Z4941,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1816 u100 100),(R Z5714 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2683,Z6894,Z2683,Z2683⟩,⟨Z3775,Z7589,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4230,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z5268,Z1110,Z1110⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4450 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1340 u82 82),(R (R Z5435 u91 91) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6740 u68 68),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3385,(R Z7199 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z644,(R Z4610 u120 120),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5618 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6821 u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z4986 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z5770,Z1876,Z1876⟩,⟨Z2755,Z6919,Z2755,Z2755⟩,⟨Z3809,Z7641,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7745 u111 111),(R u65 Z19 65)⟩,⟨Z943,Z5029,Z943,Z943⟩,⟨Z1925,(R Z5835 u120 120),Z1925,Z1925⟩,⟨Z2838,Z6959,Z2838,Z2838⟩⟩,⟨⟨Z295,Z4286,Z295,Z295⟩,⟨(R u7 Z1149 7),(R Z5318 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z7102,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z472,(R Z4491 u100 100),Z472,Z472⟩,⟨Z1407,(R Z5490 u91 91),Z1407,Z1407⟩,⟨(R u126 Z2388 126),(R Z6764 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z7250,Z3455,Z3455⟩⟩,⟨⟨Z684,(R Z4684 u120 120),Z684,Z684⟩,⟨Z1744,(R Z5645 u96 96),Z1744,Z1744⟩,⟨Z2642,(R Z6850 u68 68),Z2642,Z2642⟩,⟨Z3689,Z7461,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4072 u96 96),Z7806,(R u1 Z36 1)⟩,⟨Z1041,(R (R Z5209 u91 91) u96 96),Z1041,Z1041⟩,⟨Z1962,(R (R Z5974 u68 68) u82 82),Z1962,Z1962⟩,⟨(R u64 Z2887 64),Z6995,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4343 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),(R Z5361 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6654,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7146,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4531,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1485,Z5575,Z1485,Z1485⟩,⟨(R u64 Z2464 64),(R Z6785 u68 68),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3521,(R Z7280 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4724 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z5690 u100 100) u120 120),Z1773,Z1773⟩,⟨Z2663,(R (R Z6881 u68 68) u111 111),Z2663,Z2663⟩,⟨Z3737,(R Z7515 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4196 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,(R (R Z5244 u96 96) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z6114 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z7047,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4427 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1290,(R Z5400 u120 120),Z1290,Z1290⟩,⟨(R u108 Z2217 108),(R Z6724 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3352,Z7173,Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4570,(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨Z1556,(R Z5603 u96 96),Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R Z6806 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7326,Z3570,Z3570⟩⟩,⟨⟨Z773,Z4948,Z773,Z773⟩,⟨Z1822,Z5730,Z1822,Z1822⟩,⟨(R u84 Z2701 84),Z6899,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3782,(R Z7594 u111 111),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4242 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u82 82),Z5277,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2044,(R Z6350 u82 82),Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z7071,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4458 u96 96) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R (R Z5439 u91 91) u96 96),Z1355,Z1355⟩,⟨Z2295,(R (R Z6745 u68 68) u111 111),Z2295,Z2295⟩,⟨Z3410,(R Z7207 u82 82),Z3410,Z3410⟩⟩,⟨⟨Z650,(R Z4638 u120 120),Z650,Z650⟩,⟨(R u65 Z1689 65),(R Z5625 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2592,(R (R Z6826 u68 68) u111 111),Z2592,Z2592⟩,⟨Z3645,Z7387,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4999 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R Z5780 u120 120),Z1895,Z1895⟩,⟨(R Z2766 u125 125),Z6924,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3823,Z7662,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7749,(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z5044 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5850 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z6971,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4303 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R Z5340 u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6542,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),Z7113,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z484,(R (R Z4502 u100 100) u120 120),Z484,Z484⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R Z5500 u91 91) u120 120),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u126 Z2394 126),(R Z6768 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,Z7258,Z3489,Z3489⟩⟩,⟨⟨Z690,(R Z4699 u120 120),Z690,Z690⟩,⟨Z1757,(R Z5656 u100 100),Z1757,Z1757⟩,⟨Z2646,(R (R Z6860 u68 68) u111 111),Z2646,Z2646⟩,⟨Z3707,Z7466,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,Z7817,(R u1 Z40 1)⟩,⟨Z1051,(R Z5215 u91 91),Z1051,Z1051⟩,⟨Z1969,(R Z5998 u68 68),Z1969,Z1969⟩,⟨Z2897,Z7017,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4359 u91 91) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5375,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u108 Z2166 108),Z6710,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4542 u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1496 u125 125),(R (R Z5589 u96 96) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2493 108),(R (R Z6790 u68 68) u111 111),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z4925 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5696 u100 100),Z1790,Z1790⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,⟨Z3750,(R Z7547 u82 82),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5250 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6150,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7053,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4435 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5415 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R Z6729 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3372,Z7189,Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z4579 u120 120),Z615,Z615⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5609 u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 Z2548 121),(R Z6811 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7354,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4963 u91 91) u120 120),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1830,Z5741,Z1830,Z1830⟩,⟨Z2735,(R Z6903 u82 82),Z2735,Z2735⟩,⟨Z3789,Z7599,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z266,Z4247,Z266,Z266⟩,⟨(R Z1127 u82 82),(R Z5289 u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2053,(R Z6382 u82 82),Z2053,Z2053⟩,⟨(R u121 Z3046 121),Z7075,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4462 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5452 u91 91) u100 100),Z1363,Z1363⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6750 u68 68) u82 82),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z7217,Z3430,Z3430⟩⟩,⟨⟨Z654,Z4651,Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R Z5629 u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u82 82),(R Z6833 u68 68),(R Z2610 u82 82),(R Z2610 u82 82)⟩,⟨Z3656,Z7415,Z3656,Z3656⟩⟩,⟨⟨Z869,Z5010,Z869,Z869⟩,⟨Z1902,(R Z5786 u120 120),Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z6930,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3829,Z7673,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3839,Z7712,(R u1 Z12 1)⟩,⟨(R Z888 u20 20),Z5017,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1914,(R Z5814 u120 120),Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z6938,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4266 u100 100),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6422,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3071,(R Z7083 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4474 u100 100),Z440,Z440⟩,⟨Z1395,(R Z5471 u91 91),Z1395,Z1395⟩,⟨(R Z2346 u125 125),(R Z6755 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,Z7225,Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4666,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R (R Z5635 u96 96) u120 120),Z1706,Z1706⟩,⟨Z2620,(R Z6840 u68 68),Z2620,Z2620⟩,⟨Z3670,Z7436,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3963 u120 120),Z7761,(R u65 Z29 65)⟩,⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),(R Z5196 u100 100),(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,⟨Z1953,(R Z5860 u120 120),Z1953,Z1953⟩,⟨(R u127 Z2868 127),Z6977,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4319 u91 91) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R Z5345 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7126,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4508 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2424 u63 63),(R Z6773 u68 68),(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3500,(R Z7269 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z696,(R Z4711 u120 120),Z696,Z696⟩,⟨(R Z1762 u100 100),(R Z5667 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,(R Z6867 u68 68),Z2655,Z2655⟩,⟨Z3715,Z7481,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,Z7826,(R u1 Z45 1)⟩,⟨Z1060,(R (R Z5235 u96 96) u100 100),Z1060,Z1060⟩,⟨Z1975,(R Z6022 u68 68),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7039 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4391,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),Z5380,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,(R (R Z6717 u68 68) u82 82),Z2180,Z2180⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z551 12),Z4554,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1536 126),(R (R Z5594 u96 96) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R (R Z6796 u68 68) u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7300,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),(R (R Z5705 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2677,Z6891,Z2677,Z2677⟩,⟨Z3757,Z7569,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z194,Z4220,Z194,Z194⟩,⟨Z1104,Z5261,Z1104,Z1104⟩,⟨(R u71 Z2016 71),Z6202,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7060,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4444 u96 96),Z387,Z387⟩,⟨Z1337,(R (R Z5432 u91 91) u96 96),Z1337,Z1337⟩,⟨(R u108 Z2274 108),(R Z6735 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨Z631,Z4595,Z631,Z631⟩,⟨(R u64 Z1626 64),(R (R Z5614 u96 96) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2563,(R Z6818 u68 68),Z2563,Z2563⟩,⟨Z3595,Z7364,Z3595,Z3595⟩⟩,⟨⟨Z811,(R Z4983 u96 96),Z811,Z811⟩,⟨(R Z1844 u44 44),Z5759,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2746,Z6911,Z2746,Z2746⟩,⟨Z3805,Z7618,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7741,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5025,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,Z5826,Z1922,Z1922⟩,⟨Z2826,Z6944,Z2826,Z2826⟩⟩,⟨⟨Z292,Z4276,Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5310 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6486,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u108 Z3107 108),(R Z7090 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4484 u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1401,(R Z5481 u91 91),Z1401,Z1401⟩,⟨(R u126 Z2382 126),(R Z6759 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,Z7241,Z3449,Z3449⟩⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨Z1726,(R Z5641 u96 96),Z1726,Z1726⟩,⟨Z2633,(R (R Z6845 u68 68) u111 111),Z2633,Z2633⟩,⟨Z3675,Z7446,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4060,(R Z7800 u111 111),(R u65 Z33 65)⟩,⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),Z5201,(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,⟨Z1957,(R Z5958 u68 68),Z1957,Z1957⟩,⟨Z2884,Z6987,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z318 71),(R Z4334 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R (R Z5349 u96 96) u120 120),Z1197,Z1197⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7135,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4526,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1479,(R Z5530 u100 100),Z1479,Z1479⟩,⟨Z2454,(R Z6780 u68 68),Z2454,Z2454⟩,⟨Z3506,(R Z7275 u111 111),Z3506,Z3506⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨Z1767,(R Z5680 u100 100),Z1767,Z1767⟩,⟨Z2659,(R Z6872 u68 68),Z2659,Z2659⟩,⟨Z3721,(R Z7502 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4112 u120 120),(R Z7846 u111 111),(R (R Z87 u68 68) u82 82)⟩,⟨Z1072,(R Z5240 u96 96),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z7043,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4423 u96 96) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5394 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z6721 u68 68),Z2207,Z2207⟩,⟨Z3337,Z7166,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z558 12),Z4562,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1547 u96 96),(R Z5600 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2524 57),(R (R Z6800 u68 68) u82 82),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,(R Z7314 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z769 12),Z4943,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1817,Z5715,Z1817,Z1817⟩,⟨(R Z2691 u20 20),Z6895,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3776,Z7590,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨Z2036,Z6322,Z2036,Z2036⟩,⟨(R u57 Z3020 57),(R Z7068 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4451 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R (R Z5436 u91 91) u96 96),Z1346,Z1346⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6741 u68 68),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3386,Z7200,Z3386,Z3386⟩⟩,⟨⟨(R Z646 u79 79),Z4614,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5621 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6822 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,Z7381,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4988 u96 96) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R Z5771 u120 120),Z1879,Z1879⟩,⟨Z2757,Z6920,Z2757,Z2757⟩,⟨Z3818,Z7646,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7746,(R u65 Z20 65)⟩,⟨(R u84 Z944 84),Z5036,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1928,(R Z5840 u120 120),Z1928,Z1928⟩,⟨(R Z2849 u63 63),Z6961,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z296,Z4292,Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5324 u91 91) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z7107,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z473,(R Z4492 u100 100),Z473,Z473⟩,⟨(R u12 Z1410 12),(R (R Z5491 u91 91) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2390 126),(R (R Z6765 u68 68) u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,Z7251,Z3456,Z3456⟩⟩,⟨⟨Z686,Z4687,Z686,Z686⟩,⟨Z1746,(R (R Z5647 u96 96) u120 120),Z1746,Z1746⟩,⟨Z2643,(R Z6856 u68 68),Z2643,Z2643⟩,⟨Z3690,Z7462,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4076 u100 100),(R Z7809 u111 111),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5210 u91 91) u100 100),Z1044,Z1044⟩,⟨Z1963,(R Z5978 u68 68),Z1963,Z1963⟩,⟨Z2888,Z6996,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),(R Z4346 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),Z5363,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6666,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7147,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4532,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1487,(R Z5584 u120 120),Z1487,Z1487⟩,⟨(R u64 Z2474 64),(R Z6786 u68 68),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3524,Z7281,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z4921,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z5693 u100 100),Z1779,Z1779⟩,⟨Z2665,(R Z6883 u68 68),Z2665,Z2665⟩,⟨Z3738,(R Z7520 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4202 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5245 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6126,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4430 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5409 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2219 108),(R Z6725 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z571 12) u44 44),Z4574,(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1564,(R (R Z5605 u96 96) u120 120),Z1564,Z1564⟩,⟨(R u121 Z2542 121),(R Z6807 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7336,Z3572,Z3572⟩⟩,⟨⟨Z774,(R Z4949 u120 120),Z774,Z774⟩,⟨Z1824,Z5734,Z1824,Z1824⟩,⟨(R u84 Z2707 84),Z6900,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3783,Z7595,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u82 82),(R Z5282 u120 120),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2047,(R Z6358 u82 82),Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z7072,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4459 u96 96) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R (R Z5440 u91 91) u96 96) u120 120),Z1358,Z1358⟩,⟨Z2310,(R Z6746 u68 68),Z2310,Z2310⟩,⟨Z3417,(R Z7208 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u79 79),(R Z4639 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1692 65),(R Z5626 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z6827 u68 68),Z2598,Z2598⟩,⟨Z3647,Z7390,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R Z5000 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z6925,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3824,Z7665,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7751 u111 111),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z5045,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5854 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,Z6972,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z304 7),(R Z4304 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5341 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6550,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z7118,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z485,(R (R Z4503 u100 100) u120 120),Z485,Z485⟩,⟨Z1447,(R (R Z5503 u91 91) u120 120),Z1447,Z1447⟩,⟨Z2402,(R Z6769 u68 68),Z2402,Z2402⟩,⟨Z3491,Z7263,Z3491,Z3491⟩⟩,⟨⟨Z691,(R Z4700 u120 120),Z691,Z691⟩,⟨Z1758,(R Z5658 u100 100),Z1758,Z1758⟩,⟨Z2647,(R Z6861 u68 68),Z2647,Z2647⟩,⟨Z3708,Z7468,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,Z7818,(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5219 u91 91) u120 120),Z1053,Z1053⟩,⟨Z1971,(R Z6002 u68 68),Z1971,Z1971⟩,⟨(R u64 Z2898 64),Z7022,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4362 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨Z2171,(R Z6713 u68 68),Z2171,Z2171⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4543 u120 120),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R Z1497 u125 125),(R (R Z5590 u96 96) u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2495,(R Z6791 u68 68),Z2495,Z2495⟩,⟨Z3533,Z7295,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z5699 u100 100) u120 120),Z1791,Z1791⟩,⟨Z2669,(R Z6887 u82 82),Z2669,Z2669⟩,⟨Z3752,(R Z7550 u82 82),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5255 u100 100) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6162,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4438 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1315,(R Z5425 u91 91),Z1315,Z1315⟩,⟨Z2235,(R Z6731 u68 68),Z2235,Z2235⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1611,(R Z5610 u96 96),Z1611,Z1611⟩,⟨(R u121 Z2550 121),(R Z6812 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7355,Z3589,Z3589⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4964 u91 91),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z6905,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3795,Z7603,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R Z1128 u82 82),Z5290,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2054,(R Z6394 u82 82),Z2054,Z2054⟩,⟨(R u121 Z3047 121),Z7076,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4463 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z5457 u91 91),Z1364,Z1364⟩,⟨Z2339,(R Z6751 u68 68),Z2339,Z2339⟩,⟨Z3433,Z7218,Z3433,Z3433⟩⟩,⟨⟨Z657,Z4659,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5630 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u82 82),(R Z6834 u68 68),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3661,Z7416,Z3661,Z3661⟩⟩,⟨⟨Z881,Z5012,Z881,Z881⟩,⟨Z1903,(R Z5793 u120 120),Z1903,Z1903⟩,⟨(R u126 Z2803 126),Z6931,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3830,Z7692,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33875 ok33875)
