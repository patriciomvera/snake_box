import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s33975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102258474123275) (lf 57349) (lf 57349)) (node (lf 10805780625) (lf 7822239228152575868956) (lf 10805780625) (lf 10805780625)) (node (lf 1477224663142154248) (lf 8633913996089433210934) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3260675) (lf 1044926382947483668) (lf 3260675) (lf 3260675))) (node (node (lf 42334217707533) (lf 1035930175722176519) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 1026915279751708712) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965201) (lf 954873079682203720) (lf 7583965201) (lf 7583965201)) (node (lf 3506485) (lf 6494001599448057430048) (lf 3506485) (lf 3506485))) (node (node (lf 12013723795) (lf 128652189499498) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 918828887084269612) (lf 97318457409680) (lf 97318457409680)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3441009) (lf 1071984265803972646) (lf 3441009) (lf 3441009))) (node (node (lf 119309428007061) (lf 8412616101106624823320) (lf 119309428007061) (lf 119309428007061)) (node (lf 1432179320012849198) (lf 918834384642424884) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027)) (lf 900805696441352220))) (node (node (node (lf 1335431) (lf 125353386082356) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 7527172387765978988572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668971721) (lf 119858982223926) (lf 128107668971721) (lf 128107668971721)) (node (lf 3293453) (lf 972886381095862292) (lf 3293453) (lf 3293453))) (node (node (lf 1187979) (lf 117661167050824) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 8053489704) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 109959216758856) (lf 14295916691) (lf 14295916691)) (node (lf 3260743) (lf 1044939577892519968) (lf 3260743) (lf 3260743))) (node (node (lf 117108525703317) (lf 8633778871607937433624) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 819749698234925100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195719848542244) (lf 7305586267904576503816) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359103) (lf 972886382974910512) (lf 3359103) (lf 3359103))) (node (node (lf 102815008792731) (lf 1035947771264024600) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 102262634922036) (lf 1450145) (lf 1450145)) (node (lf 13503521126143666995246) (lf 7674539165976971395084) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 85769960259595))) (node (node (node (lf 188423) (lf 837769595577647158) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 918820093944234012) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 8486421110491804434490) (lf 129207314800843) (lf 129207314800843)) (node (lf 3326231) (lf 1044926383081701398) (lf 3326231) (lf 3326231))) (node (node (lf 1140957193) (lf 112158239719435) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 119860189790248) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 1026937270790029396) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178833) (lf 1044931881579446308) (lf 3178833) (lf 3178833))) (node (node (lf 118208171548823) (lf 6862963498122637312024) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 900814490990870572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135805726957799) (lf 1044925282630533128) (lf 135805726957799) (lf 135805726957799)) (node (lf 83572212269080) (lf 127557308973136) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 15944730714125) (lf 1026906483658653724) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576643) (lf 112157702848564) (lf 15369576643) (lf 15369576643)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091)) (lf 116557292929064))) (node (node (node (lf 110511187435657) (lf 100063611633675) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981531652230) (lf 8634103132980131954716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 8634103149472806371386) (lf 14027432077) (lf 14027432077)) (node (lf 3260711) (lf 972891878788300822) (lf 3260711) (lf 3260711))) (node (node (lf 14026940553) (lf 14630715399) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 128657222615080) (lf 12819226795) (lf 12819226795)) (node (lf 119311307448473) (lf 125358956216420) (lf 119311307448473) (lf 119311307448473)) (node (lf 3424613) (lf 855785095410728998) (lf 3424613) (lf 3424613))) (node (node (lf 1261025489527668744) (lf 83570937200664) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816351084699) (lf 1026940573351444524) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076843046387410583718) (lf 1071957875511640072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 83571944390680) (lf 1071975472529522768) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 12819112095) (lf 774704905331245084) (lf 12819112095) (lf 12819112095)) (node (lf 12027736542807803314182) (lf 128657491050548) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974903) (lf 7305604288900155785236) (lf 974903) (lf 974903)) (lf 837764098019508268)))) (node (node (node (node (lf 548869) (lf 109960491499572) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 819740901605031964) (lf 2885984291) (lf 2885984291)) (node (lf 15638012103) (lf 8486403093894271664182) (lf 15638012103) (lf 15638012103)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017446539126980612) (lf 1053944576715079738) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361715875) (lf 94566053412904) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912791199944) (lf 1053959973971509320) (lf 114912791199944) (lf 114912791199944)) (node (lf 3522871) (lf 1044926383752790048) (lf 3522871) (lf 3522871))) (node (node (lf 7748434236364146507923) (lf 702645107438092312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1026915279751774252) (lf 12550856883) (lf 12550856883)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3359091) (lf 118759605223466) (lf 3359091) (lf 3359091))) (node (node (lf 119309428007049) (lf 900803496411463704) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 1053942375476805684) (lf 12819292335) (lf 12819292335)) (node (lf 130857656139946) (lf 7010429357724455305228) (lf 130857656139946) (lf 130857656139946)) (lf 119857236639751))) (node (node (node (lf 1597579) (lf 128651921014836) (lf 1597579) (lf 1597579)) (node (lf 24741763391493) (lf 8412616103305648078876) (lf 24741763391493) (lf 24741763391493)) (node (lf 8560262142083443769480) (lf 1053942376416755766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3244303) (lf 127557845549076) (lf 3244303) (lf 3244303))) (node (node (lf 1695889) (lf 1026930675263766600) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 900822184887795752) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 8634031101774372962380) (lf 14698569923) (lf 14698569923)) (node (lf 3424585) (lf 972891879459389472) (lf 3424585) (lf 3424585))) (node (node (lf 116558702747794) (lf 83566373699608) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 963872586381869100) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241445) (lf 5903651732698609958920) (lf 15638241445) (lf 15638241445)) (node (lf 3473791) (lf 127557845778480) (lf 3473791) (lf 3473791))) (node (node (lf 120409073885339) (lf 1026904285978066968) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570617411) (lf 119860189790260) (lf 5570617411) (lf 5570617411)) (node (lf 131407344877742) (lf 7305631306099873546252) (lf 131407344877742) (lf 131407344877742)) (lf 3489988619))) (node (node (node (lf 1237127) (lf 117659959091254) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 954848890426392604) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058123378647646346) (lf 963886880972767290) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3195163) (lf 1044931880639922198) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 14631485575) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 119860458258472) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415255) (lf 116556286525524) (lf 135804250415255) (lf 135804250415255)) (node (lf 3424597) (lf 972886382169604132) (lf 3424597) (lf 3424597))) (node (node (lf 118209782210711) (lf 774702706307989528) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8486421102795223040044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805324288167) (lf 972868788104249352) (lf 135805324288167) (lf 135805324288167)) (node (lf 837753097467133959) (lf 130857454469230) (lf 837753097467133959) (lf 837753097467133959))) (node (node (lf 1946329101) (lf 85769960357916) (lf 1946329101) (lf 1946329101)) (node (lf 14295867593) (lf 1035944469373550644) (lf 14295867593) (lf 14295867593)) (node (lf 2023651) (lf 972886380558991372) (lf 2023651) (lf 2023651)) (lf 128649974317063))) (node (node (node (lf 109961364447366) (lf 918836587625283642) (lf 109961364447366) (lf 109961364447366)) (node (lf 26940786663433) (lf 1035913683719208988) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 1035930176393625658) (lf 16040730831) (lf 16040730831)) (node (lf 3162411) (lf 7305631313796454940698) (lf 3162411) (lf 3162411))) (node (node (lf 7674638256168252833928) (lf 1035953265466703883) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 128657491050536) (lf 16040583343) (lf 16040583343)) (node (lf 119311374549144) (lf 126458467909734) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359079) (lf 118759605190694) (lf 3359079) (lf 3359079))) (node (node (lf 119307280507029) (lf 7379535382582227583000) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816283967642) (lf 119858311135276) (lf 102816283967642) (lf 102816283967642)) (node (lf 128108541542600) (lf 972886380290555912) (lf 128108541542600) (lf 128108541542600)) (lf 774704900767711239)) (node (node (lf 855771900802187414) (lf 900805692213329948) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127007486189767) (lf 1053967664244621364) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577650871) (lf 7305631310497920057364) (lf 16577650871) (lf 16577650871)) (lf 119858310512651)))) (node (node (node (node (lf 286731) (lf 116557292929076) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 7822257242551085383708) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 981896881167237174) (lf 119310502125705) (lf 119310502125705)) (node (lf 3227913) (lf 891813891221798932) (lf 3227913) (lf 3227913))) (node (node (lf 112711552868493) (lf 102263910432826) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 112155286732840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912791167120) (lf 1053962172994764872) (lf 114912791167120) (lf 114912791167120)) (node (lf 3244351) (lf 7674638256163890004000) (lf 3244351) (lf 3244351))) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 94566053478444) (lf 12550824083) (lf 12550824083)) (node (lf 15504007363) (lf 6493920521460625080328) (lf 15504007363) (lf 15504007363)) (node (lf 3424633) (lf 855785096081817648) (lf 3424633) (lf 3424633))) (node (node (lf 7969822186296669536392) (lf 918817894384107544) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819308705) (lf 918836583665713204) (lf 12819308705) (lf 12819308705)) (node (lf 1957999) (lf 972858892767887372) (lf 1957999) (lf 1957999)) (lf 1035913685262712860))) (node (node (node (lf 873787397950750854) (lf 7516618763) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 55528088969221) (lf 900805695434719260) (lf 55528088969221) (lf 55528088969221)) (node (lf 1486246156249423882) (lf 8412616119798322495546) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 3195157) (lf 7305631311597431685142) (lf 3195157) (lf 3195157))) (node (node (lf 1302663) (lf 109960491827272) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1026922976333217832) (lf 97318390292621) (lf 97318390292621)) (node (lf 22817710162) (lf 1053962173263200332) (lf 22817710162) (lf 22817710162)) (node (lf 3195211) (lf 7674593222366639472676) (lf 3195211) (lf 3195211))) (node (node (lf 10256632912558071889926) (lf 954846689523728408) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669479) (lf 8633913990591875072044) (lf 135802102669479) (lf 135802102669479)) (node (lf 61029808136231) (lf 828750301493461000) (lf 61029808136231) (lf 61029808136231)) (node (lf 109960223064075) (lf 118760007991358) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 6862900449933387776138) (lf 774704900767809564) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1859779) (lf 109958679560244) (lf 1859779) (lf 1859779)) (node (lf 1076488969238724782) (lf 1044925282898968588) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 100059182333963))) (node (node (node (lf 40133852209157) (lf 1026920779927552054) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952419553286) (lf 117658214072348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182524299550794) (lf 119861130248250) (lf 182524299550794) (lf 182524299550794)) (node (lf 3211553) (lf 118759605059606) (lf 3211553) (lf 3211553))) (node (node (lf 5436088337) (lf 126458468032614) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 112158239719464) (lf 4228243495) (lf 4228243495)) (node (lf 972895731106496662) (lf 14631485552) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3318163) (lf 127557845680164) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551489900678) (lf 900803493190074392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341803) (lf 8486457131592242069548) (lf 4228341803) (lf 4228341803)) (node (lf 127008828350631) (lf 972874285662470152) (lf 127008828350631) (lf 127008828350631)) (node (lf 954846692946640920) (lf 1044946177512521798) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 88521223348365) (lf 7379472334386467536924) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561924391106) (lf 14631485492) (lf 116561924391106) (lf 116561924391106)) (node (lf 1859763) (lf 127557845483532) (lf 1859763) (lf 1859763)) (lf 9060679720))) (node (node (node (lf 221195) (lf 954865381221548043) (lf 221195) (lf 221195)) (node (lf 1333091880732491784) (lf 85769960947740) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1071971074416656582) (lf 102262635364410) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3309867) (lf 1044928582373425178) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 125351842578443) (lf 1812127763) (lf 1812127763)) (node (lf 62125695639569) (lf 1053968763756265512) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698561690) (lf 8634112179761805312100) (lf 14698561690) (lf 14698561690)) (node (lf 3391851) (lf 1044939578295173158) (lf 3391851) (lf 3391851))) (node (node (lf 101715094462601) (lf 981886983549173784) (lf 101715094462601) (lf 101715094462601)) (node (lf 483357) (lf 8634112148975479734316) (lf 483357) (lf 483357)) (node (lf 15638249672) (lf 8781587002582412951560) (lf 15638249672) (lf 15638249672)) (lf 85765396856839)) (node (node (lf 2214797329) (lf 119857236836380) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 126451354222644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 25233924214) (lf 6125057704176870785044) (lf 25233924214) (lf 25233924214)) (lf 1053936877918584843)))) (node (node (node (node (lf 548899) (lf 14630838324) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8486340029205837201436) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 954863184077553718) (lf 14027399305) (lf 14027399305)) (node (lf 3178765) (lf 1071957876316946452) (lf 3178765) (lf 3178765))) (node (node (lf 918828891648401546) (lf 102263910498362) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 125351036878888) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 8634112164368642523208) (lf 5704933395) (lf 5704933395)) (node (lf 3547567) (lf 936849888300892192) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 963856092365029400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 8412535047308448284716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8634112179769926238370) (lf 1044916486537379848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539321) (lf 127555698294832) (lf 3539321) (lf 3539321))) (node (node (lf 10404224881745549475850) (lf 8634031073187070640152) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564833) (lf 1026922976333217844) (lf 1564833) (lf 1564833)) (node (lf 7584211047) (lf 7674521151578461880332) (lf 7584211047) (lf 7584211047)) (lf 85769423388683))) (node (node (node (lf 1409392645) (lf 8053489675) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 8412634117704157593628) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 7822338323837052616762) (lf 120410282221763) (lf 120410282221763)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 1026932871938015243) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 102262634922024) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564368595) (lf 112158240014412) (lf 14564368595) (lf 14564368595)) (node (lf 3391821) (lf 1044928583044513828) (lf 3391821) (lf 3391821))) (node (node (lf 87421443301523) (lf 1053925882802274328) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 7822320301741961707564) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400238163494748198) (lf 972865489569316872) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 83571943735320) (lf 127556637884486) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 8043618172539877081226) (lf 900805692213231644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 119860458258484) (lf 14161633475) (lf 14161633475)) (node (lf 1657386792661942320) (lf 1044928581433901068) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109960223064104))) (node (node (node (lf 79790579942186610048679940) (lf 1053942377691824182) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 1053962170041974812) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524299550732) (lf 1026940574290968634) (lf 182524299550732) (lf 182524299550732)) (node (lf 3227941) (lf 7674737329858134196246) (lf 3227941) (lf 3227941))) (node (node (lf 11879456909) (lf 128657491288170) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 116556286296104) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 125358687846500) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145))) (node (node (lf 13745439023113) (lf 1026904284635496472) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834533905444192282) (lf 1026938374328188972) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135805189808295) (lf 909828288926007304) (lf 135805189808295) (lf 135805189808295)) (node (lf 1053925884748972056) (lf 1071984267951456326) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 86321998758028) (lf 981879287236100124) (lf 86321998758028) (lf 86321998758028)) (node (lf 125358554317000) (lf 14362214452) (lf 125358554317000) (lf 125358554317000)) (node (lf 991351) (lf 7674521155976508391444) (lf 991351) (lf 991351)) (lf 94561490010123))) (node (node (node (lf 1269899) (lf 117660227559482) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 900814488306286632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 8486421118188385828936) (lf 7583965261) (lf 7583965261)) (node (lf 3244337) (lf 6125057710773940551712) (lf 3244337) (lf 3244337))) (node (node (lf 10403094675) (lf 126453166243942) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 128650914381864) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 663585) (lf 1053968764695822438) (lf 663585) (lf 663585)) (node (lf 3285391) (lf 1044949473899970598) (lf 3285391) (lf 3285391))) (node (node (lf 101715631349909) (lf 837753101091291160) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423169371576303644) (lf 1053936878858616876) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1630363545429098570) (lf 5534689831825006821388) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 837755296490422279)) (node (node (lf 10805829785) (lf 85769423585308) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489704943750) (lf 8053981236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 210014640652350) (lf 6494001592850987663380) (lf 210014640652350) (lf 210014640652350)) (lf 100064618266676))))) (node (node (node (node (node (lf 90117) (lf 102263909990452) (lf 90117) (lf 90117)) (node (lf 725166411895472272) (lf 981884784794320924) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 180325276262408) (lf 837769593765707830) (lf 180325276262408) (lf 180325276262408)) (node (lf 3318163) (lf 8781397857995132813332) (lf 3318163) (lf 3318163))) (node (node (lf 42334217805837) (lf 1035930177937129530) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 1035922479140667432) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226405969936) (lf 119861130362952) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3522869) (lf 828753601639006240) (lf 3522869) (lf 3522869))) (node (node (lf 14161207443) (lf 128650914381835) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 954857684640104492) (lf 1466419) (lf 1466419)) (node (lf 6778806339) (lf 5903588682303826657288) (lf 6778806339) (lf 6778806339)) (node (lf 3457393) (lf 972874287944171562) (lf 3457393) (lf 3457393))) (node (node (lf 101715631349897) (lf 8486403077401597247512) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325111) (lf 954863182198259764) (lf 12819325111) (lf 12819325111)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419)) (lf 900805696709787676))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 8634103147273783115830) (lf 119311039013001) (lf 119311039013001)) (node (lf 3326221) (lf 7674755343157132083220) (lf 3326221) (lf 3326221))) (node (node (lf 1187975) (lf 117661166534667) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 918834384642424872) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 981901280690208844) (lf 14698602707) (lf 14698602707)) (node (lf 3293511) (lf 972886381901168672) (lf 3293511) (lf 3293511))) (node (node (lf 85772108734610) (lf 702645112269930520) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437512780695877238806) (lf 7379535393577343860780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 23891583012) (lf 7674521149379438624776) (lf 23891583012) (lf 23891583012)) (node (lf 3383707) (lf 1044946176036126768) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 119856968892440) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954111648) (lf 918844280247222324) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407411994831) (lf 972862191302819852) (lf 131407411994831) (lf 131407411994831)) (lf 85771236081692))) (node (node (node (lf 319495) (lf 900819985864507399) (lf 319495) (lf 319495)) (node (lf 15302230181) (lf 8412670146501176623132) (lf 15302230181) (lf 15302230181)) (node (lf 129207314768067) (lf 8633995063081749282874) (lf 129207314768067) (lf 129207314768067)) (node (lf 3408153) (lf 1044928582104989718) (lf 3408153) (lf 3408153))) (node (node (lf 2214731789) (lf 117661972357204) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1053952271081603112) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748119) (lf 8634112170965712289876) (lf 119311441748119) (lf 119311441748119)) (node (lf 3342673) (lf 936849888569327652) (lf 3342673) (lf 3342673))) (node (node (lf 118209782161559) (lf 7379472332187444281368) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 963882481986666540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777095) (lf 828753600028393480) (lf 131407277777095) (lf 131407277777095)) (node (lf 819738698689216519) (lf 1071971072872398928) (lf 819738698689216519) (lf 819738698689216519))) (node (node (lf 18143888187405) (lf 1035913683047612444) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867587) (lf 112158239719476) (lf 14295867587) (lf 14295867587)) (node (lf 811059) (lf 118759604977676) (lf 811059) (lf 811059)) (lf 14362402856))) (node (node (node (lf 83572548509830) (lf 100064887242806) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486322024707295297670) (lf 1026906484464451612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 1026922977138868282) (lf 114362968260748) (lf 114362968260748)) (node (lf 3309863) (lf 1044949472826228758) (lf 3309863) (lf 3309863))) (node (node (lf 11879587985) (lf 14630838392) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 14362214440) (lf 16040452267) (lf 16040452267)) (node (lf 119311374647496) (lf 125358956281956) (lf 119311374647496) (lf 119311374647496)) (node (lf 3457381) (lf 891813892429758502) (lf 3457381) (lf 3457381))) (node (node (lf 88520954929301) (lf 7822239225953552613400) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155454634) (lf 1035947772606201900) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076870068535266164902) (lf 972881982243979272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83572212826136) (lf 1071984268622544976) (lf 83572212826136) (lf 83572212826136))) (node (node (lf 10671579287) (lf 774704905868115996) (lf 10671579287) (lf 10671579287)) (node (lf 1468229558448218118) (lf 14630649908) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986798647) (lf 7674539170375017906196) (lf 7986798647) (lf 7986798647)) (lf 900814492534374444)))) (node (node (node (node (lf 155655) (lf 112155286732807) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 819740902141902876) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 8633977046484216512566) (lf 13490512009) (lf 13490512009)) (node (lf 3547567) (lf 972874286467776532) (lf 3547567) (lf 3547567))) (node (node (lf 81000834017453136398098442) (lf 102262098051079) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167055019) (lf 100059182432296) (lf 129205167055019) (lf 129205167055019)) (node (lf 941365585509941392) (lf 117661166862408) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3391803) (lf 7305676353091263610912) (lf 3391803) (lf 3391803))) (node (node (lf 1220629) (lf 6346382606463792283672) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 127555698245674) (lf 3252619) (lf 3252619))) (node (node (lf 6789122479188201341064) (lf 963882480644489240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292319) (lf 100063074762804) (lf 12819292319) (lf 12819292319)) (node (lf 130857655943338) (lf 7305577262904345001996) (lf 130857655943338) (lf 130857655943338)) (lf 119857237549084))) (node (node (node (lf 1335443) (lf 128649974415371) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 8486403079600620503068) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 7527172404258653405242) (lf 1663051) (lf 1663051)) (node (lf 3260687) (lf 1071975468502990868) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 1035937874518523976) (lf 1302667) (lf 1302667)) (node (lf 3288702989) (lf 918836583665713192) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1026938376475672652) (lf 14698569875) (lf 14698569875)) (node (lf 3457353) (lf 1044949473497317408) (lf 3457353) (lf 3457353))) (node (node (lf 116558702772373) (lf 837753097467265048) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015777091751) (lf 981886984891351084) (lf 105015777091751) (lf 105015777091751)) (node (lf 127558718603428) (lf 6051252706886319079432) (lf 127558718603428) (lf 127558718603428)) (node (lf 83571943604235) (lf 1071984266475061296) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 120407194820755) (lf 1035911484695953432) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630403) (lf 1026930672914726964) (lf 1630403) (lf 1630403)) (node (lf 1076488969238724782) (lf 7674566187574735667212) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9328558120))) (node (node (node (lf 1368199) (lf 119858981683207) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 954848890963263516) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8634031091878768312378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3244315) (lf 855785094336987158) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 128657222885482) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1035940071326973992) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 125358957052004) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473749) (lf 1044946175230820388) (lf 3473749) (lf 3473749))) (node (node (lf 6715326495144419672198) (lf 774702706844860440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 918828889500385324) (lf 12416639129) (lf 12416639129)) (node (lf 128108608413863) (lf 1044926382142177288) (lf 128108608413863) (lf 128108608413863)) (node (lf 837753102634795032) (lf 1044943977952362558) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 88521223397525) (lf 774704901304713244) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609417) (lf 1053958868151468084) (lf 15369609417) (lf 15369609417)) (node (lf 2023635) (lf 1044943974596919308) (lf 2023635) (lf 2023635)) (lf 128649974317067))) (node (node (node (lf 900803498022609030) (lf 918836583665713163) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786647049) (lf 1035913684256079900) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 1035930176930496570) (lf 13893198023) (lf 13893198023)) (node (lf 3195179) (lf 7674566195271317061658) (lf 3195179) (lf 3195179))) (node (node (lf 1204243) (lf 1035953267949748324) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 14630649896) (lf 1450033) (lf 1450033)) (node (lf 119311240331416) (lf 128657491099754) (lf 119311240331416) (lf 119311240331416)) (node (lf 3424615) (lf 127555698212902) (lf 3424615) (lf 3424615))) (node (node (lf 88520954929289) (lf 7527109335172172431384) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 8486529189186280128556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638249700) (lf 7674755336560062316552) (lf 15638249700) (lf 15638249700)) (lf 774704906874748956)) (node (node (lf 1318945) (lf 918820090991247388) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 125351842578484) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805122822326) (lf 7674566191972782178324) (lf 135805122822326) (lf 135805122822326)) (lf 1026915279751708679)))) (node (node (node (node (lf 548875) (lf 116553870114827) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 963872585308127260) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 918834387058524214) (lf 128106595147913) (lf 128106595147913)) (node (lf 3260681) (lf 936849887495585812) (lf 3260681) (lf 3260681))) (node (node (lf 112711552966797) (lf 102262634921991) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 116553870114856) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912656949392) (lf 119860190117960) (lf 114912656949392) (lf 114912656949392)) (node (lf 3277119) (lf 1044931881311010848) (lf 3277119) (lf 3277119))) (node (node (lf 46732801187861) (lf 7379400274593406222360) (lf 46732801187861) (lf 46732801187861)) (node (lf 837769598262853778) (lf 6863008545114027376684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15504007331) (lf 828743704423596040) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 891813893100847152) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 918817894920978456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564857) (lf 954865381221548084) (lf 1564857) (lf 1564857)) (node (lf 62129856929895) (lf 1044916486805815308) (lf 62129856929895) (lf 62129856929895)) (lf 1053928081825431559))) (node (node (node (lf 872488965) (lf 9329049652) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 7822338307344378200092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246156182241290) (lf 8633977048683239768122) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 3227925) (lf 7674566193072293806102) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 109960223457352) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 1035930175722176552) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647124) (lf 119860458553420) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244363) (lf 972868789983297572) (lf 3244363) (lf 3244363))) (node (node (lf 1252013892092182534) (lf 117657945047064) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135802102669463) (lf 837764096207568940) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427854647335) (lf 7305631303900850290696) (lf 65427854647335) (lf 65427854647335)) (node (lf 112159246352395) (lf 127556101013566) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 8043492070650799079562) (lf 85765396955164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 109959216431156) (lf 13624729795) (lf 13624729795)) (node (lf 62129856716849) (lf 828753600296828940) (lf 62129856716849) (lf 62129856716849)) (lf 102258474024967))) (node (node (node (lf 40134925950981) (lf 1035927979182309430) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811120685952352403462) (lf 117658214137884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 1026938375267713082) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3244321) (lf 127555698081814) (lf 3244321) (lf 3244321))) (node (node (lf 5436219409) (lf 126458467762187) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 119860995194920) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068054) (lf 14631485560) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3408225) (lf 1071975469576732708) (lf 3408225) (lf 3408225))) (node (node (lf 7896026205551422750854) (lf 918817891967991832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959775259) (lf 8634031084182186917932) (lf 3959775259) (lf 3959775259)) (node (lf 135805726941383) (lf 1044931879700398088) (lf 135805726941383) (lf 135805726941383)) (node (lf 117657945825304) (lf 972891882009526342) (lf 117657945825304) (lf 117657945825304))) (node (node (lf 720662262378037388) (lf 7527046286976412385308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358017413314) (lf 125358687682612) (lf 125358017413314) (lf 125358017413314)) (node (lf 1728691) (lf 1071984264059142156) (lf 1728691) (lf 1728691)) (lf 9329115176))) (node (node (node (lf 352267) (lf 117660226895879) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 94561490010152) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7822338331533634011208) (lf 1712209) (lf 1712209)) (node (lf 3391789) (lf 127555698114586) (lf 3391789) (lf 3391789))) (node (node (lf 3422740499) (lf 1053968763756265483) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 126451354222632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698496154) (lf 1035953266137808996) (lf 14698496154) (lf 14698496154)) (node (lf 3441003) (lf 7674737338654227218470) (lf 3441003) (lf 3441003))) (node (node (lf 119307280507017) (lf 8412553050711841521688) (lf 119307280507017) (lf 119307280507017)) (node (lf 434221) (lf 1035922479812231212) (lf 434221) (lf 434221)) (node (lf 15638233288) (lf 127557845450760) (lf 15638233288) (lf 15638233288)) (lf 85770967089180)) (node (node (lf 1297054836503805968) (lf 1026906483658752028) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486430125394151096454) (lf 126451891093556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3080313) (lf 6493992585651732906004) (lf 3080313) (lf 3080313)) (lf 94565516541963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630158347) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8633913981795782049820) (lf 15235080355) (lf 15235080355)) (node (lf 15638143177) (lf 117659958902838) (lf 15638143177) (lf 15638143177)) (node (lf 3195149) (lf 1044939577087213588) (lf 3195149) (lf 3195149))) (node (node (lf 918828892453707914) (lf 918844284206678088) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941055131685) (lf 126450682724392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 1035937872975020104) (lf 14430150867) (lf 14430150867)) (node (lf 3162439) (lf 118759605141536) (lf 3162439) (lf 3162439))) (node (node (lf 86321931657363) (lf 981870490874511384) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 5903633718300100444168) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1071957878195994672) (lf 3187075) (lf 3187075))) (node (node (lf 1270030489893355530) (lf 954846691403137048) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12416589985) (lf 1035930175722176564) (lf 12416589985) (lf 12416589985)) (node (lf 7584210991) (lf 1044917586317459468) (lf 7584210991) (lf 7584210991)) (lf 85771236016156))) (node (node (node (lf 2483134469) (lf 9329115188) (lf 2483134469) (lf 2483134469)) (node (lf 11544076450) (lf 8486421093999130017820) (lf 11544076450) (lf 11544076450)) (node (lf 129206375243971) (lf 963882482926190650) (lf 129206375243971) (lf 129206375243971)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 918844280247222312) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916693) (lf 1053962173800071252) (lf 14295916693) (lf 14295916693)) (node (lf 3440973) (lf 828759099465662500) (lf 3440973) (lf 3440973))) (node (node (lf 100615582834835) (lf 83570400231448) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 963880282963378220) (lf 135802505322663) (lf 135802505322663)) (node (lf 131407277777123) (lf 1044923083607244808) (lf 131407277777123) (lf 131407277777123)) (node (lf 83566373568519) (lf 1071965575314260038) (lf 83566373568519) (lf 83566373568519))) (node (node (lf 1286173) (lf 918820090991149084) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1026932871938015284) (lf 15235375299) (lf 15235375299)) (node (lf 202317723467824) (lf 828759097855049740) (lf 202317723467824) (lf 202317723467824)) (lf 112155286634503))) (node (node (node (lf 79791760533807327459983364) (lf 100064618741814) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 119857237327900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432139) (lf 119859250593850) (lf 14027432139) (lf 14027432139)) (node (lf 3309861) (lf 1044943975268007958) (lf 3309861) (lf 3309861))) (node (node (lf 14026940557) (lf 128657491050507) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 14631485480) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764553) (lf 128657222664298) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1035911484024455192) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 1053959972092461100) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870068535266394310) (lf 936849886690279432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 83571944325144) (lf 1044949476315889738) (lf 83571944325144) (lf 83571944325144))) (node (node (lf 87971467526284) (lf 8412490002516081475612) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 14362279988) (lf 1630279) (lf 1630279)) (node (lf 8121147495) (lf 972859992816402452) (lf 8121147495) (lf 8121147495)) (lf 94567328546860))) (node (node (node (lf 1400971) (lf 119859250782266) (lf 1400971) (lf 1400971)) (node (lf 96218878664867) (lf 918828887084204072) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436448785) (lf 918844283200045128) (lf 5436448785) (lf 5436448785)) (node (lf 3309873) (lf 6493992592248802672672) (lf 3309873) (lf 3309873))) (node (node (lf 12013707411) (lf 126451891093515) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 819749693805723692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 23622975520) (lf 126451891175526) (lf 23622975520) (lf 23622975520)) (node (lf 3309935) (lf 8781587019075087368230) (lf 3309935) (lf 3309935))) (node (node (lf 119307817394325) (lf 837753101628162072) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 94566053969964) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098538) (lf 5682263784414951669772) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837755301658050588)) (node (node (lf 88521223381137) (lf 85769960456220) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646665) (lf 7379535399074901999670) (lf 1646665) (lf 1646665)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075)) (lf 100059182432267))))) (node (node (node (node (node (lf 155653) (lf 109960223064116) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8412535038512355262492) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 963880283634466870) (lf 14027399367) (lf 14027399367)) (node (lf 3350935) (lf 972870987932844052) (lf 3350935) (lf 3350935))) (node (node (lf 80999653353768227677749252) (lf 1053944574500093959) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 1053936877918584872) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858317001) (lf 1026938376207237192) (lf 114912858317001) (lf 114912858317001)) (node (lf 3359031) (lf 7305658338692754096160) (lf 3359031) (lf 3359031))) (node (node (lf 12013756563) (lf 128652189565034) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 117659287322668) (lf 3691421747) (lf 3691421747)) (node (lf 7181492323) (lf 828739306377019400) (lf 7181492323) (lf 7181492323)) (node (lf 3482023) (lf 1044931881982099498) (lf 3482023) (lf 3482023))) (node (node (lf 119307817394313) (lf 8633977029991542095896) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325103) (lf 119858981683252) (lf 12819325103) (lf 12819325103)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955)) (lf 954848891969896476))) (node (node (node (lf 1204363) (lf 126452897726516) (lf 1204363) (lf 1204363)) (node (lf 29139809902627) (lf 963880281889636380) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107132035209) (lf 1026920778115612726) (lf 128107132035209) (lf 128107132035209)) (node (lf 3162383) (lf 972891878654083092) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 117661167083592) (lf 1302673) (lf 1302673)) (node (lf 3020251149) (lf 119858981683240) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 8412670172889455689804) (lf 14430134467) (lf 14430134467)) (node (lf 3342663) (lf 1044943975939096608) (lf 3342663) (lf 3342663))) (node (node (lf 954848893111279762) (lf 702645112806801432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091763) (lf 7527109346167288709164) (lf 105015777091763) (lf 105015777091763)) (node (lf 15638241507) (lf 972859992011096072) (lf 15638241507) (lf 15638241507)) (node (lf 3408255) (lf 972891880533131312) (lf 3408255) (lf 3408255))) (node (node (lf 102814874558611) (lf 119856968957976) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 954873077803057204) (lf 1597507) (lf 1597507)) (node (lf 131407411994799) (lf 8781343810401557757964) (lf 131407411994799) (lf 131407411994799)) (lf 3489988615))) (node (node (node (lf 581639) (lf 900819990092513334) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8486457122796149047324) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 918836586081779770) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3490073) (lf 828759098526138390) (lf 3490073) (lf 3490073))) (node (node (lf 3288473613) (lf 119860995612756) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 109958679560232) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 1035944470044786772) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375445) (lf 118759605174308) (lf 3375445) (lf 3375445))) (node (node (lf 100615985488019) (lf 7822194189957278826520) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 981896880496148524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407277777063) (lf 7010510420318724866056) (lf 131407277777063) (lf 131407277777063)) (node (lf 819738704125280280) (lf 15571026104) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 2214830101) (lf 1053928081825529884) (lf 2214830101) (lf 2214830101)) (node (lf 15369609411) (lf 119860995194932) (lf 15369609411) (lf 15369609411)) (node (lf 679987) (lf 127555697999884) (lf 679987) (lf 679987)) (lf 125353654517800))) (node (node (node (lf 900803498022609030) (lf 900822184887795719) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663461) (lf 1026906485001322524) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1026922977675739194) (lf 14027448523) (lf 14027448523)) (node (lf 3457321) (lf 127557845565462) (lf 3457321) (lf 3457321))) (node (node (lf 14027071633) (lf 14630715403) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 125358956118056) (lf 12819226791) (lf 12819226791)) (node (lf 119311374647448) (lf 1053968771272491110) (lf 119311374647448) (lf 119311374647448)) (node (lf 3506533) (lf 909828290939273254) (lf 3506533) (lf 3506533))) (node (node (lf 84122774184073) (lf 819738702581776408) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454618) (lf 1053962171115716652) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870067985174806694) (lf 1044939576281907208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85764591550471) (lf 130857454731374) (lf 85764591550471) (lf 85764591550471))) (node (node (lf 12819095707) (lf 819740897712701468) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558381068294) (lf 14630715444) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577781975) (lf 972862191839690772) (lf 16577781975) (lf 16577781975)) (lf 918828887084204043)))) (node (node (node (node (lf 286727) (lf 112155286732811) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 7379535384781250838556) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035271) (lf 900819988549009462) (lf 128107132035271) (lf 128107132035271)) (node (lf 3178761) (lf 1044931880505704468) (lf 3178761) (lf 3178761))) (node (node (lf 95118293082253) (lf 102263641997370) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 102258474123304) (lf 129205167022243) (lf 129205167022243)) (node (lf 941365585509941392) (lf 117661166927944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178813) (lf 828759099197227040) (lf 3178813) (lf 3178813))) (node (node (lf 29139004497941) (lf 702645108243398680) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 1053936877918650412) (lf 12282388627) (lf 12282388627)) (node (lf 15369789603) (lf 6051198663690790535176) (lf 15369789603) (lf 15369789603)) (node (lf 3375481) (lf 1044943976610185258) (lf 3375481) (lf 3375481))) (node (node (lf 7969714099905612644488) (lf 981896879153971224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 860289795624386718) (lf 100063611633716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129207784521898) (lf 7453151215494289850380) (lf 129207784521898) (lf 129207784521898)) (lf 1026906483658555399))) (node (node (node (lf 1597587) (lf 128652189450292) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 8633977032190565351452) (lf 29139809902597) (lf 29139809902597)) (node (lf 1486229663507824650) (lf 7822320309438543102010) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3293455) (lf 1044919786011836438) (lf 3293455) (lf 3293455))) (node (node (lf 1433739) (lf 1035937872303685643) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 954865381221548072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043744303020015894674) (lf 1026940575498928204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490121) (lf 127557845647392) (lf 3490121) (lf 3490121))) (node (node (lf 1237015) (lf 900803493189976088) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8412553061706957799468) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892455) (lf 6125039683181291503624) (lf 1892455) (lf 1892455)) (node (lf 9060024331) (lf 891817192172601406) (lf 9060024331) (lf 9060024331))) (node (node (lf 120409073901723) (lf 1053925883742339096) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 1035937872303685684) (lf 1663171) (lf 1663171)) (node (lf 131407344681134) (lf 972865489837752332) (lf 131407344681134) (lf 131407344681134)) (lf 100059182333959))) (node (node (node (lf 1630343) (lf 119858982346806) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 119861130002460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 954865383100809274) (lf 1679437) (lf 1679437)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 14362402936) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1053954470104891432) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 126458468679782) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490133) (lf 972891879727824932) (lf 3490133) (lf 3490133))) (node (node (lf 7895918115861830975622) (lf 819738698689445912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416630936) (lf 981901278542725164) (lf 12416630936) (lf 12416630936)) (node (lf 131407143526599) (lf 828759097586614280) (lf 131407143526599) (lf 131407143526599)) (node (lf 837753102903230488) (lf 1044949475510583358) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 88521223397517) (lf 6715389547731715719196) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674953) (lf 116555749425204) (lf 15369674953) (lf 15369674953)) (node (lf 2023603) (lf 972891878117212172) (lf 2023603) (lf 2023603)) (lf 128652189450280))) (node (node (node (lf 1138699) (lf 918836587893719098) (lf 1138699) (lf 1138699)) (node (lf 1333091880732508196) (lf 1053928082228723740) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714443) (lf 1053944574903140410) (lf 16040714443) (lf 16040714443)) (node (lf 3244331) (lf 972865490777276442) (lf 3244331) (lf 3244331))) (node (node (lf 1543675923) (lf 1053967664244621319) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 14630715432) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 128657491165290) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457383) (lf 1071957877524906022) (lf 3457383) (lf 3457383))) (node (node (lf 101715631349911) (lf 7822257240352062128152) (lf 101715631349911) (lf 101715631349911)) (node (lf 483381) (lf 1026915280557473836) (lf 483381) (lf 483381)) (node (lf 128108541542600) (lf 972891877848776712) (lf 128108541542600) (lf 128108541542600)) (lf 774704900767711243)) (node (node (lf 2214830105) (lf 954848888547082268) (lf 2214830105) (lf 2214830105)) (node (lf 127008023044291) (lf 125352379449396) (lf 127008023044291) (lf 127008023044291)) (node (lf 25233924214) (lf 972865490374623252) (lf 25233924214) (lf 25233924214)) (lf 1026915279751708683)))) (node (node (node (node (lf 286739) (lf 14362402868) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 981886983817609244) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 8486457137089800208438) (lf 14564335817) (lf 14564335817)) (node (lf 3293449) (lf 118759605043220) (lf 3293449) (lf 3293449))) (node (node (lf 774704907479523466) (lf 102263642062906) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8633913990596238000266) (lf 14361722920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 119860190183496) (lf 1728595) (lf 1728595)) (node (lf 3309887) (lf 855785095008075808) (lf 3309887) (lf 3309887))) (node (node (lf 46732801122309) (lf 7526974227183351070744) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187605) (lf 7527091331768779194412) (lf 3557187605) (lf 3557187605)) (node (lf 15772442819) (lf 7674512142180183867400) (lf 15772442819) (lf 15772442819)) (node (lf 3473785) (lf 936849889374634032) (lf 3473785) (lf 3473785))) (node (node (lf 7969822190145161560200) (lf 8412670144302153367576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819243169) (lf 117660226895924) (lf 12819243169) (lf 12819243169)) (node (lf 7584211051) (lf 8781316788803793485836) (lf 7584211051) (lf 7584211051)) (lf 1053928083772227612))) (node (node (node (lf 1409359877) (lf 8053489671) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 963882480912924700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 900822187572265018) (lf 120410416455883) (lf 120410416455883)) (node (lf 3293461) (lf 972865490508840982) (lf 3293461) (lf 3293461))) (node (node (lf 1695879) (lf 117661435486284) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1053944574500093992) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 119860458618956) (lf 186922681647124) (lf 186922681647124)) (node (lf 3342667) (lf 1044926384021225508) (lf 3342667) (lf 3342667))) (node (node (lf 1252030384833748998) (lf 119856968302616) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 105015642841255) (lf 837764096744439852) (lf 105015642841255) (lf 105015642841255)) (node (lf 13208400242012121219142) (lf 7453205256490795139080) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 14362402827) (lf 936857586492899398) (lf 14362402827) (lf 14362402827))) (node (node (lf 8043618172539944263818) (lf 819740897712603164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 954875276826345524) (lf 14161600707) (lf 14161600707)) (node (lf 202317723713616) (lf 1044926382410612748) (lf 202317723713616) (lf 202317723713616)) (lf 102263641554984))) (node (node (node (lf 40134926016521) (lf 1053942375476805639) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360931) (lf 1026940572277702684) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920104460) (lf 117660227338298) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3277089) (lf 7305766419586253045782) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 126458468065382) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1053958868151468072) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 1053967671492427876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440993) (lf 1071984265669754916) (lf 3440993) (lf 3440993))) (node (node (lf 1253401) (lf 117657945145368) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 954857687056285740) (lf 34638576115755) (lf 34638576115755)) (node (lf 135805726941351) (lf 855785093397463048) (lf 135805726941351) (lf 135805726941351)) (node (lf 119856969080856) (lf 1044949476047454278) (lf 119856969080856) (lf 119856969080856))) (node (node (lf 87971467575444) (lf 7822194192156302082076) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554284226) (lf 126458199326772) (lf 125358554284226) (lf 125358554284226)) (node (lf 135255098540210) (lf 6493929535256949604372) (lf 135255098540210) (lf 135255098540210)) (lf 94561490010119))) (node (node (node (lf 614411) (lf 117660227526714) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 819749693805658152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 963882483865714760) (lf 5436448841) (lf 5436448841)) (node (lf 3178801) (lf 1044943975536443418) (lf 3178801) (lf 3178801))) (node (node (lf 5570224147) (lf 1053968765970890854) (lf 5570224147) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 126451891093544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410617757850) (lf 1035953266674679908) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457387) (lf 972886382303821862) (lf 3457387) (lf 3457387))) (node (node (lf 119309428007063) (lf 8486340027006813945880) (lf 119309428007063) (lf 119309428007063)) (node (lf 434205) (lf 1035922480349102124) (lf 434205) (lf 434205)) (node (lf 1925227) (lf 1071975467697684488) (lf 1925227) (lf 1925227)) (lf 85765396856843)) (node (node (lf 88521357631641) (lf 1035913683047710748) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466154191170060422) (lf 128650377510964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974959) (lf 7674584206371291693076) (lf 974959) (lf 974959)) (lf 94566053412875)))) (node (node (node (node (lf 1138823) (lf 14630871092) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 837755300114546716) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 1053962171786805302) (lf 14564270217) (lf 14564270217)) (node (lf 3244301) (lf 8781505944386189901844) (lf 3244301) (lf 3244301))) (node (node (lf 385041) (lf 954873081225707592) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 128649974415400) (lf 3288703019) (lf 3288703019)) (node (lf 14698586323) (lf 1035937873511891016) (lf 14698586323) (lf 14698586323)) (node (lf 3211591) (lf 127555698163744) (lf 3211591) (lf 3211591))) (node (node (lf 117108257235091) (lf 8412417942723020161048) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8633895976193365557292) (lf 34638307581975) (lf 34638307581975)) (node (lf 23891583074) (lf 6493929528659879837704) (lf 23891583074) (lf 23891583074)) (node (lf 3219847) (lf 1044939578966261808) (lf 3219847) (lf 3219847))) (node (node (lf 1270046982567772170) (lf 954846691940007960) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1515697) (lf 1053944574500094004) (lf 1515697) (lf 1515697)) (node (lf 7449960551) (lf 828747003226963980) (lf 7449960551) (lf 7449960551)) (lf 85769960259591))) (node (node (node (lf 1105927) (lf 837769590141796359) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 8633995046589074866204) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 981896881435672634) (lf 129207314784459) (lf 129207314784459)) (node (lf 3277079) (lf 7010510428015306260502) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 1053954470104891403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119165653132) (lf 954873077803057192) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564368533) (lf 119860995424340) (lf 14564368533) (lf 14564368533)) (node (lf 3457357) (lf 7674638258362913259556) (lf 3457357) (lf 3457357))) (node (node (lf 118207768879251) (lf 83570937102360) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 981894681472860204) (lf 135801968320663) (lf 135801968320663)) (node (lf 128108608643271) (lf 828752500516749320) (lf 128108608643271) (lf 128108608643271)) (node (lf 83571943833624) (lf 127556906319946) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 18143888236565) (lf 954848888546983964) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758963907) (lf 1035940071326974004) (lf 13758963907) (lf 13758963907)) (node (lf 974947) (lf 972874285930905612) (lf 974947) (lf 974947)) (lf 112155286634507))) (node (node (node (lf 79791760605864921497911300) (lf 100064887177270) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 119857237393436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 119859250659386) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162407) (lf 7674755344256643710998) (lf 3162407) (lf 3162407))) (node (node (lf 10805715081) (lf 14630838384) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 125358687682600) (lf 16040468655) (lf 16040468655)) (node (lf 119311441764505) (lf 1035953273251348580) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375461) (lf 972874287675736102) (lf 3375461) (lf 3375461))) (node (node (lf 18143619751945) (lf 1053925882802372632) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 117659287814188) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394278) (lf 118759604944904) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 83572212760600) (lf 127557845991498) (lf 83572212760600) (lf 83572212760600))) (node (node (lf 10805829787) (lf 8486276978811053899804) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 125358956118068) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121147447) (lf 1044917586854330388) (lf 8121147447) (lf 8121147447)) (lf 837764092583575559))) (node (node (node (lf 1663115) (lf 1026922976333217799) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 954857684640038952) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965257) (lf 8486457146985404858440) (lf 7583965257) (lf 7583965257)) (node (lf 3391797) (lf 7305649331493499338784) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 126453166309478) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 837764092583641132) (lf 11879702701) (lf 11879702701)) (node (lf 1859683) (lf 128650914431082) (lf 1859683) (lf 1859683)) (node (lf 3375473) (lf 127557845696550) (lf 3375473) (lf 3375473))) (node (node (lf 101715094446217) (lf 7527172385566955733016) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341815) (lf 837769590141796404) (lf 4228341815) (lf 4228341815)) (node (lf 1630363545428901930) (lf 5903624713299868942348) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 837755296490422283)) (node (node (lf 10805813401) (lf 6863008536317934354460) (lf 10805813401) (lf 10805813401)) (node (lf 44535120453641) (lf 7527109351664846848054) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195139) (lf 7010510426915794632724) (lf 3195139) (lf 3195139)) (lf 100064886702132))))) (node (node (node (node (node (lf 286725) (lf 109955995041803) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 8412616117599299239990) (lf 14564270279) (lf 14564270279)) (node (lf 3482023) (lf 828759098391920660) (lf 3482023) (lf 3482023))) (node (node (lf 81000833945388945089052676) (lf 1053944576446644282) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 94565516541992) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724066449) (lf 1035945575461994568) (lf 114912724066449) (lf 114912724066449)) (node (lf 3424567) (lf 7674593220167616217120) (lf 3424567) (lf 3424567))) (node (node (lf 14161240211) (lf 8053981195) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 119858310578220) (lf 3959873587) (lf 3959873587)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (node (lf 3506545) (lf 936849888971980842) (lf 3506545) (lf 3506545))) (node (node (lf 119309428072601) (lf 900803495874592792) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325087) (lf 1026920777309929524) (lf 12819325087) (lf 12819325087)) (node (lf 130857656139978) (lf 828743704692031500) (lf 130857656139978) (lf 130857656139978)) (lf 117658214260764))) (node (node (node (lf 1335435) (lf 126453166161972) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 981894680399118364) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906121) (lf 1035927977907241014) (lf 128107668906121) (lf 128107668906121)) (node (lf 3211535) (lf 1044949472692011028) (lf 3211535) (lf 3211535))) (node (node (lf 1433745) (lf 119860190306376) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 100063074762792) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 8486457149184428113996) (lf 14430134419) (lf 14430134419)) (node (lf 3408201) (lf 7674755349754201849888) (lf 3408201) (lf 3408201))) (node (node (lf 116558434312338) (lf 774702701744554008) (lf 116558434312338) (lf 116558434312338)) (node (lf 101717107957927) (lf 7822257251347178405932) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789605) (lf 1044917586049024008) (lf 15369789605) (lf 15369789605)) (node (lf 3441023) (lf 1044949474571059248) (lf 3441023) (lf 3441023))) (node (node (lf 120407060603027) (lf 1026904285441196056) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 117661166534708) (lf 5033746499) (lf 5033746499)) (node (lf 131407344877774) (lf 828750301761896460) (lf 131407344877774) (lf 131407344877774)) (lf 9060122664))) (node (node (node (lf 1122439) (lf 900819985864507403) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 8634031075386093895708) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 918836586618650682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3162395) (lf 7674638250666331865110) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 1035944469373550603) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 109959216431144) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 1053958868554301524) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391829) (lf 127555698196516) (lf 3391829) (lf 3391829))) (node (node (lf 118209782145171) (lf 8412490000317058220056) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 8412634126500250615852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805324288199) (lf 7674593206973476683784) (lf 135805324288199) (lf 135805324288199)) (node (lf 819738698689216523) (lf 130856380727406) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 2214830093) (lf 85769423487004) (lf 2214830093) (lf 2214830093)) (node (lf 15369674947) (lf 1026937269984591924) (lf 15369674947) (lf 15369674947)) (node (lf 1666396739890462770) (lf 1044939576550342668) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126453166161960))) (node (node (node (lf 109960827576454) (lf 900822189384204346) (lf 109960827576454) (lf 109960827576454)) (node (lf 22542605918217) (lf 8634112140179386712092) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 8634112156672061128762) (lf 14027448519) (lf 14027448519)) (node (lf 3522857) (lf 828750302701420570) (lf 3522857) (lf 3522857))) (node (node (lf 14027202705) (lf 14630871160) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 126458467762216) (lf 16040452263) (lf 16040452263)) (node (lf 977398781112287384) (lf 126458467844198) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3539301) (lf 936849888703545382) (lf 3539301) (lf 3539301))) (node (node (lf 101715094462613) (lf 819738703118647320) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155389082) (lf 119858311069740) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108608659657) (lf 7674737322161552801800) (lf 128108608659657) (lf 128108608659657)) (lf 85764591550475)) (node (node (lf 12819095703) (lf 837755296490618908) (lf 12819095703) (lf 12819095703)) (node (lf 118211393167559) (lf 1035953265466703924) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781943) (lf 828750302298767380) (lf 16577781943) (lf 16577781943)) (lf 119858311258156)))) (node (node (node (node (lf 155659) (lf 112159514787892) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 7527109337371195686940) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906183) (lf 963882482657755190) (lf 128107668906183) (lf 128107668906183)) (node (lf 3211529) (lf 855785094202769428) (lf 3211529) (lf 3211529))) (node (node (lf 112710479126669) (lf 102262098051083) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 109955995041832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912791199888) (lf 1026940575230492744) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211583) (lf 7305703374689027883040) (lf 3211583) (lf 3211583))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 94565516607532) (lf 12550824099) (lf 12550824099)) (node (lf 15772475619) (lf 6124985639985762959368) (lf 15772475619) (lf 15772475619)) (node (lf 3408249) (lf 127557845729322) (lf 3408249) (lf 3408249))) (node (node (lf 7969822190145161576596) (lf 8412634115505134338072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308721) (lf 900822184887795764) (lf 12819308721) (lf 12819308721)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1026906483658555403))) (node (node (node (lf 1597603) (lf 9060614196) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 900805694897848348) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328511995280900106) (lf 963880283902902330) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 3326223) (lf 828750302432985110) (lf 3326223) (lf 3326223))) (node (node (lf 1695883) (lf 109960223391816) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 119859250151464) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1035947774753685580) (lf 1744981) (lf 1744981)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443))) (node (node (lf 30238247673875) (lf 918817891967893528) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 8486340038001930223660) (lf 101717107859607) (lf 101717107859607)) (node (lf 56631493189671) (lf 6493974564656153624584) (lf 56631493189671) (lf 56631493189671)) (node (lf 100064618266635) (lf 936853188446388286) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 120409073868947) (lf 83570937692184) (lf 120409073868947) (lf 120409073868947)) (node (lf 1728707) (lf 1053952271081603124) (lf 1728707) (lf 1728707)) (node (lf 131407076245678) (lf 972867688861040652) (lf 131407076245678) (lf 131407076245678)) (lf 100064618266664))) (node (node (node (lf 1122313) (lf 1026920777309929483) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1053959971018719260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 954865383637680186) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178785) (lf 936849887629803542) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 125358956437604) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 112157702848552) (lf 7449468971) (lf 7449468971)) (node (lf 1108004270019068102) (lf 128657491935338) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3539285) (lf 1044949473765752868) (lf 3539285) (lf 3539285))) (node (node (lf 7896026202252887867526) (lf 837753097467363352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 131407143526567) (lf 7674638242969750470664) (lf 131407143526567) (lf 131407143526567)) (node (lf 900803497418096664) (lf 127557845893182) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674957) (lf 116556286296116) (lf 15369674957) (lf 15369674957)) (node (lf 1859795) (lf 1044949472155140108) (lf 1859795) (lf 1859795)) (lf 9329049640))) (node (node (node (lf 106507) (lf 954865384644313146) (lf 106507) (lf 106507)) (node (lf 1333088032240467976) (lf 1053928082765594652) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714439) (lf 1053944575440011322) (lf 16040714439) (lf 16040714439)) (node (lf 3260715) (lf 828753601236353050) (lf 3260715) (lf 3260715))) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 125352379449384) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698561738) (lf 14630715504) (lf 14698561738) (lf 14698561738)) (node (lf 3359083) (lf 972881984257245222) (lf 3359083) (lf 3359083))) (node (node (lf 119307817394327) (lf 963872585039691800) (lf 119307817394327) (lf 119307817394327)) (node (lf 483373) (lf 1026915281094344748) (lf 483373) (lf 483373)) (node (lf 128108541542600) (lf 1044949471886704648) (lf 128108541542600) (lf 128108541542600)) (lf 774704907143184412)) (node (node (lf 2214830097) (lf 117658213580828) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1053968763756265524) (lf 127008023109831) (lf 127008023109831)) (node (lf 25233924214) (lf 1044923084412551188) (lf 25233924214) (lf 25233924214)) (lf 1053936879865249836)))) (node (node (node (node (lf 548883) (lf 14361722891) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8412553052910864777244) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 8634031089679745056822) (lf 15638077641) (lf 15638077641)) (node (lf 3326217) (lf 127555698065428) (lf 3326217) (lf 3326217))) (node (node (lf 918820095555379338) (lf 102262634921995) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8633913991695749628042) (lf 14630158376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933443) (lf 1026930673720262728) (lf 5704933443) (lf 5704933443)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 7822122132363240767512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 981884785868062764) (lf 3557072917) (lf 3557072917)) (node (lf 15772442787) (lf 972858892499451912) (lf 15772442787) (lf 15772442787)) (node (lf 3506553) (lf 118759605272624) (lf 3506553) (lf 3506553))) (node (node (lf 1269787) (lf 8486457120597125791768) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 119859250151476) (lf 1564849) (lf 1564849)) (node (lf 62129856929839) (lf 828744804203675660) (lf 62129856929839) (lf 62129856929839)) (lf 1053928081825431563))) (node (node (node (lf 2483101701) (lf 9060679732) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 981896879422406684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509478091) (lf 900822188109135930) (lf 129206509478091) (lf 129206509478091)) (node (lf 3162391) (lf 1044923084546768918) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 119860458774604) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 102262098051112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 22817710100) (lf 1035940072535146572) (lf 22817710100) (lf 22817710100)) (node (lf 3375437) (lf 972870989006585892) (lf 3375437) (lf 3375437))) (node (node (lf 1252030384766599174) (lf 1026904284635398168) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 13208400242012121219110) (lf 7674566185375712411656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 702645113813434392) (lf 118760544862278) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 8043618171440365453450) (lf 837755296490520604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 117661435002932) (lf 15235342531) (lf 15235342531)) (node (lf 202317723713584) (lf 972870987395973132) (lf 202317723713584) (lf 202317723713584)) (lf 102258474024971))) (node (node (node (lf 40134926082057) (lf 1053942375476805643) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 1035947771532460060) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098199564) (lf 117660227403834) (lf 182524098199564) (lf 182524098199564)) (node (lf 3195173) (lf 8781505945485701529622) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 128657491050503) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 116555749425192) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270018969750) (lf 125358687780964) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3473761) (lf 828755801064947750) (lf 3473761) (lf 3473761))) (node (node (lf 18143619768341) (lf 119856968400920) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 119861130133548) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 1035911486239457304) (lf 127557845958726) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 87971467575436) (lf 963864888726618140) (lf 87971467575436) (lf 87971467575436)) (node (lf 125358554316994) (lf 128657222615092) (lf 125358554316994) (lf 125358554316994)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543)) (lf 94567060111404))) (node (node (node (lf 1155211) (lf 117660226895883) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 837764092583575592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 981896882375196744) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211569) (lf 127557845598234) (lf 3211569) (lf 3211569))) (node (node (lf 10134659219) (lf 126451354222603) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 128650377510952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410617757850) (lf 1053967664647323748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506539) (lf 972891879862042662) (lf 3506539) (lf 3506539))) (node (node (lf 88520954912905) (lf 8633913979596758794264) (lf 88520954912905) (lf 88520954912905)) (node (lf 368669) (lf 1053936878321745964) (lf 368669) (lf 368669)) (node (lf 61030076604459) (lf 1071984263790706696) (lf 61030076604459) (lf 61030076604459)) (lf 85771235524636)) (node (node (lf 10805829789) (lf 1053928081825628188) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489772093574) (lf 128650914381876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909375) (lf 972867689397911572) (lf 909375) (lf 909375)) (lf 94567329103916)))) (node (node (node (node (lf 1204359) (lf 125351036878855) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 837755300651417628) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 119858982158390) (lf 15638012041) (lf 15638012041)) (node (lf 3260685) (lf 7674737328758622568468) (lf 3260685) (lf 3260685))) (node (node (lf 1215997189231296518) (lf 117661166534663) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 26941055131661) (lf 7516618792) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1053952271484534856) (lf 14295916739) (lf 14295916739)) (node (lf 3227975) (lf 7305766425083811184672) (lf 3227975) (lf 3227975))) (node (node (lf 117108525670547) (lf 8486204919017992585240) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 819749697698054188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 195719848542244) (lf 828744803935240200) (lf 195719848542244) (lf 195719848542244)) (node (lf 3416479) (lf 7674737344151785357360) (lf 3416479) (lf 3416479))) (node (node (lf 87421711769747) (lf 117657945636888) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515681) (lf 102262098051124) (lf 1515681) (lf 1515681)) (node (lf 7449960495) (lf 7305604284502109274124) (lf 7449960495) (lf 7449960495)) (lf 85770967646236))) (node (node (node (lf 73735) (lf 837769590141796363) (lf 73735) (lf 73735)) (node (lf 15302172834) (lf 918820093407363100) (lf 15302172834) (lf 15302172834)) (node (lf 120410416439491) (lf 8412634134196832010298) (lf 120410416439491) (lf 120410416439491)) (node (lf 3293463) (lf 7674593214670058078230) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 112157702848523) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 117661166534696) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761551708308) (lf 119860995489876) (lf 118761551708308) (lf 118761551708308)) (node (lf 3490125) (lf 972874287541518372) (lf 3490125) (lf 3490125))) (node (node (lf 100615985504407) (lf 774702702281457688) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 8486403088396713525292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108608643239) (lf 972867688592605192) (lf 128108608643239) (lf 128108608643239)) (node (lf 83566373568523) (lf 118761215950928) (lf 83566373568523) (lf 83566373568523))) (node (node (lf 18143888236557) (lf 119857236738076) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295834819) (lf 1053954470104891444) (lf 14295834819) (lf 14295834819)) (node (lf 974931) (lf 1044931879968833548) (lf 974931) (lf 974931)) (lf 116553870016519))) (node (node (node (lf 79791760605869320014209030) (lf 100064618807350) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 8486529196882861523002) (lf 13758980237) (lf 13758980237)) (node (lf 3227943) (lf 1044946174291296278) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 14630871152) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 126458199326760) (lf 11745452199) (lf 11745452199)) (node (lf 119311441666201) (lf 1053967671760863332) (lf 119311441666201) (lf 119311441666201)) (node (lf 3391845) (lf 1044931881713664038) (lf 3391845) (lf 3391845))) (node (node (lf 1261025489527685128) (lf 83570400329752) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911211163) (lf 117659287879724) (lf 105015911211163) (lf 105015911211163)) (node (lf 8781695141208057757862) (lf 127555697967112) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 83570936971271) (lf 127557846040656) (lf 83570936971271) (lf 83570936971271))) (node (node (lf 10805829783) (lf 8633850931400998748188) (lf 10805829783) (lf 10805829783)) (node (lf 1468213065706651654) (lf 126458467762228) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 974951) (lf 828747003763834900) (lf 974951) (lf 974951)) (lf 837764092583575563))) (node (node (node (lf 1155085) (lf 1026922976333217803) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 119858310512680) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416017) (lf 8634031099575349706824) (lf 5436416017) (lf 5436416017)) (node (lf 3473717) (lf 7674584212968361459744) (lf 3473717) (lf 3473717))) (node (node (lf 10403111059) (lf 128650377510923) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 900814488306352172) (lf 11879686289) (lf 11879686289)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3408241) (lf 1071975469710950438) (lf 3408241) (lf 3408241))) (node (node (lf 119307280490633) (lf 981894680130682904) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 900819985864507444) (lf 4228309039) (lf 4228309039)) (node (lf 1630361895557480490) (lf 6051198665889813790732) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837755301926486044)) (node (node (lf 10805813393) (lf 7527091322972686172188) (lf 10805813393) (lf 10805813393)) (node (lf 180325276262470) (lf 7822257256844736544822) (lf 180325276262470) (lf 180325276262470)) (node (lf 3252619) (lf 7674593213570546450452) (lf 3252619) (lf 3252619)) (lf 102263641554996))))))
set_option maxRecDepth 524288 in
private def p33975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54a035c04700d5025e03b8096829f01240a7414d809205320d9c079036506c603c81b0836f01e40db43f5809a0fd21fbc04d07ed0fc602683f09f430ecc7d0442581c210927b4c04b1ed119a63348276a083012482050018092077c0b6814a82c7077c02481632001424e28a8030a05b032c8165091858e033c179427980e60d5c13c8198a0330354023901887f301341fc464d8c761a4213cc64d04f1413625184f48c9b413432646958da21a5235ac6970d69191e38d8646a11f01bc06282a900760212846c0ed02ae04c2845c02d07ad422607c8030a10f08bc7bc508583be02f2841c02f07ad4206107823e9efb0fac26a462b80f63df2033c04700cd027e315809ea0ff1814044406382ca018a83ec69b0c190946128809e9fe30b2c7f8507981ce41e283dc69d0d631c74358507980f60b5c05e4625807e027c312871b0c1a01740038ff4a043027c8108132889701f42254af395e6167457b507780e241da31bc31d0c6d41de078831d206141d60198088a0e300fc1d39070a0e700fc838c3fd07c118a6314809ea0df1b0424146298c52184402e462f8c5e027a836c03f02b604ca2ffc03f0bfd41ae312809e9feb3fd4127506984220afa813c03f04ce00dc02c4fff8c2219e2331c15b019209a41628637807e18dc3688663049a00540038ffe8c6f00fc30a863f204d094631b82508d271be434950678c76192a802c01b013e40142fe46718da219c2832c23f20c7084415d46a58d2e1a92506c36d14191816302809ea0c30acc82fc2110475189e313809ea00f0d5c04f90070331404e1079012a0bb0db4631505b807e0304042805b20b3184430e427586ae09d2381c04b0e05415e0398274a0ab3f64829c26d0cca1c52828cbf506da31b2827c36d16611a2e38f868aa09b1be43374a1b8d861a5c31146218ce21b44310499986da286a490c92112ba2f2c08789f6924324840868111148d24864cc81131241412e16c825a8ccb1c14332504987d61362304c6090d991c0e16c8702a08f0db45c45045881a1232388c7130e2118b6316809e8d8f1c7c3634fb3956a0db454e46698cd23ecc179504383ca0e32820c0dd02d6018a81fc469017940f606a8094a0770db45395039841e08ea4e7c36d139d40de598836d161940d638d86688cbf1c2c32f46118e161842816c04304d240b2819c15b03e540c6020809f204204da817c0b9071940b601a80588c371c7430d501f9fda0bd2335c7210db9197638e866a8c6f407c32f46058c4a1c6c30c409580ee0252301c6a5013e181431745fb8cba198c2fd86030c1a1a8c31b469f8c52027a2ffc09f0c4a18a42fd85ff0c1a1a7c31bc63700b940ae385869ea0530e9c1f2502780b20014098501ba036027a33bc08505e6186c38e8676a04b01f423280bca047408404f501da03a027a31dc70b0c7524ee2ca893aa04318ec80fc70b0c5140763158fab0261406e31682f70cf7180c33d463780120f82116c71b0c6d08a61148231045a2c2280cc15500c5405e02080370192056c80ac0591fd7027c7f5860ca0270b94025832b04b5404637c864ca01f10141e94ffb9ff61972806c2e50689402e38d865ca013011c03146498e3a192234dc71b0d35401e32490058e3a189a801c0cf03e6027c7f5864e836b01e40da500181ee052a31ec63d0df219827ffc13100b23ff631b8ffb8e3618327fcc1f3022e1944318c71d0c613fce03d8ff29fef180c33146f18e3e1bc27fac663013e180c3164ff385c20a4a0dcc07903713fc6105824c837303fc0dc4fef85e63fb604f86751fd71c6c3124fe9814a029c1c64fe780960b94381c20f04b501a602380688c0f181c3814fe5805e08ea7f1c0df06013dbe03c81b88d1317647b7460b8c161a227f0c219043617527efc6cd0be2182630487169fbb050c1a24fdb8bb617b233ec71f0cf93f662ec85f09faf3e8c0184fd5842208f2342c7230d093f4e09081d49fa3126c26e8121097d3f3e4ed837516113f361828247063d1b2638986c88c8b18243224fcb86ca0d9c18782909f9300ac01685189f8f07fc04781d69f8b0b841474fc385be0a42249c7110e261b52244c4890152124a7e0c02d07a13efe109821106d13ef61b2836900f6084417082909f77011c06f80629f73011c21380689f6f03ec0914f8987663e227dac07d08d60ecc2254fb38e3619d27d8c0a90172080a7d7c04d07e617941f84065808e03740bb80649f5b1a847d5c6f90c793ea61f98fa78a7a151c2ea4fa5815e02d40184fa3842608542ea44d18bca1344026846b07e53e86026846b07e13e7e0bc81229f3b061c2754f9b81fa12b27ccc5c90b9e134a7cbc0dd03be05ac1014f9581ba011c0c18062830b03740238185083a01927c9c17b09d53e460b180f702491096023842500cd3e3e02380df00cd3e36023841f00cd3e2e16e85ae9f1301f4235844489af135c2e584d09f0f134c26885e51f093dfe03e83ad1efd3e16233804d080a0eac1f94f83808e038420c80669f03011c070841900c93dfe22d846508893df617182929ef7085c1474f798bde147c7bbc70f0dbf1c7c36f4f758ba6172c0f181e506853dce07e810703a93dc62ec85650b223dbe2f785f90e1a1c8639187209edb173c2e585610ab60b9c12d4f6b8bba17c224fc49f094200c27b4c21705be098a7b3c24704d9) (ReplayFast.packedGroup 6 0x43028cdc53107c546660789020a32f44d4225519585a21a7a8c9c1e506be06c28c8c5df0bf1463e23783f6a31b0b5c157918b84220a3a8c4c0dd2011461e6e280391c2d46162cc8ca0a307148c8c0cf770bdd45d60249174a2ff128c88d517d8a0214828bdc5b722f3181c38a51778d921bca86cd0d907bd45d602684d6a2e7039406b8d8ea2e300cc8b7c44f010d45b61fe83e2a2b703bc0ac915aa2d703c40cc5169a0b202128b3c0cd2041459603d82e10179458e172825aa2c303b40788d7aa2bf04147b7515d8bfa183a810c0412041456e0cc90670265456614f820b20ad455e294823e841308241519056a2ab14448a9c5e70ba9454605480a70b59453e17f8091057545362d982f8a297078c07f815291f711ac47d5023a04604d28a4c35f1f89451e2bd914586f609cc1b1514381b202628a0c38306120d8a89fc09303b544f616d838ca277091c770513989fe147a89bc5370d2e1b7289ac4a309e1373e2ca85f891f70ecc1f948f78a3a23ce36d86f2915b22b447d48e988be234e1d683d0918f127425f48ad915a22ee3878fd8915b234c47486f1115a43fc47948ad91a623a447b86b90dbe176403a806f226a231c375851d0bda22ec27e87150792181c456856908fa16d42c8858708be116c6e7513591a623a4899c6c70dbe14742e084b0a2271b1c25848d380ea3f6438786b92266231c46986f10d8e01cc25884950b8244d445d911d222544d67ec870f0d7201d40378456a26701d403783cd079e22b445d847508a544c635c86d2a25f050c896c5e909b144ae2f483428d6f1adc8905129875e0f42893c49b097d44962f481430685448e1428368a24316542be511f8a12161a88ec43d09dd1ade36186b6a23706a42785119875a00c288bc50d0061445636384b6a22715fc47951118e1e17c2887c50d0a1600c2886c49d09dd442e03a80730af944261428588a20f14242955105850a0d8a881c2110521440603a806f21f543fe03a807321f143f638886f2a1f711e422a50f98a0215fa87bc30706fa0d6287ac2e106be410a879c0430d4640ac7fb869f0022093a878c0750d5d43be03b80d7017943b67e380bd00ee075a875c3ab080e0fc2328c1f30ca20212874c61b0d3940a61f0907d00b93eb602090291f5a04da873c0390082030c871908d21cb08b430c50e383860212870c2c70701437e2878586a1bb0b1c86dc62d0d2a0e0286cd07d00b5435e25184eea1ab078c07f81b0a1a7037c7c650d1863a04c2867c0f903ba072c0d846218596082c31050cd836206d408384eea19700cc0df8086a127145c849454d8a9a154c2ea43b7876e0ed42ea500780e60b348034ff1863a03b47f8863d026143261d883d0a18f119c1f950c5840e409c7fdcffb04991046208806aa1870dcc08b50c188120fca85fd059010d42f606f9076a1770b7418050858092421285cc2cf0d3d42de1ab8198a16b0c241b450b3870e02f2858c5af0b5a42be287858ca15b03dc0a946518c361942855c5090b19429e06781c30072429a854c41d00d1429e14f8620a14b118c1e850a388ce0fc200dcfab0035428606b8490a13f0eac1e8509d805e0f4a84dc6af0c5e1834352805d00120f7a837c6af20dd41fe17485ae9f7f3efc11d507782fa402283ac299013141ae23783ab07e51c2e385866ca0b7079c7fac0f702953ea61d5840907a91c8e29483d48e3f187c32a81f28e3b0eac1ea4621810a188413b466980e60a6c104866887630ec41d785d48e3701647fe909682ef03740bb900884f3070413c4677858a0994062803b055219da1a3c34702991c4e263840f07ed1c2e32f8ff08e13056c84b43478bd20d0213cc0ef04f10cfe19f85cd068d19be3378693070119a616186688cef01bc33b470580de41fa37dc0431fe9094602182508df301347d445fb808a17ea268c4d109a509e6166827884eb01cc13a46f585a241da377c06f20b51bb6037907480bb00fc02e4059807e016202dc03f00b5017e01f805e833301c40cc424d80860932044c06f011109de0398276833701c40cd419d80e206721f0c04507c102160378084885f01d421743df808a0f7a1f2c04507c90f8e02283e284a7010c129424f8086093a09bc041026d04ce0208132826b010409a442d80ea10b2218c0750861021e0378086811701bc04546eb88f21142219c0750865018e02480628dc31c4c37546a98e261aa2343c7130d0d1b6e38986e08d731c7c35c46738e3e19ca32cc70b0cb118ce38586328d5f1c6c83546998e361aba341c6990d05199e34c86668db31b6c36c46cd8db61b3235fc6db0d7d1ab636d86ac8dd31c1437a46e38e0a1bb235ec7050d791aae38286aa8da31c1437145c78e46171a361c7230ddd1a5e39186e88d1b1a5c361465b8da21bea32bc6d10cb5195637c86548bfb1c742fe46018e3a195a2e3c7090b8d0de634683788037180400d45fd8bfa006a84cc357059a0e027f8c0431fe1425e0788131808204c284ac0d52011412e025904a9f8701ec7e14fc580f63f12222c07d0889026e03b809a813301dc04c425b8096096a223c07d088d112603e844884c7012c131425f8096097a12ec04b04b909860258260852f01ec14b428f80f60a3a148c07b05210a4e03d82929ef701ec7bd429580f60a521f9c04d07e5052e024814a82a301240a841538092)) (q (ReplayFast.packedGroup 6 0xb1439a915723de34fc7fb820704ca093418e8d63072249826b4c04d008e35a21eecf3707ba01347ab924900423d4c79091571d92372427c8ea287bb45d40258049004249741fe8ef71cc23c948ab80cb04d2499c766873502aa0144103920d07ba03ca933c03d0e6a49960658269058a1abc810860d000a0162710c04d24ca38841fe8e24a4cb011c68b525987f602d4051839d09223cde02692591e6e0ff479f525fa4ba497a931c3750f0d49860238d3909f235b292fc0471ae549761fe8f5ea4b7082c37d50c584ce431292cc0471ab9495e16282a90e0949563558402a4a70db444a52519d320ff474b5223897a488a926c4bd2499493e25e8181024d49360c09222a4970fec2b94dc98162028c0268179040606ec0e886771b914926026804b1de9491e2e3870ca43f124468a46ad8d4240ac7d5869f001e04ca299c5070a5514be2e785c909a904be90f8d4a81eb1ab438b40f3858a00f4313862d241a17f47fb85330a5e03cc07a824d0b8e04bc38685ed0ec118de16886368f3f0dd43cf45638922389a2afc5630b92157a922c3fb24251c8e0118722a42b14a490a4e6989de06ca6cfcd9f1cd207046d44d9f838606f46cf5243845a04c2920c04d009238c40ac8de8a47f1cb4357523d89fa147291dc43d0b0d48e618e82d12045356630183e49a530f9429685709a130e9c2164d019a02342c67f81bf1a1134066808d03038234a2680c1c3037a3402682c6df0466148a399c04700de01d43998d0508be356291bd0210e6a13743955235808e3462814c019000e40a2919c0471a75489e27f851ca00b0124023922690b711f442d412f825e4012874d0e9010d48c608884b68497409c306824b0d5d3b6e02580471a8e3ac41358edaa45f09941338d50a45b3ffc17a522b809a012424d84d4a44f375c9138d130092011c914c1571a3d489e0248dd7008e34c26ebd22702b605746eb52279bce0564717522584a618f409b5223803e049a910c1591c9d487e1328d528ee706a40ea47518ee61d42437c86f0ffe04443a54ebb84d2099c75d521d8092011c7278d5b02b63a6290dc04d009648662838560a42f01340238d5704d23c4a90ac021047d484e05a80a30921484630986a107fa0f7c004805aa41f160c2c2855aa41b0b1437d45fb8bf6093a905c5cf0ba60882904c10501f60752903c2d3049d481606a806aa4073e941f9520188de0fca8ffce9304d23a228fec5a30a1e156a8fdc45f23f30eb422251f781de07040cd51f58592031434f51f39fc2096a8f8c0f1026d47be020862ca3db035c0e6809487770eec2ea51eb8146028488c51e98596094a8f2c3d307ae12f42144a43886a435a4cac0d500cd1e163c28995123a04445214995821a044c4ca478592b227cc0878bc68ea31cdc3a881130e791dce8f2877302221e128f2c10f021a2042857c04b04ba009c05e4f678e1e1b7c28e4905893624062f485d491f3170c18c48f78a02147247ac1e122c923ae2e0852090c702640eb485d8d7e1b9242cc50904fe1622429c5e9099d214621b8462904f165428088f70af11ff628086dd0d8615e23e9c09305751f3e1e080308f8f01f403d90ae8f8b0bac2db4719815a009c12d87190fc22104057807d00ee01ec3e2856b215616ac15d82bd05d6088c3e3885d0f9e23e448082470f9b3b5c77285771dd91f1e056802704b61f1c47e88630fa6241412385931dd91f1e42985ef0e2a19941b687fd104e3d9c3d547c5815a009c12d88410f8a21743e791d311f11f163f0884100fa01dc03d91e510a21f1c855858d0f8a0aec15e858b09fa0bac11185910b6e479c28f47c78f8e02bc05687cd0b56164c7a4485190a61f8442080af015a01f403d88511e163cf42f7870f0dbe21642d588f50aee3d2242cc07d00ee01ec855858d11d60af427e82230a3d2146056802704b61f8442080af23a6216442885aa90b302b4013825b23a621647a4485190b201f403b807b2156214415d82bd05d6088c2db913923cf1b6c380485980fa01ec2c885930b1621628f2c0ad004e096c42088fd10c61f4c8e9c2471dd546ce33e83189e23391476c831d1e211f868d991d30fc1478e7858dc5053e3c628f0c22b0a45477e23b85b4a3bb01f403c84f2a3670dbc8d951db8e4217e28ecc077004a01e409381d8a3ab16442fc4ddf9bce377c0df8d869083475438c884123670db43ed51ab80ee01ec013823f057921061ce880380ee01ec15d4719a36621048ea87e10e3246ac3bf4719a392088c8eb810b10060c1418c86830e323daa8ebc07700f207628eac36f23a70dcc4014f7d8bca3df28e8c37d0d11214e2ee85db10a5473e03e8079239946ce8d98898a39b127427a51cb83fa0d328e4c07700f60af28e3c027047547160968320a38700cc02c51c18a7617528dfc6070b6946f6013823ea377177419085f10c17182c38c51b98d9a1c5c7b551b58922118a8d7d1b5235e0dc41b68776a36f01f403c904ca36b01dc03c91b102c607628d9c36d107546be8d5877f235e058c8d8c07700f2075a8d7c0250156052c8d5877f00ee01e40fe81d29b43070c0de8da0a35b02b40508300a3570dd440151a9838236b28d3c2df042e09727fecffd0261469616c919ea347087410f85d4a34301cc161862ca33f083c12e507b874e0f9483d8432a33b039c24750c18756) (ReplayFast.packedGroup 6 0x13e46964d07a2f617b2681c0510cae1cac31a8249116a061c0aa80ed008e340c69a807508fe4084162839d1a5d340e02886570e5618d412484f9116b49140c380471a6e22d41ce8d4e916b011c6b580750096351c0aa80ed058a365a124c6350e56195c0c3815500a203b41fd804b008e008c1248d0307a2137445a8d471a6e35446a782c5019e48da45ac4751169340e32b839d08be0fec39582490c6a195c0c380471a2a01bc68384f91a05345622f844d07f61cac12486350cae061c02880471a2a34dc6978d032466034c01c8047009634b4162803d0e0a0aa490a8d2a9a2b117c22683fb049218d40238d1509f2341a68ac63500a2012c023803d0386030c68a861b09f2189c6a382c51a9d092622d82489b2f033c8104671a0ae19c48d04d638386194606186509aa30e7432b4635a48a1c8c1fe8051006a1cac32b818702aa012c31a80c91aa23be47118059073a485476d4d5181920ff47908d631bfe409c6a84d639e420ff490a839d1e4d35461ce8ebc8c6b0fec1fe80ed00963a1c75586351b5648546a88e7e8c6b18d490a8e7e8c6b012c7438035007a099c103863508be0e747538e9100ea0e9c8ae902c9aa30304813860d045a04ca68fc1c3037a368a395c7231a3e1cac028815907fa195c0858049008e1d840c6924500963bdc1cd8f2504d21f4268fc04d0092135c028872b02b21c8c1fe810b0092011c3a985f3031a1c5c0f5872f8db213ea395c72b07f6484c930472b8cae491402880ed1a3e011c6b6804b008e352401e839b072235446b182c501a60c7480e872b06961cba68fc04700a2055c69c839f0cad216e2e587338ba60d2232bc0510cae011c39183fb00921ccc68f83fd24264882399c0470cae01440ac83fb2426356c02580470cae01440ac8d43021640140248399067e355418e885a8caf011c32b83fb00a2012468f80ed248a3cdc6ad87331a9a0e846cb4733808e012468f804b1a86008c16280d3204248dc3998dbb889a0f426cbc657008e49147108d5a8caf365c06480cb01821c8c1fe83fb0cae3c546dd8dd91d19195e1fd80b5014612440268d9701920e8492846358146008c1e980991c62146c14c86350cae08d26cbc72307fa012c6cb92451dce3d0481392151d8538be22d848a9b2f1834116872307fa014402580491b2e49147278ee701da43441cc8f2e9b2f365c02880490c1a08b439183fd1a66393a6cbc05100920fec307861b006a02d4051848b089a11847268e2f1a16365a726c0511c4718341168d3381da04ca391cd331cb201341fd8051009239340ac92131e6a03340258ee3007a1c8c7898e23058a40b491f860c8e473964699805100920134726815901da0fec39192131e6a03341ca8049009a39340258ee3007a0cfc79682d1063a1cbc80e4e59873e1c8a718c0a30046025c1e881bb1d45376605a90a09b530aa40424723809a376474b8723073a3a3a391c051009a01246ec8e3101da012c742810b1a664904058801f205a0b143069035045a434474f8723037639646d48d9f232606c4745834f22b139660288d331bb2013439181bb021649040258e85205a185433d82c504d2032c051809505320bca391c04d009238c4076810b2482012c742902d0c1a08b48688e9f0c1e1804318861b006a0464257804b009a3a1413480cb07f6028c01180211d4a1c8c1e883d51cfa113428d8207010e08d46d4829905360254745914903a937669228dd91a6601440ae804d0096012427c8ef31cb23c7c790cdff20593a8e25781189c47013402592171dc5191e323864f03e537fe0768dfe9c3f185433d82f29c1314a42b94dff8c1a08b48364dd9873a37626fad02d058a3faa6ecd245009a13e479a4dc98c3602126b3d059205934ce023804d1aae0e7c69983fb242613e46b34d0b8386342a2fec073041617f268ac0391a17030c0434735a2f216d22b1c31d0cc50f762f284d884970aa40444249816a028c245405187ba0fec05a80a30046372402883d1097a092412583fd0916389a125c3fb00460f4425e923484930f741fd802300a20f4425e83d31b92092c05a80a3008e14a412484dd030e122c2b18d0b09f234522b1c04b07fa37fc39a8df484930f741fd84e907f6008c02883dd04960f4425c804d009203ce26c85e90699014612583dd003e493c70f8dc904960fec02580491d46158c9098dd91bfe3c846c7845f1c460e9c1ce8e0900ea0b1413480cb007a499434f815500a240ac07983e5002a09248184f2187f6484c2268f21073a3822790c0c10066012c6ff803d00420b1492b87051bea0a64764c5290479158e05a80a30ac53a8e02380b50146487a70fcdc904960f741fd804707fa387c1e784f91f3a342a70fcdc907fa011c9258d189b93092c02692451b92387c27c839f1bd13846103824c9b93092c92683dc9ad3013402485cf0b92136207ac0f507fd092e92283dd009a011c12584bd1a2638441fe8e128497011c1ee83fb0096012401e8dc91d46384c6ad8e4f1dce3d043918d691d86487474c803704ce032402c860d0d3608b409a906d001e005c12583e49d47372402383dd07fa344c6b48e2189f234c26e4c3dd009a384479a8d6909f23a5a6b4c17b2445182630484b08e6b099c3e143dda2ea012c0248047004249649228f371c420f746b4925f1aa235b46928d4901a6))) (q (q (ReplayFast.packedGroup 6 0xd941c391649e2b112478a8ef2a5e33bcc47a8f149a0b4bc468252cd80620c3c6b352b3a2820e0c959472f8e5e17ba682cd0525994bee1b98b649a0b4bdc5b28cdf1a0a3f6297cc2c91fdd4bde1e792f5875a1122979c14b09b13416682870ea547277c95189f6a5e33a5c4ef52ef80ce064a976c5e70a261752975c233045e2a22974c37514d54b9e95f8b0aa5cb34d41b152db8b9e172c96d52e386d20d941708290a5c308bc54152df846629fa96ec30912094b6e12b8564a5b317441b14e239c4627ea4f1c37513c529d68438a74a5af17942ea52d58bce359a5a8c37316a12d561b98b54969b0dcc5a65181a30223da953c375254d277e1b9837513bd4b4e0fe81daa5a3044425952cf96ca0dcc5f052cd86e62de24ecc37313b14b2e1b98b68846b0c1411a52c986e62d82963c22b1ef14b16581837713d94b0e1ae85d4a5830ddc4f252bf86ee27d295ec37713e54aee34b870ca57313fc2ed8f78a22f445c29548f5a53210d40d48ef309e2174c1b282e108be0a440eb9269004223d295bc4ed0ba94ad60888912a4d3023c0eb926903b14ace69a8e8ca56316745f952af8bca0fac26752ada55227b24f1c37313c50eee1dc83baa55714142ce85789e2b3c5475e81a903ae07640fe812696a70dcc5a952a986e62752953c37313b54a96184838306c94a8e1bb8b0ca54312542594f15805600b478a529f85d60ae294ed16917954a6e5e4837514894a6625581af09e14a5e2f2855aa52b0c248aa5293876611ac22352918ba60d92947c369251b0d8c0f281b2a5134a24945c37506da1df2944c77506e22002415ce9f10553a1e74384d6a50f02a422552858bca1592506cfc306ea2832941d2150d11446603e9118a11301f425f83ad21114a0637986db11ed22ce02888b2a4ff00ac01682970176112a93ec1fd227d496605b80b924b149ee0708066a4f318242f9527786da313a93ac02b1edd49ce1bd831ea4e30c1418c526f890e02f2930c02324c149b62528030a4d707d405e526983f6049a933c1a103ad498605a844aa4bf0dc44f846e58d9a1b9292ec21f042214aa92cc297005e112a92bc5cf0b92133a928c5990d11493e1a1924d83c603fc0d9524b8b8a12ca924c0e50921491e1ba8a48a48b11b42d6524186ea29ba8bbd177096548fe1ba8a62a46f1bc491ac6ff0b6948ce23e85b4a4471404745522184ca14da661ccc3198d487e70c85b31c25330e2cc8cc2a43b16542ce8c9aa42f16542ce8cc4a42b16542ce8bf0a42700c41889211894e17528e9d1330e1d41be069906e971314048434a9d953a2fbc8e98b889fbf3f7c25b520d9c72064a903c2ff057d124e24985f29fd726647f551f59bfe327a8f4c5950d1146a689085950dd21ca42fc51a18b3246428cac1dd0179408e0209022900b0144402516986ea291a8aec8f30a3d45662ec8f78a26f444436386f1096217042bf4de79c2613e46f350e3831e10740c550d1a1fa448244ec0511139429e10b82df052d42965cf837113f1428e07c8128a1430db44885091842208fa83ad075211b0db41ba8a10a0eb27b41b88b92a05b37b427c8e2493330dd44cc502985c616b2813cb9906e227ca7f5cb9d06e227da7e1c9e906e22e3a395c0cf0e553e7606692109ef701bc8fa4f6781a645327a9c04323293cde16190a6849700ec12545fd808617f2796c03921c509d616682748ddf00cc3774d0b8072342a792c04121191bb606086ec916b14fc45a4f2185be3dea75ecebd01313c7e1d684469e2b0a4405d84468bf714c42fd4f13835213ca779c1a909e23b6e2e983689d7b029c0548291005e111a753c2e301793a8e2e683629d3f0dd43cb4e97835235aa748c27d01793a3e107825a8fe70dcc3f94e8d86120d02745c22f0a3d3a1e42981629d0b137c26b4e7f845644e273ec2d904c139b6015823e9cbb083c12f4e598ba21582726c5bb1c8f45e42f94e3f8ba60d1271cc151215a0652719c29b212117ee81485fa9c63082c8f44e2386ea0ddc5884d1f9a3e46a47364e219bae35726ffc5990b2a32626fac5e70a0e156a6eccd7324ba3d5a691c0331a4536a68f385b69b47035404b4d99855e14a47ea4d6b893a13c26b3c5d50762354628980309a9f0eac8514d4786d20e3269bc543240134d610b8fc29a4703048b480589a37145421d85868b5316a468d89cb045e276a68dc227045627ca2d4c9b1138208cc4d945a78b4e02ec2d44d15850a0ae2343c5990bf21c9c34386e1063e170c29b4d0389fe44e42cc9136916b17242e78fe105b20972391d02b07bd195e20f806a8c03176c27f8f670bdd08d692385ee81e714c490340518092011c07986570e46014411a839f1a3508d61fd80b5014612441fe8049073e38ca028c04901e6195c391805107f6012c45a803507fa057411a844d0c02484c71f8d99073a342c6b38e468c0308d41fd80b5014612440ae80c907fa0124025803d1c7e117c1ce8e5d1c8e01d46fa423587f6057406483fd006a012405a80a30096008c2458e3f1cc60f4c28d8529073a38e47238267040e409c307861b0c021cac11a90751b3122d602380f30092491427c8d228e57070c6d44249839a025a079c72b0cae09241fd804d009213a427584b901e51cbe39787168cf319e4179463580464292124c0510cae1cac31a8249116a061c02580471a06) (ReplayFast.packedGroup 6 0x34d417385ad22822d9405c8369054a174c1888b5496cb0fac2f281a1034a2d941bd91e896f34c0c8bc8fda8b3f141c2cf4b6586c6174c2678b5589b2137c0a54b4da52e2a76173825a91eb194422c489d84224c6a304c6090be11c461a591248b3f0fac94b42a58e22159c1f585e50ac2133c69a8eda85230c14190408191ea2f9447a801d052222745c28b0717c22ee45d48475103646e425884b70b82171424c85dd0be21c3c38b86b90de21b6422c84fb01020a942bd859f0bee46ec0ab9020913b227447ac291003a4c340dd8b4d06e62da41b98b17167a2d142ee84750be21c3c38b86b90d8e1b6422c84b709f600e4088865085234c343ac801d17ca2ee45d4829108ea17641a585f112ae2a5c38a805724a922769868bc48eb34b2c00e87588523450469a92a5034a06841c18e8d067e17a40a681fd07460b5c148475986e617cc38a860716ca2d9c5a286c588f21d3a148c2910c6b00bc1e8435d8a0e454a00ec3cb0daa23d49528fc70e220d749868fbf0a560f142b8801d0bca0dec1c28387073207540eb810b0eb212542e9836925c634d4010828707de18d42c8889d153a12d436586070d8a2fe49198bb296a717842fc4a9d96aa2f3a44ec8f50e221b547df83c50a5615c41ae85e50eb2125493c88f50e223efc1e2852b0ae222741ae4759a60a1d6244ec01d07320e1c1c2837b0bca1b54388930d113a43b499083ef06d234d47b848f583522de403c835d11ea0f1489b9141079614ac5a98fe7070a0e4c1cb8fb50b4e3dcc54e90ad17f22a8458892b105de3caa7b9c1a9259606a41e58f729f6b17942b0855d1f6a0fbc85850ad9fb21c543038be317522f7c7e5c47d26053dce1b98b6516ce4c2c59e4b7980f20d7447a83c5079606940d4930d0ae217943ac849516f22f1425886cb0d9a181c38b85f317f22ecc5fb8f158b2a48ca5bcc1a925960d7447a8079078a17940d28759261a125493c8b789d470bbc8bd4b7983522d325a9d05f04762c8618783628d0f178434346c589621b141b9872116f22dec59085e11b9d23d603c850d0a1635a499147118ba21434971401d86ca0d9c00e830f26610d761ae930d11ea3c4a36ac07700fa028405791b48c6b023c474846108e202f21aed30d0796138c1ae86d50c6a0e0c1c987108c6b0f2c1e2930d003a44dc1b18367061e0c4499081cf1f4a028c93084910c691c461e28f150e22007c02380491d451c461e28f150e2201e405580ad015e43b2388c3cb078a44dc990932306d200ac8a58127222e064c999928700cd1b5636a8bd086bb2f4498683cb09c60f1499e86d51f363c541ae8393003a1c442e685d706ca073c5a947118a4a1c4200ec079003a4c9a78ac1fd0732072c093801f264d2d4e36a810b25964c342f8870f0e2a1b1c30384b71e2a118c2398b53197a1d3e2ca85b486bb0f143a7835d26724b8c99181a52296011c751c193024d0d7618881271f4a0d741d190d3032601248a5932686bb0e141c3835d215a43b402381928e9f14a429283cb004e00ac1879319024e17ac2a482210e9e0e8c7e590d303251d3e093838706be42b493492ee8dab4cf41e583c523ae1b5489b8f73073e0e64751874e9ee71b5498683cb09c63dca89bd25d26613dce0ed84611c433d7c3f7c4f91d591d3e98684e3267e475c71093232662007c05180b524c2486c25684910e9e118c80281cd07320d9a36ad1d7267a0f2c1e2930d0a4a14a436a839f072607540ed87ef0342023c47484611ee617342f585410a8e0d8c238828726613dce292930d0e233dcc2b846d58a4a475c99e930d0796138c1e2933f0e2207ac1cc85711ee617342eb836506c606940e682730da93dce7109323003e12b43ac4e21805612b498c47ef809634d43add32106c51c4698683cb0a5214948eb84e3078a07547b981db034206948a5808f11d211849028e210e9e1d642e685410a8e15242388711050f0084110828701791d6698c92cd1f4a012c02680b30b5a15923a7c5eb26321c4699188b30eb61d64985874e8dab475c3f7846308e613ec36a87110bda4b2a3f7d30d078a12b42158f150fde44dc98a533f83fa07548a5818ea67b0f2c1e28309254a450499c81a1034a34d498385e7266215c492e5331a6624c8a99dc3f10abd4ce603c802725c54cce7de81cf1f06118a7e5d14b02a602dc7e54f739ee612b2986ce97261a0f341e7933317c94cde23c847d17454cd628285930af54cce5f18be10b2a3f6438a860717724c5c2da473588ee1cd2998c0b305214cbe0ea81d903fe0262996c1e103a94cae16b932981b20c02993c36506ce01ec990532580f201ec1b35323a64200c40d292e2a6430c3c1888030a2cf01d48b3531f8a1a088298ec0bb01520c0298dc2d705214c3674b930ca6330c3c28685d4a61b4c34965531788f211d4649531591c6334c2f292cca62711e423a8c9ea61b0f341e792fb261a0dcc5b393118b2a4c3e23c92f6a61b32cc63b930b8b2a4bf2984c4751681451e282859d228e4642969c12125a54c1e1c1830906923a341a5814ca40714342839202a2f745ec7ec530586221752981c5990b694c062b0855d25ff11bc1f84f159e2a4bc45a652fd88fa4bde39a8fd89e2b3a5c97b4d059f4608ea4efc42109211fbe4ef8d050fde0eb478a47ef86e61fbc97d81a91de610d42788fc70ba6)) (q (ReplayFast.packedGroup 6 0x48e280ec04120391ab602086ac8cc319843098059000e093a836c15b1f3a0ff47d5906d002e001486c519980e24662823c2ff05fa02f2600d047180150167e08124a8071b7c29154018b2216d29ffc0e5207d4ff670a8d5d02b239429fdc2bf057a0bf414b53f9855e0e3c1b35207811a481a2d6c0b7017216b29fbc5891e42159233bcf171d8a370c33b8ee8a7eb4f1c18053f3828e134a9f8c14706894fbe9c79398a7db04ec1a253eb8b96173408453e98b9a134a9f3c0d501314f9688c84f4a7c702940fd8db6a7c314ac28583d09a3b05740ab8d1ca7bf17442e48342a7bb192430753db8aaa17529ecc5e70ac14dae2f3849f26d5128624e84a11edd4f5e23a8d5aa7ab143411c852aa4bb497414b53d383ba3dba9e8c1db279f075c07c8126a7570c347b75275a36e4eaa914c031034a4c9a908c1a50211454e2f491529baf3b446b982671df934c619985d49a27375c69892291a253c0e2f292109d6f01e403d83689b7b49d41474db79ede075a6d7cdaf1e0636f41518ebe9b5f36bc14d82a91b6d36be6d7829f1d6d4f369c78900a797157c9a48fa0a6b7069c9ad49018946240299dd34926754f268978852a78f0b5c16e8588a78b0b5c14753c383c605329e0c21304751d661828758a77f078c07f814a9c6b07947b74ddb805608ea69cc36f160d34965f2836d18b9345e6928ded1a2e056c6ed4d259a7234940ae8e349a73055c0ac8d38a77b0b8414b53bb877211129dcc3450682079c0a653b79aba3c5c1348ee89fbb050c7ee912b276b0b9412e53b385d216c2331cead1ae63ca473286631df94ec67b781d4a75f110c88f4347868e0cfa9d6cf310bee3d1a9d5c031275312ac9d3c4ef09e2111c0d38fa4a74b02f49d1c1a309e14e862988af4a73f179c9b5d38f0ba93aee01a805a9a7b4dac69e8ebb1d5d4e761a2939b820617529ccc5e924214e5e284858d20be14aa9c7c30b271d4e5619485d4a72713249c0c4c30ba94dae9c0936aa7233d942fb8f4ea71f0c34018538d9e3a35941348ef08f7301443dc538b85ce09729c4cf0f1e9e0d5c73b5265808649929c3c47509f54e167748ec504ce35729c1c1cd01fe062a9c0c26b04ca350a9bfc475080507d60d181f503a94df66af8f1926f709a477553798bd2129c18685d4a6ef3a746af8e531e663c642b18eeaa6eb127c018811f097d4dce61b937186da2eca93bd277179d07a60fa81e89fbb17a47ee536f8126118a9b6c5d3068144be275912f09c54dae76c8ebb1a994da618983b0a6cf0524896536581f603f42ea5363897e061c0ed526b83f649aa9b0c36d18894d7e04681d6a6bb11dc22a535b895613c2638c36d18e14d661b68ab8a6af2f0490dc475176131de23e931718ed1d663ac85f880470a147799357050a14242c6858908da4d3c01185cd00fa024c3e9843b057a4c847c58529243542ce1c290b2a6af0a149aac5090b1a16249a9c46d23f14d460d08366804701f41b48363034206a41c280bd004611141cb87d2a69f023417f82baa69b0b5c1804fbd9f7a373a56bd08715ad4d2e1b98bb0a69317942ae5347a01210a29a2c5731e891f8e1b987e2a68706a427a53418552348a99fc3ab07e94cf62808578a5970dcc54b4fbda28a4c325adc6df24690a1e59d823586e62e9a00ec28722fe08d400e92c8850f007411a8bd306e62d6211ac235050e2d6c53a92fa96b70a1c5f0823514eb174c88d4287850e2d6c53a4fb5878600c2143cb5b050e3ef45834b5ba2fe0a1c11a85d322362d6c11a85d322362f42143cfb525963a5c1434d518a22354299cc1a906c94b3e2f28d66a58f0dcc543429d8b2a0a728e9d1d31fb13af628092c6846b08d48bf92cf267208d48bf8a7594ea3af299cc23522fe3af45838fbd17c14c5616392e381a63fba7deca9704563dda5add2cf14eb1764280908706e629fa11ad15d1d7a06a41b48fbd223612541b98b5b03524a942ec8501046a29d27dec1a904e617645eb85f10e1e1bc487c842b09e53ed65888aa1262a2fe275ec2871d2e0a861508b6896bf136c8934287850e2da48bf8b5e850f0a1c2e9837322362f92143c2a106e606a41b48d3525c63ef499c82871f6a07f40eb8bdb1d7a4132143c1a906d2087c1b283871f8e0a1c21a8f12a66708cc5f25331894a144496b53158b2a4c52991c49522350a861b98be4853b0a7437f86df0de245f4150930ca5034a049864f779eee17ca338c2c30ce14c6e06985b30592407a11ac5dd04693dde7bb917ca3b7476c37e52e586124b9474652df845e4b7a98ac22b22fa479c14e52c9a5922f728aecb5706e62f4214ec5010b6e0a74153915d261b14042bd5309845624a2982d1e70b754bc628285e30b2649be123853682db059c0b681d4877711b41dd844a890b121493751cd83524732977d13108a14b3606e806a9f6b00ac7da52b188ee114294bc12703a94a1e17391f2a4d311f472652618206053a92ac47d00ae35b28dcc0b9091d46d62cc8ea2a3670bbc2db5153894a175289bc479222f0bbc72650ed8b2a45ea856c6f10e42451a7dac127265d3dce23c93089db71b643834b8588f211d46404b659a6a2d5619583628eb346cc39242a586f64682040c20f0ac10076986801d03524bc4279401d803a02043ac8bb917ca2f845f1847917a22de45ef85070ace17941f58561252e) (q (ReplayFast.packedGroup 6 0x347e68f8de08edf0dcc3b75481859a4072a3fc803047551f62e685d10ab551ee0418458a8f342c42c554779d2a056c725547582b2383a6fec1591bf9369e1e586d49b3f367c6d34e598b9a396285ac07b00f242d2a39c07d00f61632a38c4bd07a937b63528deca8df1654751546d91f6431c231546b805e00b41895469895213ba413c4630856209aa31c1fd024244fa834c093034e068c018946320d21f4aa33d46505021d6aa32c031035e4c9aa31d047086a13baa30c509005a0a14188910921560da423681af0889517e03d807d215551761428d1528b70af406cc0d9012d51668d388b50b11258e236907e929b4164376490f929a258c089890ea8af2f6423e8ba6a8ab08bc4e4485d88b22174291545383524a9222ec45d01b61236232848ca8a30c5c95c544f850a4502a26c019049d512e2308096a893038c15f5447949604444fd4f6781a63d9aa22c5e706914d269a4928507d615caa21c50f0b1149be2f1926ea8833bac729831d1e654a7e139929ea87f10ac86f488785d6221aa1ec341068a079c9ce8905029944468999110a87317542b28fe1287150ee1408368a8730b9419a825aa86f037410153efa7de00c2982d3050a454b5621e8f128c170df42ee87310c163f6275ad38f25a9350625193ba8e63091c398412f9d6a04bc6a04eb59d6a09a41338ec09d6b3ad41358ede9a4300fc02080451a4150d61328d4aa867130c8f95431a6d209ac70f542f893650ae2f4814309a94ade5968afd045e29da2bdc5950af5399e95b83689b3b50ac7338d9c8cf3197c33c542d81f203f427853ff80f60b8c9ff542b838636729b6c5cb26d939c603980711ce1458e107833922c550a6060805c9bdb03443174de985c60a5a6f2cec71e3209947754da79b4e362a6f0cd911bca06fc6f64da79bd206fc6f04d9d9b4e06f46ce4e678382399aa13caef154208cc5445425844e08ac5f65413a82616eaa11d423170e089c58c5423845e08ac57d5369806e4da2a10c03700b5507e6ae815b1ca150761348660a83700a41e9541980660212a0bc0f1026550569b28122a81b3e8c11f42898b4a0a242c453dda3460a3a9e1c1e506be433229fc53f0ba94da61358058a63710146a752a1874e0f82948c03300b5498e2328f1ea4a710ac2774d1d86da2cca3f3c7e71a3a34427f6c339065e0e8a7b3c2c91fda3d9a91bcd851afe19a46c1522d805a0f4a89dc02f005a4da2841c2a92635415e0ab8d86a053085c16f825a9df73a3c05390089caf03fc9e14e5588d60ecc1fc4e3d8026006437d4dd5883615c2461c04100860c8a00dc3231186010400d4d71887a13d246ec0f7029d236617382609193032c916805c8483420c12048c382660c8a459c5d327d122be2cc91d0915716545ad917c915316d48f3851c9143179c287855c913707e4446c38b074519c6251911c81eb03d42f6466f888613ba335d1a10cd644e229ac34b03fa0e8a1aac5950bb214147ec86891d461c3c38a86f10dc6181c2bd8535008a0d44338420d86aa08343379056910f140436886e9281a147a2bcd2370af121a6024932701fe00c2422c5311e7120de36f86c70a460c5c25a4825851609f400e4821839e06ca314c03f0c5120562a590c0833700d407781bd0192066c9ee805a902301ec16f80bc900b0e9c1ef47ff81de066a10fc293051e087c2c347f98b0640a23f3c15d02b637523f1c5090b111e5608587728f0f3ba418e8f308f03032c02e46098a1e4422245c781119a205402888a111921824272849d091518262ec84e11186122c24a86088f0323347ec870f0d8e1e5405880a30092011c40a88c9118e230c3c387531a2e0444101836d096606ec24a87808f0f0124023818d06ea07f43c3479f83524a423cac7950216205446188c9119a17642f8870f09161b1c95047959192127440a848b86da122a3c8c04d009221244228e850e891e063c3911b10e91dee04f869306da0e023b5c05111411cde2c1844689171cdc43a403d891600f43b5803d1192122c2e587368ed70db443a4737a236498a398c307063d122e01e8814816b013402580491cae38f42988e54807b1cdc01e877b116500f639b85e500a200f43bd88aa807b1cdc2f2876b00a21dec2f488450bca02d4051878109161f8c028889b0e6202d4059804b008e00f414c85af115e166423c868922f63bec6b8837f04d2032c7f7478180a20f3c30088a88ef7136c8ba476b904a20141e6860110411cde8ba8737106e494c471917f0f3d1cde2f285e90bae02cc058804b0e6e1fe441285f1100a1c3c26f86c70ed61dec1c687ff06fa1e9c1a6913a8ef745fc40c476b90221d4425b47378bca17a43bd876b0e6e23748bf836d11191cde1ba801f0252014405880a30f02137c1018737069a40123bdc8d106da0dd4441917f0f211dae1b6837306ea179405a80b30b5e175c2f887150c0e1b8c38786f10b92172c01e8b7908f219c43f388690f2a1dec884876a90d345fc2778869087a221a3f3c8d910f644243f3522b89b648aaa09d1790bdd50460ac81571a75503e1849104a81b4c3411182730571502e0aa834ca813442414292d88ce316642ed85050af64c0c8bd85370416034c33854078aae4e2a681c5df1a051cae01c872a9ecf0b247b3523982ae34ca125c0c504953cb60618f2c9c13105c70450d98086) (ReplayFast.packedGroup 6 0x40d445a860d045a523a45ac2750762016c1fd83fd1b16364c6c888b50a96524c1fa5035808209d40018009000a00dc0988d7f0c8218ec8d286a50a5a41cc6c585571b2a34c616a869e8f0309a43c04713861a040c69846ad85ba40fa09ac6ad07bd015609a90351b1e09d485d8d8b00aa360405c8d911b264304875852d0a86131c6ca8d790e260b4ca7691991b1207946bd4275819a034413a519ba182364a85dd0351b1e42ec6bc81df22c313e46be50bba06a363c85d8d7d01a241b409a50bba06a363c02a8d81296a07740f08cff1af6362406686f4a06b364c05c80a513be3642811c0b9014a1242719d1a3052d0dae06780cb04eb52dc6be420581964da202ac055026b04d467f405586d602dc02a81550e2636446ca8d87065e0984a7b855528650156811836b03be35f406481e31af6079c6c48055014a02dc02c860d0c2a40d433d90bb04b640a4102820f1b0635fc71982751b0a0a6418050bba9660daa811c36b016e02c405580371afe083c12e825b0bce0cdc0a294c686d704d41b54ffda95a36221b5c36b1b2a35e467f87131ffa408a1b5d50b026a0dac7fe8d7886d7083c10b8d83043201546be81dd03c235ec1b58d891b0e0d5c1cd8d831afe361415b829b14ed408e6be81e11b12408ca8594eea04735f40f08d8903ba35ec02a8219042e360c1b5835703f224aa7feccff00aa03240ad8ffd1b2a542c10782171afe360c01b80590c1a1854116867b204642ec6c4502383ca45840994ffd99fe3ff401b9017aa0e35fa7fec15b00aa405c064902300b2003c7fe50238e2600fc02a80c9202e1c6c80a8d7b05aa07946c446578696063a02ac0a50cae35e48118055292a4022811c0a502aa408c8048cfea047195c6bc80b70e2636546c3919b065e3a3a32bc0b70cae0c6c09a8cff00aa1c4c0ad80571b2a35f48cd81dd041e467c8b094070a5a362c09b86410d4a0f8a32bc0a5016e096c107865702aa402467f87132336365232bc0a50cae015209acd93014a3e3202ac0b719fe01548cf82611afe532409a8d7880ab364c2a28d9500aa35e40f3950880ab364c2a2854b19fe015405b825b041e35fc09accff1b0e09ac6c2839b071e408c6be40559b163654296831b026a190435283e307ca01540098017203a0b5416794af1b11542e05b94dba9b6097285dce332175466e6bf826b2177364c85d8d848e273644a858d9302aa02dc0ad8d791b0e1c4c6c0832f04c253dc12d854909863f82389c0b91b26056c6bc950d1b16032401f81e71b120b540f18d7b00e21a7c32f902b0e26466aa26c41b09d1466e8cd83e500ae5132a86c4c721d51c4e29685310e26362aa85cd7d03c254262fb8d88a02f0c6c8148d83059e01cc05b825b041e35fc0528d87202e40240c48d90a02f405c67f502399fe02dc811831b1d1e361c6bf826b073a3612811cd9319fe03246c495071afe09ac6c290bb1b2a0b54a848d8b0a96469c6c18073204542ee05285452176469c15e550985aa1ab481180730026360c1f2852d234d541e6c99505841e455aa81d02900e6360aa80c31b04b553fe0668628a9fb11bc1fc54e3859e36541618d8529b6538aa57d4af1b0553ee8148d82a9f352d406f900900ce438c06f834b201153de12d802b029d53d60719084a9e7012c19b85d50762040c24f84aca9e30b9ca77c5f71b2953b6020831d244a1a7c818865f002a094a912c00f00224892a75c2c105b20b6c6c08d8904160c74129863d23e141be2d9906ea9d31be46c954e788b6111a9cdc1012735538e05f80df19fe038c6be94e31b02029ca748d8b29ce0972a74c0e31afa037c67f80e71b1e02fc83654e7817e037c67f80e31afa538c6c08219043600bc05483f929cb524c6c854e382b6099c31b94e1a93a361aa6fc15502b6052c6bc54dda95a3da4a6dc5451b2553662068d92a9af52fc6c254d58826364aa69c575052d53462328e2ea99f011c06f80bca99b0d3c0dd81b0a99701cc166869ea0f30b141658d8520f2360aa64c2671b0e0cbc6c054c7876200c2a62d4a72151530e6c883fb294e01a232bcd931b22529c32b54c19b0a09ac06982c90b66469c17a829b1b0552e606e917319fe52e41358037297552fe1c78d86a97b0d3c1c654bb819a0172a5cc3fd296f33fca5ac1851b2152ce1978d86a96305cc7c054afa05252b61958d86a957362c2058066a4b701cc92d54a984d2364c67f916b084b10946c7516b9b2617ec67f8d8722d63642a53c1891b0d17ee06982d304d20ff42fd526388b6498aa52c103273d528e1c88d86a93f527c6c354a187223622a4fc1751b2152761c78d88a9370e6c6be5499a1a6364aa4bc4c71b2152560b88d86a2d706247dc5067a3e2419c8b551c18a82470269bc4091a6d377e04681da9b3b36746ef5493898a13042ea5033819240caa48c36d164944ae9c7912a93ab17a42694945928a52444ea811113955246086810f160525164a2890b022624faa47c15b026952060399480a91b2a6c1b68ab2a9173eac0994a1b9436120aa44d1a7234a0af2a43d0210d5a521600b83dea9073b1c77582671abd4fe61b481e506c5291648f8a45022227d28ffd1ff1a753fc61118d149c1b05647f848419c1a34641348e008fb7126c96b477780f20d2c9fc88408edf1ddc1ba876e8eef1f6c3bb4de188f213ea3edc3770fb5))))) (q (q (q (ReplayFast.packedGroup 6 0xfe46c5804105a611b4234862f1b1a363c35283a7297a0f7a209c3531af236142098559063610946c0831d1b120dac16980710082189c32480eb00aa52da2accd8506d60d4c3308d7888270dac0798d95084a36041a98d7905d20b8c6c48d83063a1562079c4251b020d4c6bc83f91b160b4c29880f3213236141b584131f5a33fc18e91991b11426607983f91b1610946c0853106a635e416b94eb1b0503ce1fc8d8b084a360429883531af203cc1b5881521763612079c3f91b1610946c0853106a635e4038804105a618b43178ff70d4a42646c294a901e542661a98d79084a360485d8fac9ffb0c74a4e4fad87f2362c1a98d7905a601c4020862f0d4a18b47fb84251b0214c4075901d04a2094ca5480191b0a0f841fd80571f1e33fa40ac3f91b160d4c6bc80eb003e009402a80bf04ea02f46c784651f5a3632212c02b084a0b9429fd4ad04b510961a9819727d600ac6c9842506d6361482590d3061a0d0c29f8cfe884b0d4c6bc8d89084a1986169807101d640c22acc3531af201c416980410c5a1a5484c442586a635e4038804105a603ac18d84251b0a0dac81494d287f30d4c6bc83f9102a36046c3831d1b1252bc1a98d7907f2361c18e8d891ffa33fc2ac852d05a603ac1b58269072235f40ad948b0cc1466616d82e11b0a360c1b5826924b5205640a85589ffb53541a9802d00ce01a405483f11f5e129ca5384d295cf535c6c4463d9b1245946c14559805a1564a0383f28ab30fe418d83531af20b4c075802b017602a4235846704c636346c78d8100ea09d418e8d891b0e40840aa940700d60e4467f815b1af90fe61a98d7905a603ac1fc846b08ce36346c7807504ea40c21fcd4070c7a363c1fc927b19fd0fe61fc8d85005a501c1f884a707e60d4c6bc80eb026e3eac2ac815b1b0e0e7c6be455986d614b41a98d7905a650746c08559020a46646bd48158a96364a31ec275005a501c1f9852d07e2129c1a98d7905a603ac8188071244a35ec6c081050ab113de40a8d9287f30d4c6bc804105a603ac01684f705b20b5c6c08d8300e60fe434f82751b1e53641f9852d0c4b04dc31e8e3089ef0d4c6bc82d301d600b400f802500aa02f4a6780bf01c633fc6be815b026240747d580710006184c6bd805b020a041c27b442585b200aca8043f98c7604da1a9c35307f236541738d8105c6360c16982dd1b0a010c07f8d7b05d236241ab836b00e203aca6443f986a603fc6bd807105a60fe46c282d9084a526467f8d871b02010c313853f8192526a212c0ff1af60d4c1fc8d8505b6362416b8d8306ae03ac324819c87f30fe46c0802b0202040c6c98d87065e097c2a4853e87f30d4c05383f904d252a4a558cfe87f30dac1a983f919fe104c6c580a729aa019a209d16b08490fe602180ff1af601c4169869f205618b47fb84131b1614c4079c3f901e5104e07f8d7b00e20b4c1a980bb02060404016841309ef0feca74441388261892212c4251b25104e296919a87f300641f24353804a007c02a8353017a02fca618d891ffa360402180ff1af601c416980eb07f2051c1c6834f29910fe627b8d8b0826009400f805506a602f405f94c31b123ff46c080ff1af60b4c075802d07f214b457344f789ee36547fe8d810a62104c012801f00aa0d4c05e80bf298636247fe8d8101fe35ec16980eb15cf010c0388251013e0c6c80894b688270d4ca618d891ffa36040818101005a364c5738d8b0df2104c2194ae7a98636247fe8d8109ee53946ca44f786a6364c0818101238216ba219ccff04d2535a1a9cffd1b0213dc2198d83008603fc6bd807105a603ac04f901106a6067227bd4c31b123ff46c080ff020609d4a6d8d8f1b2a119c2328d8b09ee53945738cff019603246c283951af92b9e13a8d8f08ce3654a5a8d7d019e361457390d30abd2b9e6c082751b1e119c6c5853115cd10cea618d891ffa360402180ff1af601c4169809f0c5a1a7c31790111fee40ac35a93db1b2a10cc23584651b16363c2989495003203cca72d4a929ad525605483e120e60fec67f949500d510ce07f8d7b00e20b4c7fe8d810086027c808862f0d6a4f6c075802b08660a5c1a7819c8867363403882d3008618bc35a8575223e00b42198431074e11346c5940707a54f6e075802b08de11b46c58d8d033a0e9c9ed54c39ffa360402180ff1af601c408082d301d600ac1bd94ef29b6539480894f708de11b43178d8b1b1a1ad40ce83a706ae530c21954f7a9de040c08094f72382364aa7bc5af29dd5396a7794db01fe35ec7fe8d81008601c4169809ea9b7007c0128055017e09d405e84691b1d530e2ba94c31b05534e6c183572993027c808819c8cbb197431354c386ca0a5a7fed4b31ff915662a885590ba94f6e219834f29a53ff6015825a85a70b4c160802b04b60b4c9ed8d9505aa3ff2a5ec3fd298633fa19cc30d01fe0ce41b253db85a60b0401594daa2c3153c9ed507989f2363a169c01f1b020b4c6c782c51b0a0b446c4839522c10b4e1698d9500aa11a483c54b7a97a0672a57c38f1b09523e1c88d7ca86750cc10c821b29c950ce01783f5280f10246c952db81ce124285dc31d29c1155e18592db25d9003e308804104ea532c6c1860d0d3604b400780170d5e0b441638d811b0a42ec67f91a70a5a155c8398d8aa17753e4814503f82b6) (ReplayFast.packedGroup 6 0x39c6c7823d847a1abc34f901d0c1a197c002801500b6094c1fe852d2182362a11ec0731b32360a008c31b00ba35e400380bf015214fc67f8d9102b635f48b980e31b0a09a412790eb1b160ff411e800300223fec3c0424f8a7e33fc003805d1af2056c6be82451b1202fc07980550bd21bd41a48d7b061207fc0d8405d800e01740718d7d01ce41e202ec05d049e525c6c5424f9b0a0b6c6c082c50a7e33fc13482750c1a1a6c805825105f20d4c127801907c10be613a860d0d3609446c282db1b020b1429f8cff000e09a480580f301d20f7c00c824d063640046c3425184ea18346c282db1b020b1429f8cff07fa363c1a9825084eb361416d8d81058a14fc67f8269000e02fc29f8cff007e104c1a98d8f07fa09d216dc0f300aa527ca59814a84eb426c001881484a31a6c00380bf0a7e33fc01f83e500261aba103c52d07c5017607980550bfd001e1038d8300f609d46c5804d00aa001c8b280bd1b120b8ca7740078a7e33fc01f82db06d601746c082c504ea362c2358d8d04d243c433a80071b1e11bc8a68d94840f001c6c782751b160b6c02e8d81058a14fc67f826906d600fc039925b0a5a0eac10392011ece3652103c275280e362a003c2070cc2363403a82751b16119c02682db00ba3604162853f19fe09a41b5805504a2496c003863c84a30b6c02e8d81058a0dac3308d8d00ea14fc67f803f0c5e1ad46ca90f10cea09d46c5846704d2103429683f3074a0be2003c2db00ba3604162853f19fe09a41b5803f01e6015437d8251000e0c6c18e90150d5a35e2206c2750819198613a8d8b08ce277c6c945ffa93e0532298c16f02990d4e29885fa84eb09d46c783530bf7081c6ca435385b601746c082c506d6198213ac3db05b601746c082c50a7e33fc134836b00aa17ec13a83fd1b2a0d4c6c1807b05c602f4396823c86a701746c080730a7e33fc1fe82db058a09a41b5823d807e426a02ec2db06d614fc67f823d05820b7c6c183531b1e17fc6c583fd00ba405a2ffc23d017613da2acc031078208fa17ac2db05ea364a1a9c353082e364a206c4051b15017601b826b0536387c02e43539b2608f416f82e706a6363493183ad08b61f8c1e94353847a0b7c6c182e71b2a15dc16d836b05d60bd4a82923685eb14fc67f826b2a0a35fa11ec04b05b60dac29f8cff007e015411e8d8f204a363403a83531b160bd41d3826b040e35fc6ca919f059214b46ac4353847a363c025805508ce02f40148d930a96103486342f5847a363c16d82f507f6081c6ca82c9074e01d41b5853f19fe00fc34f902b07ca0b241b580750a7e33fc01f862f0d6a43c433a82f985920be42c98489089a10ba17ac075047a363c16d836b0a7e33fc1038d95059217fc314852d006e467c6bf423d9b260b6c29f8cff06a6362c2ac852d0a8a365416485b31a6e08f41358d7f1b0e404ca84423d86d614fc67f8815001200dc8398d7f0d4614a4107867b047a0a6417a4d378a7e33fc306869b22d915661a98d8b05b60bac29f8cff00aa467c6bf803704d6205430a867b298209742ac90ae93bf105c71744c3898635f240ac3fd29751ab60aa814a8c9b3f8412e453fa98a364213acd8b1b020b14022827522d636542368d8d00ea0e9ca5e853e8ab336542368d8d297a0e9c03a804504ea085c6c182c30a7f1c8c34f453b9cfa038c6be80e71b1e130e6c3831b065e0cac19883271af240fc6c442d382ea05340a584c309924e52103c53f01c233fc1698d851b2611a46c385590c9a360413482c51afa0dac07980550d5a14b429d85411b2210842b985291afe081c127900b0c1a4da40aa815b29be35e4194938102991ab629f8469014e16ba326c0a70a8a16ba29fc53f1b25189623484908b0b039423489de8ab3039429fc469082e1242212c3ab1a6d0fe616c853e86a7152ca19825c8677039c35642db9b0a0b4e1ce8d8681e700ac16d8d81084a0b94a8082db1b02109417283531af20fe46c580f31af6041c08282d301d600ac09b86410d4a1564818807300ea004c6c18d8d07ca0d7c29690a704c6161419d85d48ab300ac312442585b636040158d89084a15641b58d8505b2189640a852d04b915666c480eb06a635e421281370c760b6c6c0804105a640c4a658d8305be1564a77442585b6360418d802b29e2096a16dc4251b0a0fe46c5864d1b2a14c471e83531af203ac16b82db1b06362418e86249c7b0d4c6bc8e3d2176205271ec3f91b1619346ca8531084a36141a98d7905a653b4a70464d884a36141a98d7905a603ac16e94db0ab240c4326831d1afa0e546c4455981e635ec016802b00e601d46c185591b1919362128d8505ba536c1a98d7905a603ac81090311ffa415a212c3531af20b4c075836b084a33fc71e8d950c9a40840aa90a91b211936015807300ea360c6c6864d0b0637a271ec36b07f2362c16986618a6252a4209464d81e635ec1a98d7901d60d3c1af8d89063a04dc32690e0884b0dac1fc8d8b01e635ec169802d005609a420985311b2a109403980751b063634171855988da160c14b81af089510961a98d7905a6361c07590212062056c18e94a11af9104e8798e3d07c903ce20980f31b2a10946c083531af201c416980eb003e009402a82dd29b6156405e94cf01c633fc6be815b1b0e3ff480e455981e636541a98d7900e2)) (q (ReplayFast.packedGroup 6 0x4b5a6c0c28d044135fe1a1834505ca19326bece831c76056c6a14d7b85ca098a6bcc3830612449259ac36d166934de38086e124dd34be34183188b7b13f42de91d50b11057e020803f02bd34b683282429a5710741ec4cff86da2ada558c36d156131c66388bf898ef1084244419b82ba066a573c30d06161f3a522cfc90245277e2a288d8932f031c01990e920e125fe1db83f092b729144bf810f0226256a4bfc997021a2f2247cc595261922d6157905e915300fc13482c52029208607e926c8f030a14a308023251d1cb607c81b28e37035c04b470998ee4c5c65946fb8b1a0af423691fa8deb11dc72646b588ea4bbc9c346ad805e0a3c14a82e31a351a8e28b80f28ceb19d43518d2f04ce3a02351c26b04ca34b233ace7b1a5609a473c46618b3236a473f463d850a0af231bc4790b6917fe36f867d11f2147a2fdcf011daa099c6bb453fa54a45041c180ff234e0d22288c51107da156a1abcf331e160d5c73944f788ee46fa261c5bf096510ce1f592188827015c6af43f99a6a511214dc29b021e04444fc429b949204345e64015802a36fc6d8829b1b710b7e21983f908264ff47dd84f7067e0e8c0ee84c305be3dba27bc30d0686179c1fc843308264ff419f93df0bfe067c27b441387f201f419f804b08264f7c1d685fb273e13da29dce4f1c2605646ad43f98a7603e41fc833e886710cc07c833f0a7e0fe60db83090686179c1fc453f886614ee0e583a3039e03e419f82d927be14fc18080a50a7514fe025948904ae4462219c4330a7e17fe2ff8fbb074517fe0ee94368a7f10cc19f93df0a7e42540ed4433a7be0cfc219853b0bf70cfc02593df017207742fd85ff036e450410b91188bff47ec0ed45fb805a0c349cc844509d20f2427242dfa2820d0c16f82170bce0972219c43308262752219cf7f086617ec7c486368bf73dfc22f84330bf617fc1a185e71caa18de2148dd912fd17fe184830d0742076c0db45fba7be0cfc1d1853f83ba14ee27b85e70686130e18493aa88670cfc9ef84330686179c26181dd09ef469c8a08f6f005600b412e938b0176162422544c3a7be0cfc1d182d9234e09748a0802b005e3dbc05c801128b2112a219c07d067e012c1d6938e8827172c2e98342881b4e2c2c443f9a34e45040db81b5005602dc12e43e380de0b0c14f901e87c313fc454436ba83e3a6a1a9c4dd224d0c76221858685f306941b482b303a50bd620d84e285b74f543e742759dfa0c74732424fa8860ae42c887c4849b046c89f423d8b96447210cc2850b1904de0188517051a03ce21e858c80bb17442e4834080ab03e44104015802a3c141518ec0802b0aa414f8eb88023169c2d7846d0b19003e064906c800f10dc86f400588be0262001c00f063600546c0805d1af2000c00380050e0635fca7194fa800b14fc00280030022001a007c53f000a000c003800f0023361407482c90bf5003e00a8d81000601746bc8007001e36240088d8329c635fc10783f88023003c6c480151b02004402e8d790a7e33fc0028d7d02b6001c05f80f3042e01546bd871b006e35fc157823a801f001c0738d8f002a3604008805d1af214fc67f80051afa056c00180bf05aa40d46ca80590c1a003c9214055a326377c8a440159b0e000c1688d89058a52ba008c00305ea360416282d115cd0016001800701c636141638d890586360c1648d95058a53746c040038022000c6c08005295a01746bc8007017e029c29f8cff04c23f9c6bf826b1b0a364c07380e30a96363c6be906d1b150016008805d1af214fc67f80150022000c6c0805500ba35e400380bf0a7e33fc01f9015000a00dc80e8d7f06360b6a02ac00701e601cc0388d831af6085c8c991490732377a001c0110a7e33fc02e8d79000600566c3815b291d000e00a801100ba35e400380bf0a7e33fc02a8d850006184c30a94a30caa19ec6be82f306ee40ca001c015000e02fc29f8cff00b2000c02a8d8500ba35e429f926519fd0156a5f8010802b004429f8432802301746bc8007017e02a429f8cff007e362400a8d8501ce038c6c78d7d02b600446c0831d218a364c11e8d7e802300546c280111b1214fc67f87031afe00dc003853b00ba35e40718d7d02b6039c6c780bf007e412c8148d930432360c2a494cb0c2222d200ac0110a7e33fc00a826b04d209d46bf820f1b01005600380bf0a7e33fc01f805d1af23624127869f0cbe18ec02a8d81063a093400a813680ab004429f8cff00aa00dc6bf82db841e001c129c0a704b50156008853f19fe00fc00380bf049e1abc30680a701e6015480a94df1afa3a3c1298d7e849f001c05180f300e601d46c18d8d049e35fc1089118849b0c741264275800e029c29f8cff04d2096c6c0424f802201746bc8d890a7e33fc135824f1b020c743d8424faa0600466c480111b02093c07980731b06085c03a8d8d23d6001a129c0070152094a127c31b000e02fc29f8cff007e1abc34f864f0c76093c02e8d79000e02fc29f8cff007e03cc02a8d8f22e6039c6be8d850e1243746bd94cd2065093e29f8cff007e001c05f86af0c1a02a405180a101e611cc1278d8501d2361c193833104a235fc129d4b909ee362a128c20f298d093e003853f19fe038c2614011863601746bc8d89000e02fc054853f19fe00fc0088637218a09a46bf8d931b0a) (q (ReplayFast.packedGroup 6 0x94672d926d1e71001620e80051d5a3e547a2412d878201e43e78107273d0016045841d08160fec1988005063604b48d38e291e4a190435282071ead04b61fd840b083a0cc400281eb025a022c12886571f75094681c83fb08161074198800505ca467c296831b01a207ac096808b008e0ce48048155031e404c71480ed1e4a190435282510e3e3c34a408f4a8673035415d42e587f6102c20e8331000a0c6c068808b014e0b948048e2902aa03b478794811e9d00160688041041e40a4381825b1fce397405382c105ce14b47948f571e1e3d3c7b280730b6634c480d902b05320a7c38f80051ba10cc620e8f831ebd09461079119061a0eb411f818f0a4e0f2c19883390e6e17543f184ab25e9022e20e8f831df6022c012802d01fa15641288bcb02fa3d025e5c0fd061a083c80480a72586467a2acc20f008e05548048f45014e08fc8cf833121310946045928f04a23bec07580d101f20c3410792ed234e39c45e5408b808e083c88c82511df60c6c20e840b1f060fec977900902aa156403c80ad233e14b40458dcb1ea9022e045806d00f240240aa82511df60c6c947841d01a24072045c0ad233e14b403b8079201205541288efb06364a3c20e840b1f060fec6e58f5501160a6481c4dcb8e3e1a847d590971ced1c7e9508f5c811702746e58f511cea113c0df871f0115407680e80f11ced4bbe107804701421562976c0fd25870d7411f42519df6011c961806301ee0cdc19e80a104a14b0e77d841d041e011c72992c3047e41dc8cf8331064e141c050936504a14b0e05380631cc93bee0bb87031df63f9c0be83a2a51f05dc20e8eaca4f742042058df4a4db05c41978efaa13314cc2839098a4cb142492dd0791b15130e36384c2a4af086423691089fe30bac7f8524386e20db44fd52378302489625e812aa41f082c1658276a407145c1418588a3f751d46aa51db850a0aea73dc5cf1cf6495a8eac04b0062097412d84ab06b91cde236938b23f212ac8b0444988da1cda19cc07d2052469c2f3938f241e429c2248339238706bc8dfc4ab021143f67ed90fd2669390602080431c81094e1298066939f0dd41b989cea337046c0e951998ad23d128c8cf49108a3baa8b9c29b1246044c4af516d86ea275a8b5c44109e5453605b80a50601016601a80c902ba016274cc14b03be3a628a4c07305861a7a895c2850fc5025604a8462a24b10f486f497f92fe1592879c2830a2e0882397c72f220d43a623c85baa1bb0d4c74883ab1ff5431e26d812aa18b037403350bb8ace14ca857c50524dd42962368444a137051c0845099a6ca3f5a83cc5a521bd4036056938f20193ea62948fa8a0db3f04094500d8bd2403489550698182470a812d069204a253a834c10d021e2e4a82bc53d218126764ce9447021e04345e7499d933a24940898960a097166431b503f8e4246426f7cdef282238da81ac30d0f9d40968128a1102222442812c113021a25b280fc13d0a5d098e7b4826305ce1f8a80bc5cd0ba638ca80ad0a506da0dd450e455d8ba217342e991a3214e37a42ae500f97a60db46295001a0022e541b889eea0030dd41b68a129ffb0db45f240f589ba13847d0910d07b6334c2ec8c8319a211f407a4ffb823a00c275ac13b1d6936462ef8d908a7f0c3429f4fe1887251a27e4c26b28693eb601593a88c4b039c3124f0585624caa288c5e50a213b061598fd4882305fc208453183be14c2144c51305113ae606092909d4f00cca144e9189ba50ba3fcc46d0ff11ffe0de87fe9023012c408489b8696226a740c1d10e3506e60f181b89cf3036ca254e69861a4e7271fc0cf21b938d607c93829b7b04849b14d4f8a16480a5fbc30b25d92fd67d08d4f08c52fbe2c3858d08de3a9a5f4c49b1fa239a25f0c0d704912f5e22f920511d23f446d14bcb84be097418d82c120392efe15a9328975f07e41d14b9d853e5062586c3ad08be0f4a4fbc35f014a029c71a8dbd01f2377a4aec2e30b06440a416c5cb1c7d20a608f8d5084c30b9413046bb8756403a2facbd7173a17d44fb86bb17c2128c86b843909e220a441690688e6315ac397c3cb0ae11b262f187308d772efc5fb8bf50be61c3c35c8be121ae1ad621586ea8beb06ec5fa8829105a1aec2cc8bef0bca1ad45df8be1094644d42778bf70bea10e42f6870f0dbe0ddc5868feb035a39e411186c917d2147c27e93210ba91b2628392c328cd1ad65fa86bb0b321ad235dcbf517ee1aec5df847916f21ad65f786b517c11aee2ec85ed0e1a1c841bb85f9161a2f841bd84a309de10e40dd8829105a519c7f546b58bca128c74084cf08f21ad426f895d17ee07b42ec872e8d6b17942518e81099e14b45d784791d2241ec37586b50d7607140f686c912ba12dc26e8bca9d232ebc5fb85d901e93a0622684a31cf74a4c2774e799486411c15f82b901223a42727c3090ba938f612b82209c5f49341b24e1f87e215cc6ec4db980ae100a6d8c49b099d36a627f926e973b2c341b78377173a00744fb4d7b9af63da41b14d998ba60c2418581b127c933f66cc8cfb0b3a33f26ccc5950b3233e26cad4771aa919e613282a9018a19e26c9c34702953646282859d0a6d363e27784412749198617786609b1b04041894b5b8b2a2d6c47b4d8b8b1a161c6c4c2e30b5d361e8ed85b49b0b16641f04d838a0e) (ReplayFast.packedGroup 6 0x7c05e4031803e00c224fc01f093d1ee600f8f6c8f6b044c08789508f5f395c1a147a7975a0dd4515479f887a13ca3c8d0cd09e51dae1178aa88ec3170428e4757811e4f8a3aac50f27ed1d4e05b80a50602226a3a8c75106de0db457f475196460dcc5c7474581260af239ec607110e16da39cc36d0be904de1e181368e6b0a1496c82188e67007c0d491cd08864c9a33ac311027a470a337c79f2685108688e92d50b9e1082245c5e509d1108621e80f3278613ca1eec5710a550e4600f82510cde00c209bc01f07a635c40d78136864317540dac01f212502d61ba8a2481633b6c31b40a3834a466a028c01f1de6446c1408250809b4f4c0ed404b86be06d201ec7350bd900869cd814c803f007c3d3804b003e1ebc1b687b5007a0082025c04b22ea122a025c04b1cea007c02685dd0bde1c3c36387c1096e04443e184df0e71013600f87d08097007c3dc4049873a04ba00fc01f0ed6007c028804d009200f426c84a3114d0086025804906120e0c1a4401f803e00f4915848a803f122c010804d00923a148ba80b5003e049405180b104060d343a88de70842385a05ac04d009601242f486751ce102ce1c98348808f0d341d140218042011c059848b22fe0c8442640b3808e02cc466917f11c502ce245802103fa011c05a8f6b0e1e1b1c026804922fe231405984950966044440c40b58ea645fc3aa4047804207f41fd83dd008e1d4c19087910eaa128c39e40478042013402480470642213405a8848864301340258049091639c42f4912d07221cca023c04d0092011c1be887b10ea02d625180b3807a1362023c0b301620c6c1c683dd0042013402580470d121644190887b10ea44d46b490cf250a220c12380b51bfa3512190c3dd0d1216447b5870d0d0a02cc058831b071a177401081fd008e0c1c1908745275a47ec27290cf1ad244d43ab474580420c6c8e543dd80420e7c1ee4687848e1a1a1eec021009601241ee885f07320cfa1eec895016602c40258049008e0c6c1be838d1dc2355413483a11e21008600f80211d52122c093834d200a1d841ee87448eaf0134025860b06fa23442f28f708e970f7c1d484b08e7b013402484d922fe17943a5860b0ead0f7602680490eaa1dcc251874b0c160f743ab40219d52007c09381db09164a5c01e80b1009a0124010873d056645047b784a322591cf602580490e7a0e741cb833e8e7b013402580491cb619d61c983490ba644b2010c01f024e122c01e80b3014601340258049008e0084180823b0cea04bc39e87d70692174c20d84d48faf0e0c3eb473d8096011c39e87e71a1e099468847e784ce09ac6fc47d786da21ba39ec04b008e37c468682691be519d605980a30602012c024804700421cf411d87d70fce19d23ebc82f05de1f5a786c56b025d3bee04982be9d5301340248e85091539d626d848a8f0f1e1c7284e71809a012c024882d2259397e25e81269cb7012c0238d3c9c93164c2da4e43a47638de2e7911c9c5b09ac6a44ded83fe4d7a6f5c5d304a2372e14683689b934a9c95e8b089b5b435407f914b03c64c1a6d5c9e106ea2c3a6cdc5d506c24f722b0c5d10b9a174c2b0928728f90b8e2c3858d05c64f725e5c2e1202d2c9e5938c2b08f230d2593c47508fa311239bd31924251c7e9b284bb1fad1c0e286820f0a55195e22786ec8c833ce474e8f411ca6003c6af41bd837a07040df8dea837b000c0de8daa8ab301e48ca454f88ce12421ddc36d164d094e7d090de811711ac6a08fa0800b011c107800500ce094c05080a70152467c045855107564e3c19883f08117011c107800504a6019c05080a7233e022c2a78f8f047e19042f390c50776156486443bb808e083c002825300ce0284053919f0116153c7c780e1047e179c11d8995078a4e3c17284630776160c15d4641878e4daa2acc327066a0e8a09ac36d174d022e0028067041e029c8cf825322ae022a009d487002604d22aac5e909aa14bc2e9833081a3031c0688dac8673373471290e71d510cc68a993ee85cb1754128c4ab095200c2002c41f000904b61e6823e8117083c6fa823e800b3e0c002808b1cc63e0c9368f408117083c11f833905ce3a3c107938b0a9e14b42aa82e506620fec205808b000a094402383c10796156403d90350f9e4de48ea812d29e6377472f8e491c5a4a84069869d0c36180c6cd82b327cd180e01c81c122dd15661078339271614b4172833107f6102c045800504a2156403c80770c06377472f8e491c8638b46cd92a101a600e414f81c11b921a72301c20f271614b4820916324da3c2c3208e931e463c7406882cd0c05190606982c31e7a180e03680450c064a822acc3c106720b9c747820f2716153c17283310816001412880470f9e52949c5852d008a0fec72f8e491c8601d495080d30586180a19cc005083a083c023833924f6097405680a7201208fc3e7813b1cc90ce619883fb081600141288339083a3d1219cce5d0a5a083c12d82c1008a3e549368e371cbe01d46f692a08663083c19885592052096c05d823f075a0ce22acc3ad041e49ec8d3825d017608fc19cc3cb0fc6111a198c3ad008e083c88c807d05ce3a3c9c7873707964202172c41d000a0b9475690411cc90b96381808b234a49ec0f58703041e3eec11f83c1116a0b64023834b21c604ec88c8fa52161)))) (q (q (ReplayFast.packedGroup 6 0x40d4251935b25e5129625284cea5db079c26b52d9a49e2e641b78b08810302043dc52cf86ee0dc457e44338bca10ca961c37325814af60d2887b0732075295ad1cd23a94aae06b82baa54f2e2c1b68c02a51f2c3c1b78b9ea50f0f0c942cd6906a549ee24d84eea4eb06a49975213963e0dbc6014dab9b56484c1bb89f8a4db09440d584f4a4d70ddc1b989e6a4a70dc41b789b0a49f0db41b98b2ca37f46fc5474a8195020dcc54c49c195320dd44e0524b878e212286dc52721b50b668d382d8a4574d9409252298122118a8a9c031118a454a86ec4a721b92fde5fb9194a4270dcc6d54883920214344414c73823631ca8fec309228d4756585836f06ee2e6c00e89f4a39b0dcc1b68375165e00744ee51cb86e60db46d5801d166546fe1b98a78a34b494c95543338be21c3c363867d24960c6207ec0fd024d05161998145004133fe67f8a9ea33f029c04b42d985b209728cdc0a70176123a8cac3c70a0e40128bad0dd024545be2849378881b469c2064c5186da31428b2ca1906da27d28b1c147069144b6286911984ba017216cc2d90571443e12e938b10b10e2e1a5838b027e0cfa877c40b000a4862873d365032143762f493f2a1b712e42ea50cd812e0aea1a1c5d1068542c62e890b0a167357470a815d1d350d0e2e48342a1634f042954345827635fa1a1c34506861c0c9da509989c2326c4635097877e2122849c123118d42268d182b8a08f126c26c503983ee068c431503589464e8a10fc21f0b15063e0c5818f09c2019a53bd03506da0dcc53b5035951a0dbc539501da5be2a5a1fcc309070600741fc501b86120e0c1fc501386ee29da1fcd2a5228249341fc500d893a1752802c49f11a13fc61758e689edb174c19b84d89ceb094427747af86121eba734c23f057115462e7855109b138be1b78c689bff0c241c1924f254915560a38554993f38bc1a44c9b877e35a264cc30d27d91ebe3d7836498ff0c241b28e57069131f612b93d898f345fc6704c73834e46fa606ce692771302e1c580bc967320bc19844d1894a3432155c4d1032e2ce41558b3f803a274259cd34b16810aae7ec87150c0e1c3c35c84d11452065c59c89d1055639d459f837317512cfe73a8b3c855717646058373174618dc23c85910b32504c59f82ab287e43ea605ce9716792ce659c8373170b474c5d24b39a3a62ce22dec37b0b791dae5c28c7289a313447b68a291fb21c54268876b0e7a2b1651687a786ea17d23b5ca2909a23f640cb876b158a1e9c142914f0c121f1c2d185a52162213421d875a958b065c14284d11fb21c543038ac50c121f1c2c885b70d120bac1bd91db06c60d9c04b830f062202941c881b2958b065c5148fd909a21e9c3b5c7150c0e1c3c36f859922723fc42db44d1945217640cb84d1157a17643b58c9b176213fc4214abd9762327c2808843a10e2b12268c19714523f6438a84d10ed6176439e85f5158608bc8c144d19086065c5148fd90e2a181c268856918160a1455e809328c61f4c73e83a1073a0e5c0eb93bf28812af62448abc981737fc2d38f491d2e320c7e8834c957b3f6455e81fd02423f443b98c82957b0d347a08abd08f231e255ec70f0dbe489a421cfd90e1e28a442191331901210e0cb8a291fb21c3c38a86070dbe210c3b59133174a2af49118c7e981313ac423c34d1e891dae3e3876a9087176442182eb108e3262421c5b70b32210a423cd1504464ae4421d1d318f913461a78c0d1086211c26885b70d122fee2da82c701a6436a5d6c84d0eb51dae1428609269e1daa514c19717560dd45148c8f22fe32125c7c6090ed7168c2d2884d26a202f2268c5910b321654604860918150d6626b84d107da23ea183c09303ad065e9b98bfb200a1dac1b68bb106fa0c1c457868923d23f645d685910bea1c3ca21868b04e60d640cb8d6b17511dae5fd8c31171e17743b59182a00b4dcc802836d174a474c5d550059862474c616473d8b2a1cf27fdc5a30b4a02f27f3c5a323fa11ac86f4fd7a3460a5237cd24d06910ede1db86f8967f2eb41b98b3e97f72dfc1b68bfa9f6b0dd44a84f6d945e3d561ba8bb08d871b74361930c9ea30bac68a4f2589363432791c49f097d3c4623994009db707043774eb58342221a754c36d1551013602681d89ceb10f48e646219b8a00cc06086209ce344ec1e94c998c02460464c497f8b9e174c4bf4e5b855229e26fec1e5265937e63da92b49be70dd44dc4df186e62d02511ca2306ea2e926f5c3751441379e1ba8a2893a327441ba837715fd27464f4837313a1007e00f8dea8e3f007c38f4559803e15622aac01f0aa90b9600f82e484a3007c1284331803e0cc239bc01f0e6d366600f90dc9b1f007c7eb4d69803e3fea6b3c01f2019354600f8eb497df007c5f742db803e0b6a414c01f1051351600f8d989a23007c6c74ae7803e2b9a410c01f1041343e00f8d509a1b007c9674b23803e531a19dc01f067528ae00f8fb491c7007ca3348d1803e4e7a466c01f28c9231600f910e914f007c9094895803e4ffa3adc01f0eb5221e00f90469107007c93a487b803e48a243ac01f24d521be00f911890bf007c9e6484d803e42ca424c01f26e920be00f938e890b007c2424819803e4c823f3c01f264d1f5e00f90888fa3007c6b347cf803e1f3a3e1c01f22c91f0600f90ee817b) (ReplayFast.packedGroup 6 0xdd44f054c38a863e2488f54c1811a52fe7fd831ca97b164488f519fa7f6467c14b54b9a20e3604a4f54b7a20e24b46c048839202142c44154b598d24f346364edd8c162dca273d10709ce3b7469f85450ea92d568d38b549597451c5654b158c162c52a59c7e3223e0a3c05d91f8a37302948dc54af85061bea12ec21b118a02b412e54ad918a0b9256fc5db15bd52ae01380290a31480669f8b9295a323ec900858a951327245688083151152a621b80bc94f729ec31b8a86855b0bbc15646c38d8645f2a53c4791951529636c9002a9472c4c5978da9165952868149442956f3dac95d92f095672adc55a8ab31bf22aaaa4fc7cf0ae142f688383cd0ae1375e77e8ed11bae099485e8f289bab375420f8d3ea93b0bbc6834e0d9e16385c7298eeb1abe383479940b181623782a4dc48707a9526628a83d2a89b42741d885189e6f13ac68b4eefa89a231a4c8c031104203dc269481593223cda01bc03710290b3616682cb1ddd26064c08364a92f13947a2431d9c5a01ec0da831d006152568e781b52019290e521843d1b15523e1e280309c8716447215489a77e07529fcc4bd27f1521e47d906b0b0d37767fd85869a3326b42ca89ae8cc737743318d18a7f34fe41ea45818a2e06d42c0807b1c5951f68ee825109e1485e0d484a9088613d2661d217198551de90284eb1bb11ab628a86ad286d3e9605380a90b5d16062d381b50b0202b47d25475800a4fb27a5cd651e9a0ff47a5545ba8b60ae263dc47d18f5087e1f9920111f602ec10f5469a77e416c1b254679fc2477401854659ff6157aa25c28f1ec9511e17480109f4b14547168fa50b5d50de21d858ca86b110486b45518aa21342a19c3a103ad41262e685d3209150c60da8f64a73315cc9cc51fba0d63762725d1fb1c9550be21d90aaa80f1f1ca0354298daa06d29f9d31d25b53d667ac93f31aed507e2b493eca83b11c405e4dc18b4e37047a4541987da1582a02c5e51a1e15926dbc461204636da8dbce29236e35ca2bbcf5d0aee3c3a752c4bd280914f629e94929bdf3aac1fe8ea49bbb37bc0ae815b1bb9504684f8dd8a80f143c268cf0309a200c2a00c8fb2402447a9ffd1f91b154bfe28787daa45f00b41ea4d2788ea11f45674c7b994211e463d4663a822349a13acf4f04ea198a79bc98708f225f24c1c20b1e6d260672b833e925b40a44ef87e28cc3261c4c0892d130619844a1521da45e350a8fad3ed032d370690e91f4932311d423e89908c5353fc31480c11b81163e7d092ff0b1d4fd643790aa8deb244c49189250dea2452917cee307fa3b9a7b2c0110b113b767d08543223d3afe07193f49c5b16242c5807d036934fe716922f1a7e09a475f4e2d9dba38b475942a39d5e36cc1518ed68aef15dc7b253f9805a04929fbc0a7016e080a44ec2af11391ff63fe917c800700d401980028103173c2e58080a7e70ff47b14d878b2a361a9f7cf651e5216cc7af53ed9abe3d041fe8f38997311d465c502f817640ba9f5c0e5091d4f960e38458a7c73ec49244d379a6e18da9efc8c5105e24129eed2bb0bdd49fe36f88f6a2ab3f844174e33a2aa343c4684d599df61d1416b8e328a933bec3e9936f042201ec1d6886f10f64d6c93f43a9808a0ea46ac449389264e1a110d3d504720a042a48220a7b7138c77453d38dbe1b1c28e88378b8212d23b0c761106d400e23c86371bc216ec164900283f707ec6ef536b8ace4daa9e6c5050b3a49ba9e1c0330ca1434e4ca90d3057d4ee62b893d48e5b048475b872d1ad14eae2ca91dea75307146f053a5862e45f2396c30f05020da49fc872ca4e70df48f4520b893e174c9058281048a49cc1b153a386e617d29cfc47d222d4e7628387da969b159c5a6539b9f5a06a494b539989d63d129cac86f26dd4dfe02b937ea62b165487691e922e74c542da499b82163f7a14dd1730536266a6fcc5930c6d1ed63da8df913d14e3e1b98feea417127c140920aa7170dd45de47a78f4e29822a8c5c90aa13db62e68f6c80a347740284603818e180a5cec0c11739167e2b3859e8867159c219526b86de49aa07ec4bb01f942668e79098809707940254fad805a3eb25e5c35b179519e616286788df71bec2c44d45861a35121f1c0c507c522a606588a8a70703c4a45506f859241ba688c4a31a210be618882f8932f113c4cb48cda64a23329c0c0cb28610836166820c90d34c9443448e3a64a238a3add3250eb5140e281851ca6f3172c4bf53759fb21cf438a52538baa0ec425d83d0a36f05647324d0da36e128c68644a587da1292626cbcd06da3132809c36f06e62e7a5c9d253202626da1ddc3bb16060dbc5c943bb86e60eea8e5c01d23964a3a9b9c01d25b140e60529038a6d710cc54e859ea6d301fc22c48ff91fe43fc4785143856a450a967d2cf26d2272a826c4a320994da61b789e6a5870dd44de52a986ea4aa24e6c375258627329b1c37512454d7e1ba8a08a6a307b427d504d87d6179482692af09b24d2e26f93be940b0dd45024b4d87d64f542838b4d08654cb60ca80f703254cae1df80309937138464d84bea6534ca44ee8371165d4ca61bb836f143126c61ba83731361470e18891c2a64f4c1c990c9b106e626ca983c375260d4c664d9930786ee29ca979d2f306de0db457d52f396260dcc5be4db18bca0fac26d8db0a5df)) (q (ReplayFast.packedGroup 6 0x17bc1e68489220e24b438a86ab0e1e1ae488385710a5a15d44f487b1154e2e8a4f4cbc1176211d4228c3ff20f611423b4cbcd176a1ec42f7447b83de17742f6870f0d8e12dc08587150c0e1ae43b4920708f607bc01187150c0e517c3d88bb9176e4b14688827f049d1ec638a86070e1e1ae4a5e47698ed21ec45808bb906de49d45c847b188f244dc3758637260610ac2c890df16151da65f18b0f24ea404a23dc02328be2f645f18b9f1a2247442c8885888a745e436241ef83de114c23d474ba48e2f32229c5dd03de114c3a583750bea2a7c7b587150dc61da485d8dea8ed307bc5e08aa317611d2e2ee81ef08a629b44fc89c70bde1c541b986e30e961d9e9e68a688e9727e451f90bb13d228ba0f7c1ef0ed21d9c3a58b828ecf1d9c0f7837517022e942f9476783de27fc23c85f31ada393438782eb0d721ec20f7c5dd03de1d9c1ba876914663acc956476783de17742f783750e2a181c37184530ece26ec51e92f1147642ec78a8a208ecf07bc2ee85ef06ea0c14386868511861c5c36c87150c0e2a2c3b3863721d2378416480cf271d2a2e0f785dd0bde1c3c1ba83050e1a1a1446187170db21c5430386e30d8e114c5bf92f1151642ec759837313d22742759c5ef1a931c3c35c877096ff1e5c4f64a8b915a27b20f7c5dd0bde1c5430384530bea07bc36289ea83df114c2ee85ef151607bc1bb8b7f0bea2adc5d28b01177a2d345db4ba58e2e1b6438786c7275212da5bfc5ef0e2e1b6438786c7096e071499b84fa8b2f4cdc22c41ef8bea1c5c36c87150c0e1e943d489b315220ddc31b90e91bc2165c0f78fee95171da422985f50bba17bc38786b915262ed49548ab7179242ec8e28ba48f5b107c20d8195265a04a223dd35f1715114e23d845325f11d2e1ba8a0088f7114c4f2837116fa51741bb8afa88a7177488384530812106c2b3841f082e0fec49687690bde1c3c36387ad15162fc454f89f917822f3412384b7021e3acc77b8d491dea11eca10907d0e951eb63b485dd0bde1c5c36c870d0d0a1c54303870f0d8e1eb418288c316fe51747e14b7f8bba17bc38686850f5a0c1446187690e2e1b6438a86070e1e1b1c954837506e61db44e989eda462400a3d6c5dd0bde1c54303910708a6106c2b3841f125a1eb4a2e93191a7e0bac87492c48f5b1da42ee85ef0e1a1a1438786c70d72114c1e0850928be27b496784b1096e52dc2e2810b0f9e40f48e187ad119927b65818bb513da11e4a3d4a8b86e65314a2e9014921b253c1b8890c88a7114c2f987150d562a2c9af84530be61c543558a8b211a4b02545c489220e24b45458b8b154e2dfa97cc9cd211b51744fec37506da27f2229c76925f2517422990150bba17bc3868685060a230ca2e87170db21c54303870f0d8e3f0e846837506da4a2c9189003141d114e3b485dd0bde1c54355870f0d8e1ae488385710a5a15d47e18bb113f22f045e6849308ea12dc0e183ff20f6114a7e1d2f928ba12242ee85ef0e2a1aac883892d26322a9c7e1531993662a361b88a8ca5f336ac2ee85ef0e2a1aac960d107125a4b0424489d1154e26c2960cdab13a212245539318a38b11dc3ba503d960e3ac61bb89f08ed30f343b44deba79a2fc26e6c375138936e65488a9f0bea37e454d4d6d939a4b0457d49cb81be0afa3d6c37b23891dc623c87748ed3272c2f987150d561da4a2d902909121dc43d68d6d154e37aa6b6c375147d2a9e23e84031c9a09ac1348eb0939717cc38786b90ed21dc43d6829913d20dd45178479139527a62f987150d561c3c35c849308ea100c22c805300ae0dd432847718ed21dc45c08b7f0be611d438786b913962e2a454d3370eeb26d4a0947718bba17bc38b86d90e2a181c35587ad115227e44f589e90eea1dc423e8db9200522a63b4945b205212242ee85ef0e2e1b6438a86ab0f5a2a9c5e0880d17464cdc27d840303da014c72688a904d63ac2553c5dd0bde1c5c36c870f0d722a8c5d8933727ca3782551c5ef0e1e1ae4249847527c9272e72689b585d61ec69b482be8f5b1da44e582991be6349c2f98d6d0e2a1c5c55187b1136a1eb455386070db24e1c31b85bb03de4be26b6c9cb0ed20a646b68375137535b62ee83050bde1c3434288c30e2e1b6438a860706ea1d9c4e389b908f200f42dd8de10592033c7f749cb8ed20a643d287a9151e26cc5458a910be6177438b86d9270e07bc54f84751c9a4be401e4769a64e53744e5848906e636ac2f987170db21c5430389d106ea11f43b4876d13a63cfca059002939712242f987150e2e36ac4e886070db211f42dd8ecd222e13ec13589cb038e35b481e8dcca9bb122499394dd1b5617cc1b987170db21c5430389d106ea11f43b4876d13a6400c0aa8057069a01a46ad54dd8be61c5c36c8dab266e13ec88b89cb03da242c26e8b04a9b73b146ae826b1e2d53662fa90fd17bd26661b68375133243f450c52c597022e444578bbca5534aa49624d9d9b3a27aa485d4d906ea0dcc48554d9927e0ddc4864d9d86ee0dd458046f59b3a1bd2a6bc4891e7e320c23e8cd0a9ab3cfc9fe8814a9a711d451f4791887a08646c580b90f21533614286fa929b253483454c98506480c85585a30889229e2f288a6a96f0c3ca5b54c7832a06440ef8152812b10f491d8d8b1f4a11a404a54bd8dd618dc21594bca98b) (q (ReplayFast.packedGroup 6 0x20fc2cb8b930bce142469f84e7064e240241fc5e70612175424a85f30e1e1b1c25892a8907b15c488345978a1215c431a94b30b4616948fc828f0b1907d63d88fda83df07bc0fa883d0b2e266c55b8c01254e2b241b6931117f920f60fa85971096300495381ef037617cc38787150e2e1b1c30386d915920db45ff883d17fa20fc4f64ac9a6222e02425c1f50b2e07bc4cd8051183e0d3c2f9870f0e2a1bc43038c1d21da47a42ca82c7221616d41c080d30d26212c04f499b8b2e07d40f7876b803a4bca2cbc1f503de165c3b58023254e3f643d88c1091530f0443d476b83ea165c3b58fd90ee20dcc454476b97160dcc58f459783de07d41bc945f25e62a8c2ec85ef18361ec460741f583ea1dac2cb899a958317d4560836d1885266e67f85dd0bde1c543038b3721762b222cbc1ef0b2e266c55bd1c9078e2d2c14082b9072e1d6a4cdcba503de07d42cb876b156e266a560d31308b1266e2ee85ef0e1a1c8438a86070e1e1bc435c899b00fe01dc6518d2715820f0485d881908f22b2c5664ca38b6a11642ca8acc933717bc38a8607057a0afc03d828105d616ec6838d2715821f3c1e090bb034a21ec66183951336074a5d2c1f5156e2baa5d1ccb30e1211625a5c849006212f495e4ab78b2e07bc3b581f50bba17bc38a860700a22adc1e68cff166f2cdc1b692730be92cde55a8aab27562aa255bc59703de1dac7d691c900a2231429585dd0bde1c5430381f5156e159c67f8ac9a91a22bc5594ab783de3eb48e48635154f21bc73a476b83de165c01181f50bba11c62f7876b19fe0db4238459783de165c00e81f514ed2a2e545836d06e647345988df916492a2e2fa8a331bf2475246ec7b115911dc65dc87b117c5165e2cb85dd0bde07d43b4476b953e1ec4548476995921da43d892c68ed31ec454f459783de07d41bc8a7688e31ec45554379a8be007e0d4801f2235088628494b683eb23740f781f50ed20de418285dd0bda1c3c38a870d0d72181c342876b25ea08843b883cd0b2e32ca110d1c9240e0f341e384891032482c54585250ae217547d391c1044211c4426887a9517472429593d5118a047c95e48dd8ed207bc0fa83790bba17b438787150d72181c3b583cd1ad606a446e87718ee22ada46ed3610b2f17742f687150d561c3c35c837303760db461a8b270b2d1dae2ee85ed0e2a181c1b9801d23960db459886c5164907d61bc85dd03de1dac2f7837303ea22a42f780231a3907d60f78769220e0f342b8892d28be2a9c869920715462a2c0fa84bd024234fc1a688dd17492a9e1bc85dd0ed617bc1b987150d561da41e68489220e24b43d88aa7166d1dae0f783790ed60dcc5b3877580462ed23b5c1ef0ed2441c1e6892d28be0de42ee85ed06e61c54355876b0046434c2448571240e2a8c54581f5097a04841b6834d164e3cfa0faceef03b607540fa81a729823fec901476b96822d2c23a840300ae2d747e889488ed337ac5d181ef1ada1da41bc92f50bba06ec3b5853327aa169c12f87751986341c76a82651e011dd62ee85ed0e2a1b8c38786c7246212dc3ba8caf25e232c23bac5dd060a17b4386868511861c5c36c87150c0e0c5c765807520051dae2f6870f0d7207bc9038f8d1d6635d485d8ca30eea47143b54d758ae2169c661841b1a0e35d41358ed29d6717b438786f10d8e12c42e08eb3196243b4766d29f0af53ace2f6870f0d8e12dc35c83171d6642ec98b87749d6715c420b841b08f23b326f5c1ef1ada1da41bc8ba303760a6465985dd0bda1c3c36387150dc61ae465e9231096e045467593cd19ce42ec649870911ea124a6b6c5dd0bda2e8c0f7876900460de46a4cbb51a3b0db43d88c3c976b0db462d4ba38ed207bc5d185dd0bde014468e87150c0e0de45da8d49156f0db46218ab70b2a48cc62090bb185535261bc81ef0ed217742f78ba300a234746a48bb49a3b0e840fe82bf057242548538a8a976b17742f787150dc61c3c35c836d189a52d46228fdf2176042c593936903b52a8e81a8aa2974707bc3b48023220e24b42ee85ef06f2481c7c68a8b17462ed40ea810b06da3f7c3d88c38976b481c7c691c903462a8c17a914b1a7e0e745d2c3970f0d2a8e9038aa29747008c2ee85ef0e1e1b1c8e4920706da31347ef9231021625e462a81f5154750d4688888704fe0ae2545c3a1073e34f23b4c3790ed22a2c5d1837315452e8e3b491cb03dd2dfe1b68b2a9547413c2ee85ed08a65242545c1ef003a1da63b4837906e652442ee85ef06e61ec468e476983de441c49683790ed217742f6837316ce22a63d88b44901715c49ff841b083e4c7469f4769a42e06a43f383d107260e5c20f8d3c88f70dcc82743798bba11ec2fa83790bde1c5430387691782165491983cd17451da62ee81ef06f21da40dd880b079a17bc38786b91151202e2ee85ef0e2a1aac38786b905320f345d884750b2f100c249845900ae014c32843798bba11ec3b485f50bde1c3c38a86b90dc6181c1bc8597178249cc5c845978bea165c85d86c51bd5165e31a93fb00fe165c90d845886f30a640f781bb069e0de42fa8a8b101620345e090ed05e20bb43574a8b83de17d402886c517c51da623d81ef0bba17d43b485ef0e2a472c30386c494672c041b78b9093ff2c1c4f4c36f172d1da6580946f178111ee2ee847b0ed2) (ReplayFast.packedGroup 6 0x40343b487ad073e50f23d6c5e7201a1da4a1e85e70726494ca2281b903a91da61a5889b024207f464c93b08acb179c31a83d1075e0eac94a90a71bd21592265c13f0df207bc0a28769003a1f8428391950996139a3b4c145027e1be40f78507003a1da43d681ff03fa019c27594db14ed1eb62f3888d07461eb404c915107a20ebc1d594388f5b3f0431a81d700f22a9c7b74769827e1be40f781451f82141c1a581270ed20e7c0ed47698bce02648a883d121920eac19385648df307bc0a28507027e1be415c82bf1006025c3b483c7105e1dc485385e7015245442b287db07e11dc614090048ed318d41e8919f075e4a5237cc1ef027e0514283847188e218ae4e792ce89cf0c2c71e44cb8bce3fcc69a8295052618ac7eb821d0176155ca2284cb12fd11c62f3830907064504952901b1a6a24046d69444828b04fc0f784d5028a11c415c8ab709ce15c4853852b27aa4ef402e44e780f60f1c4178ab7214e0d2c2b8852b27aa172446293bd10920d240a384e888e304fc33b8145827e07bc1a182b9028a11c21a1c13f0df207bc27383428df7126c26e85e90286134a37cc1ef0ae20d2c26a848913a21da41a1834b06120e0c85a92a516aa1bec37c47698bd213a4034933f1bb11bee0d786fb09d2424a37dc8c525b91bd624d9175224d19de2ec85ed0e2a181c334c01d1516472a26ac57127c1051626a814489cf0e0c97284d58b920f72238c57127aa467a1a1d01526521d4423e8b7885eb0d0c2954145a2820a0429f90b507060c2416c94ad193d04fe09f83c728be07bc417850905ea179c8028257028a06de1cb839d0681051617a81ef027e0f3428483c728be20bc48288d109720514a6b82f503de04fc1e68509078e517c4179005028a38f414688d10972095ca64834b00d206da17ad0bd027d06de69f8a76828b04fc1e3945f03de20bc24e835d217904fe17a8145027e42ec0db8471004617642f68d490ee111c628493c728be3d9414182b10f9e069ca1942f5828a06dc011813f28be07bc1e0882f220e107c85d841b0a120ae414191a7066234fc56f8470836f051409f9107083e42ec20d945d28b6469c2ec84711a7e0e749c24145836e441c09f931d03de051417a841f2176106c1ce8f8b14ee51649c241b783de04fc0a282f5217606dc284910727fe02ec7b291a7101629da17ad45f0706450414688a8836f051409f83c1220e107c85d841b0a12517c0f781b703ea135453b41f58f9e053612881a709e1051609f81ef0782441c20f90bb083614240a282f5278e3afc98e83010f5a029409593ff0136517c284885f036e512c01581b1029a347c689891f124607d448a42f5828a04fc883841f083619dc09f81ef0782441c20f90bb083614240db82f50056103490042f583de04fc1e081b728be441c20f90bb08360bd43e741b78706450414688cc828b0e740a2813f2176441c28481b7005610342f9880b0ed1051609f81ef069605140db42f58a12139c0f74145a8be14241e081ef10be04ac85d91070056051420691c305e906de883813f083e42ec20d850928be07bc3e781b709cf2e4c26acd3f1e42095612a8f6485eb37545c941b7a8be0f0441790bb0a122d54a5c413f8a12517c88381ef0c6a3f0426a84e721a615c40db80230cd204fc37d82b10742530c31a945f0dea0bd427581430316208489746f59f821bd409381da8deb064c0dc9432827f481c55183a109c604fc093929703b6068ca60413f832604fca5f4669a40e517c15f88e9223e3fec0fb888c836f07bc88384e721a613547e0850928be41b4a2e866905d60bfc04b883d036e0e8437a82f509d6050c0c546f5832a1bd241ec2ff012e41b414c883d05ea13ac0a183a1031520f69e382eb091215c418d883d107e3ec484294d4907f0ce486a86f5a1661bd219cc4891a26205419c8e60907b4f1c0ca819103f253d47fd84410b0d19a615f871b11d20e8c88f837b0b2f164434444e789aa3f0431a8509220e07bc2b885e70cd24f1c98e830109ce165c8fc83831d1a151488f44e789ce4f148f5858c8cd307bc88385710bce19a42cb87558612432233bd4db0ed217ca334c1ef220e19a42b884d51f8218d428484e70cee13ac0fe884a8cef19a40f791070a1213542b884e7207206ec7e0863528be1d54093932f109607fc0e68ffb0fc63c8433b4755a20e1424273883f0a6919a626a8fc10c6a142488381ef20da026c41e85e709121d542738669278e0c041cb93c5014a1f8c0d8854526da13c23aacfc10a12165c18492a50baa3dd40d946698a12441c33482f509d6240444d8d448cd3441c28484e70aea1d5403488dd27ee0a3c3f18daf0a8a25149db8e0b1c4a37dc70280d30cd12376a2f888d074603a47e28ffb0fc51d56883850909ce179ca2f889b109608047c68ffb0322161c9d78755028611041f8484b874620fe7e293f489cf179c1848383254a3a342ea854509da161a26acfc128be441c0f7834b09d601a409384e70ae2179c26a9207073a0e7c15f85f303aa23a4864911f064e3fec69f81a311ba2baa26ac1ef220e139c2b885e7069601a4275839d057e025c05283d1219235141d783ab064e0ca426a8d3f15b5139e7e081ef0696049c31a8509107a179c273932f073e076c04c80a707a24fd41d78d9a89cf0e74883883d03de0d2c03484eb0a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc270854b88f60dcc2a544e19fb21c3c3638b4f161248c44a343af875e06ec7ec87170db21c54303815509c211ec1b9881f1046400c5f544e1875e05540dd8fd90e2e1b6438a86070fda2d1c3f5900316d90ebe1d78fce89971b7c539876114f911ee1b98bba875f3f6438786df23c23722153c13f075e3f6454087150c0e11ec1b98a9b15224ae415390e9153d0ebe27083af0bb23f6438a86e3027e0d3426586690aca08ac31a4669845e18d62b58ec68acb2c2c57d8da90b322c3a265cdc90aca0dcc7ec870d0d0a2c645b583050996091c18f801d06f61ccc5b0456596122eec2a5d13717d513861d7813f0a9618ac7e8812125a607f42f581d527ce452c0c684e11ce1152e1d785650a9615fe7e8812103fa1dcc8ae454b9fb21c54371870f0cfa152c4e68373045e0dd4938945113b9152e36f854b16162bec6d485991b55159609f8dc91fa204840fe87731995152e73f92be89ab0984a4144cb9632182c596447b950e2a0c2cc8a7a87b3071c2d443af827e132c09f83d908f617ac1eb83af075a4d0c89d447b8bb217b438784d51b910f6609f84cb027e15ac84585d907b20d340938ec71e8a34ac6af847b265e06a453b948304d639f478c447b869a11ea1ecc4a3027e17642f787150c0e15ac1ec84df0a960f5c01783ab075a097c9a186690aea04fc7688a771eae3d7477e9423048e41ea2a5c13f0ad6422c094809b1c52374476881c90b51135636f92270a4616a41bb83751615132e2ec85ed0e1e1b7c964922722662d445e4447b827e422c09383d90bda1c3c36f84cb083611ec70b44cb9c2a11ee3c2922712b511c628383c70ee2132a1eed1cf093a2fda19ed1cf093a234217ac54b1ed909ee0a38d7e83eb517c8b781b683df06bc6b5414986da31520a2ca1306ea2e5209fc145217605141e68149072e04fc1ee81ef02920e0c1c4837b03ea051415f82b9212a469c92e841b0be634fc38a860715660db494185f4829304fc0a4827b05d607d42f9870f0e2a1b1c303839d05ea13942b284b71d8a0c5c2388bd885eb05140f78149027e0bd40fa827b05d611ec2f987150c0e1c3c363833d08e215941b6923112e111ee8ee84d488e343b42fa433d98b60db45f1427b829207d40f7839d08e105260a282f507ba0ae440182bf08f604fc8d3827303ea42540f785a70292176427285ed1a7e0cf20a4d2070bd215fc29583c109aa4bd42048417105e0d240a4833104f650722bfc5e90ba2458c46244d5878220bc44141f583ea0e5c0f781f507060e241ee834b028a04fc15c8273214e497420f841b0bb217b49db833d8e1e3ecc378948d266a33fa0fac1ef07ba0bd429a8145239213542ec85ed0e1e1c543638607027e0bac0f782f5028a47240fe834b078220bc2b284b70962042c24a81db03aa438c15881b9027607d4462931f067a17522b2ccc30b6e313226ad14108f70a0445443dd85ea04fc33b42f5828a42ec17a839703de0bd40a2813f070617cc38786f10c560afc15c8da304e64ef4853850d07ba34fc80a8feb266a523217ac145079a0bd219cd141254a469c2b242f5828a42ec17a813f03de17cc38a860709aa0ce4175839d08f611c61849141234e3a342f48980867307bc09f82f508e20afc15c91a706720cfc1d180d70717077c101433983de04fc17a84710572469c13985f30e2a181c26a870f0de205141c584e50bd20f742e784fd0ba215fc21584ef193e0ce480a44d58bea0dd45368a67209628f2238c5f30e1e1bc431591411b564a8c139933525690e2e2f987150c0e1c3c378813f07160afc15c8da304e6469c69f8db906ea271c4e2933513850e2e2f9870f0de2051409f81ef0c560c248a08b5504e64c9c69f838b09fa36ac2bd92a28717107c29542f5828a42ec1c581ef0696051417a84710c560bf489683dc88e30d2c8a091a700ba0f7217ac34b074605bc20d82f48717051485d81ef028a04fc23882eb07163fac23dd0ed20290e2e1a590b52282469c1c5833f027611ec14087ce88f70b5c98e94cf29ea04a40ca447183de0d2c1d1820108e218ac04b82be88e307bc1a583a3028a04fc8a092a5234e176419f85ed02d6493438a83c11a7e181c47189b11b710f7620d852a86732664a6c41b7878e4f7a0a2c339028a04fc0f7847b08e20bfc55b8067078e0f7426a81b700ee0ac44178635005621242748147273a15c41ce82f48c6b2314018852b09ce15c20dbc2fd057a06dc2b8925c89ab0d2c09081fd1fa606e40c543dd878e3eb48e7849d118a23441ee44cb89ce465223dc14505d604fc238863508f64fec03f88e907a20ebc2778fd90e1e1ae45d190ed158111ee19c81ef027e0514175830928a613541ae84950be61c3c36384b1197a393487694a688e30ce409f814505d600748e590ed068711ec2fa4339828a04fc0f7834308e20bfc04b8339036f0af403d85070bce0f1c3b8882f214e06da19cc4710686141c0a282ff012e0af403382fd053207bc2f3813f063641b431a829706120e0c95284cb09d60e841ce83390f5e240492644cb86960e8426544718686141c09f847103dd1da69b281288687051409f81ef06860bfc17e8571012e14ac9ea82bd0b920a5c03d86f98a7e23122b2d24d067d132e0ca818b0286138a0a2c13f03de051428385e70df2132c15c88030aca2adc1e390a7105e) (ReplayFast.packedGroup 6 0x40fc36e4947854e251611184ca911b0c3c446491d8a1e23423c2c785121923b64ac837512392376582837713dd1dc63b89026911b145c6c044e78a26139a441c515286d20fe8e58daa9043107c87740ab815649b21c8d1dd0721202e05d92648acb06ec812404b93ee012a270c07910311356130856b09aa3f8c6f244d58ad6135223dcb7d075f0dc44f2431d86ea0db44db42df909a06b41b342a785be0a9c14c813f1fb21c3c36f831d075e11ec40588211fb21c54303870f0dbe1b142708fb288f741742b28fd90e2a181c1b6847a875f0c747ec87150c0e1c3c35c82df054e0ebc405883f06da1b7c2708aaa907f43a423c89b490173f6438786df09c233fa1d7c2a7063a0b7c09f83af0acb0db461f43af9fb21c54303870f0d72417431b90e90b221664175836d18be159415f431d875e3f6438786df05be0a9c14c813f0f5a0c7441f880b0bb246047ec87150c0e1aac38786b90dbe220c22886370b323a5c6678c911b623392441cfd90e1e1b7c2708af6907f20fc74b8cac907f3f6438a8607107e3a5c66f431d854e0ebc3d682df05320c747ec870f0dbe220c405c4e11015220e7ec87150c0e1c3c2ec8761110614043628ad691073f6438786df0ec2138456a431d8f5a3f6438786c7027e0c74441898f194a4b449918cac91073f6438b86d90e2a181c41f8cf71bc2337c0f5939a863b04fc18e805119590c760aa813f0f5a06ec7ec87170db21c54303870f0d720c7441fc6c511050c7667b831d107d220e63c8cd6907f33dc47690028f5b345431e920700ee20f442692570ba206d40d29122875f3f6438786df05be04fc1d7877106ea0db427089b6875f3f6438a86070e1e1b7c16f82a7075e1eb41ba89bb147e08bc91192b9107d1eb616f82a7075e3f6438a860706ea51743d6857f0d8a2712425c21924ae111241fca3d14760a1412743af9fb21c54303813f06ea28e453183af1ea243a2410c80b06da08bc8be8c4290173f6438687210e2a181c2ec8acf159a1ef63de87bb1b9e43b42ca91728f5b17644e38b8914d91d8636f87608f0b0dd4850477186da0dd450b454b8bb2460218ed10111790b7e2a58fd90e1e1b7c3d682a70a961dc416f880f176e2a8c5dc42df854e152c3b88fd90e2a181c09f87852392202c1758397107a208416f85910b6e2f645518be285bf0e5c41e83a1073a0bf490182df05621624a21911885bf4b4c0eb81db01f206d418e858703720b7a410cfd90e2a181c355870f0d721b7c8748820907b0a1439a8367281211b475a480ba3923f6438a86070d561c3c35c86df1a2a0ae415f828300fe20f4425880b00fe3f6438a86070e1e1ae487d847908564c0c86f948d234e15ac41f8de506964252425c49f153e11445d88c9b212a20fc28783bf200920fe8d38f0c907b127c7ec87150d561c3c35c86df2052208498785910b32114487d81970856326c86f834d0ad63794a464821953e2e7c5c584510c162ec45ec8db117e1202e2c886368f0b3f6438786df0e2a181c3c292270d724c3c2c8880b05d643a2405c2bf00fe1e148e990fb287e2f223b8cfd90e1e1dc436f87ac8ee3202c7ec87150c0e17644f58bc106e22e4468a828505d61dc2405cfd90e2a181c38786b928ba405423c863721d24c0c2c882eb057e01fc87d842b21be1fae5cd87af86e227d23d6c8f70be91e168e98bcc8ee3093c683859917791dbe4f583711721152e153813f1fb21c3c38a86b90c0e2eec2a58beb21d211e431b82eb2606164415f8be70acb437c03f842b21f5152e2fa86c517d511ee3628c60875f298c3628a60854f0ebc153847b0a960dcc2bf8a7728a629fa2a5c57f264d132e2b28fd888f7132c15383af0a961dbc23d8a7728a62a5a3b7cfd90e1e1b7c2ec932706ee08ac73f862b1ef227d418484fd0bce40344f8454b9fb21c5430386ab0e1e1ae436f8b0108a22bfc58786370b322c2c6d88b0488a3489c22844cb9fb21c3c1d7854b06e6132c2bfcfd90cd21c3a2a5c5d90a9611ec8888a9288f73f6423d870e8a9717648888b0288f71b7c8f043af854e04fc1d7854b15010f662cc91de875f2c241ba89db249e514c5b042a7875e0a9c296813f08f60f647ec93270e1e1c5436f86b90d5615fc1b98a9108a22a3c6d88a948aff29dc74b8a7e8acb500c38743d9827e0ebc23d8fd90e1e1b7c8f0813f075e11ec7ec870f07b219a458043d9827e0a9c1d7847b1fb21c3c38a86ab0d721b7c29683d908a2065c6d88b0506da2ca2228c47511ee11421ecc13f054e0ebc23d83d90afe0d342b28db11d2e457233bc22f161d15962b984891ee63d021eccfd90e2e1b6438786b90dbe15941a683d913a219dc583873386ea276233bcdb1160a08bc2ff8ec702163bba334c22f280515960aa85d91fb21c5c36c870d0d0a1c54303870f0d721b7c1ec89d10aca2c1c4e6830506ea230c3b6900313c115963b78fd90e1e1b7c84c802b061e148c792822f16090f6623a93870a460f6422c447b9502159423d8b468acb3f6438a86070aca18d41b98bea8acb2c249278dc91d2e2d821d7c13f075e3f64540870f09960dcc8e98a92875f04fc15385d9075e15941b9822b1ef213f43348bc105de3a8c82a8591048a4d245db466986e617647ec87150c0e44445e6863585de43a22b2c5d922223f6438786df160613861178522875f)) (q (ReplayFast.packedGroup 6 0x4dc0b6839f03d2126c8938343043e143c24592ff13c20b8c8af845f03b1087e2b4821f27d90d0e23094d12492447402680bb08d200ac147858a83d313a49a24137928e051402585f30e1e1b7c47b803b07860f243f081ff03ee047c0b184bb097a0d0c1cc839f026e134c74385e5043d04de0da81371ff64eb2025c145128e00ec8d8851b00963f441e4849b03d212841e1881908024bfc24383850c02521c7b290f509ae51c40ea46018b9206d431792108943251c01d814503d217cc38786df00960f2428d82ab09363f4428e84fd09fe12842f292ff05c6482421e845f009a075c25e93bf09a5128635683c91fa2087c2b48a430942076c0ea9205277e198c4d044a1823e12f46db8dd900d602947b78fc6809705144a3803b2362012c250801d0b2f0f0c20044a1807605148d889470a3605b42cb81db011e12841e48b0d21be3fec4e78c5117a112860a289470b2e07540ed803b02da17cc38786df0a3617ac1e48b0d247a0b8c6c580b90941165e4a3816d0d5a00ec0a291b10a36048408f81b50b2e0f2425d84bd032e180421e823d05c518060da8db70c02029405c806b1c3d18067b781d71f8e2c346ee4597928e05b401d81452362047c0da84bb026f17ac171843d22b9012e01d81452362251c28d837b0c021f7400e8137070e143c4e68fc70096165c2c447dd8c021f7401d81452362251c8178fe9104a20a40b689db22b920960ea8dfd09420f2427484be8c0300ec0a291b10bd6180400e83850c5e075487a81a5286118be08f81b51eca0a341ad849f06411806300862e8fbb176401d81452362251c09083c925a607546fe808f104a1f7400e81a5285227323eec145128e00ec0908dfd25a60e3422f90790fb920960a28947007604840ea90f50792209400e81a5070a50a47b24825828a251c01d812103aa43d46fe92d30bb20e34174845f0b161f768c083428c5f2f541b9836d165d121e82d9488807705144a3848703fa00ec1d091d90a361f4c77d8e6d136e0844018454b936e363a243c145128e00ec28d848689ab20f48ed4487812644fc0eb80f9090e049a19dc5ad067649149b7448782aa44fc04982990376121c2b9841f07f6106c26a839d0a2b1f4c8488efa89ab35743778dc2890f05542438f451d3a37140bf86510066357a243c15502fa06047568dd1278635ca211d13f01264f3a01dc03b03d3051400e816d8a960d0a074d27f0e1d00ee0a289470a361f7401d81fd23b2012428a851701470e6443d404983fa0d340ff81f704864b5475f8825139a23642b58de507322a94317944080771f7428d8243128e051401d85cf0a1e284c4fe83930ad60e1426a901d1d8d00eea3981450fba108c01d83870342270c0b681e8807705144a384230fba4b5428d8243037601244e6808f03b6028c4da859113ee0bac4f682eb02aa06040be80e9090e15cc7568ed11ba200ec1548650936b346c53985888093251c0a287dd25aa17cc38a86070846146c12185d90ad629ec41288d9009226d44fa8de514fd01260a289470fba108c0248a7b814e023c7d28f650146346c539c28d0061012628d856b0be605144a384230fba4b5441288d9009229cc98e8f8a94e7146c1218a73025e06247688efd04ca3ca2539c51b04862b6c26f901d1da1012628d856b0486019c024870f22662b4a211c7dd128e051428d834d2732270c211856b139a023c7e381db148f069409349cd9ff62092211c4231e89270e8a683870745108e74e84f91e82121c2428423104a0e149e382e70c5e4dda3eec7e1139a1f743f089470d5a146c0a289d92476168c4ed843d011e526c23147dd8bb217bc38a86e3128e146c4ec923b0b22270c1b9836d29461f72509c5d11d6e27fe28b851510f527f621e934293ef17cc38a86070b6e2f8c1b98b6693eb164417585b716cd26d61b992d5104a16444da89ed87460dec34449b58b220bac6838be2904b16242c3882529511f7659987dd16261f7c4da8b2e93c310f491d80f31ff622546c584f323da21424edc43d2476273c7fd8d8a939b143c0a28947139a173c6b881a7036927664dd89fe939f10f40d184f2939b26ec4f48b0f15f62bf44578b0a93871804585836f173526ee1b98b7e936f00bc11f49b58bb216645bc92511a0e12041bf8fee8f271c5c36c87150c0e1c3c35c910120051006200887a8c5f4efc0a5831106c9140e12182a6826f473c1e4813688f7390c3444401851a1d6a09bc49d026d02ae287843d1fc241e486f80f3050600c40558ffb090a48a20a2c54b02890a961b68a1c828b05142fa8375028a17d428d8a0714da0a941558947079205148e98a46854b0c143cb87931fb21c54303870f0dbe140c97e860108fa16ec2cd847d1fb21c5c36c87150d5613ec2fb80cf0d5e18bc8dd864f0d4a40cc1f28400828b251c0a2847b136e0dd41b88fd90e1a1c845f1881d172e26d42e8850f220a0a945ef49b788f605144a38fd90e1a1c843c58a5b13e20db450a89b50ba2143c88282a514ad26d61428883133720644cd49b18446148a23dc733028b3f6438786df128e26c4210847b247a447491d84a30b2247440a24421887a108439a49b1928e47743158e3701e6447414685cb0ba60b92399c7332079266e142910524ae453c426447b93fa11ea4ccc49d223916f614285bc930300b40d9497fa272) (q (ReplayFast.packedGroup 6 0x16429f834904a6078c0978671249904be50982d31da101662e585d70bd244742f7870f0dbe333489c8cca80ab228ca278243054e227c2b59141051a0c24541828b1d6e4a941c18059067e0d2442d834b073a0e7c2e485e900aa03e40d9812f0cc61f8449b41b38ad601a48048a871f4a13949c84055a23a01540d980b90b5e26d202ad11d034215ac01889b508762a6c7d284630b2e0ef45f7900900aa3cdca3b866080b3228ca278243054e450414683091d6e4a9407f80590bd2395c1a1833880b34a94451944f04860a9c44f856b089a4504146830915060e0c1a7831b09760d2c1ce839f04523bc476f8e8921c21a4434786110c36092c6da9095025e352c1028059159e073c7004229863608a478e8ea104ca2b4c33c900b1b8e183484a8d65040a016456781cf1c3508a618d82d10702090c18d86910d1e197c30d8e1115a604bc1148e93212a36fc061808906ee021a421c843284d228ea2788a30ef6514c66948a3a2820a341848eb706620c2444f85e90a7e3adc0da4339870645041468309113e2a0c1a5805d26da513c6c584ef263a14d419c489fa54a0c2428785e70baa041c8a0828d1d6e2c8a421c843284a4bac588484395de50945b7477b93c6388a3aac2a715d91b261e2813e8b7b00a4a0c84d08a8b32842a28bb106da30d47aa8a2f0d922ec42de836d186a3d54517801d0472324c5d8836d186a3d5451788b104a2446a364c0231be116f65d885bd19423f6438786c71eaa28bc650813f17620f3c64084b70222042c4c38c9303fa1dca2a2c545055518962848285285e266a2adc50900460a14a6680f328b915165d8855b0a8916f61b68c348ab7325c1b98b410bb217bc386872110860db461a85bd281d15162ec8abd192d0a1e8c28c9c816b02d45d3423584460a9a09ac37d0d9102d605a8c8b046a321409a8c87191a0dcc59d8abf0ae20d549ea8c890096320a129c30916aa31fa11ac253026a321c27f823519122afc117851f0dba1a5c9e68c05061225fa11acc8d00760dcca278b3a826b08d409a8c8a846b3234723855b0b220a1c11a8abf191a322c5d3840d0a8a179c18d85071146227c2db82ed05e21dec7b84235974e0a1c2f38507114a08d459d93d50c4a31d44f682e51905189614388a5089a094c2f391950ea90a1e1438b0b0a5232342ad813f174e0dd45128efb0e8a024c17e862508c6160c9224b0b99163014283855b0b2214ac9ea8223174e32344528f6b0e1e1c5433e860706da0dd49388c2f144a042c31b8c75078a028c89f455b8ab62e9c11a8b3b0c12094a2adcabf1916156c1778b3b174e0db46178375144a0144641455b9912322c8768c8c84a70db46174135991a0aac2b9831b1fb21c5430381350b2216642ca8c871912143c2f382530ab504d6451889f0d1216d42db80d3058e18b434a813507012c0e1fe800294630dd45184b01847200c2001c00300b52bfe6f78d3a95fb084c6c64af78132025c11c804a95bf4d645504adb86fa25ea56cc5d51f4604144374ad79d86356c7738f351e86099c9d04ad3858a09947084acf83da16a220fc41f00d12b2e8538e688a9746f42a54293803a0a4a04ac79101292b268ef91e70a45202e855880b23151cde24d83c70e6d14e627f85388a870f2c153440d8a86463a062c0c5229109568d38255081908b6814933a826708b434d948502652b069df84df2295272e84a89cb00d506f668081bd07fa367a55bc03f008a355a559d21f1c0d2a6e23485ae95170f3c09f4a87893e107425f494d8b962532273c28109cd09361e2824d14f5063e2b893d5078e212401884e9023a04ec0fe81fb031d06f60de8e6b037a36846f14a85814e4332541d1a7276a0d8a540c3c50a4a2ce253ec5cf0a1609ea53dd3d5006109ee2f4882f04f600c210bc239042d29ce95590cc904b0f2484c849d1f4620924e6c5e91399290e21e93968c5f0c343174a1f8a1227d488343b59caa0fd41da84ee93ff16442cf42e389460b8a4fec5091ec90b8e28482e293ef127468249f5841e10324f6c3c5105d15be2b7806729050ce619c85e71bfd044e0898ad8924f4b8458546778bea08bc4934233846619dc5434233845608cc54f49e1a03a4b7c1158b0693b7174c185830d097e425c09149278bea08cc54247e18fc2249c117893e92ff16744bf91450d85273e89c85990cd6340c36f82d10dfe16d497185b6939b0c349f849c389b6425a4d0c42b0af125362e785d31819236623b930490f7490c5d08375143d20f641e8b1106de2e8241ec37316690b8e21e82e2905331ec65c8ca0904b468ca2d47e184664c223eed2150be918be253909a8c030a04590421789ce0c2c10b90f283f704840fd44bb87063a32250c49f1935121e6968efa882f3fec0034343887600c210fc415082e3d120f4c1a51c5905b60c38181227d04de6af894d1b89012e9ad83908093319c1b78b70807700ec0a28947009217641d08efb0446460a01dc947028a00ec02485f30e1e1b7c0499463236244fc0eb810b023e4efc1e483c3097623dc018804b036a0a0c90187d3229e1d142c6846d0c4a3e2c1ce806b0e3e084c8e08faf0c81012e2fa85ff045e0db4111874505022ad2024c1450096251c28d8137003a0e6499289ff07324c940244137828a012c0ff81fd03ee00ec4a3851b0fc20f241e1806b0556) (ReplayFast.packedGroup 6 0x40246a181591bf609dc775428f9dae0a6482f4277897a36cc13b8d43007e3b6403784251f523bb47578d3d210509de20d8d431b6611cc771921d04ee51c42b683ad0a5a265c77242779db236cc2948eaf1a7a0afc72d4037803205548048d431db236cc13b85b31dda3bac2128ee31dd2106c1478e3b02b237ec75293f9089a14a401b428f80823a0c0aa8019071509de775827708363ba213bcee91dd600640aa90091a86010474182771a7a14a49fc8dfb02b20e2c71d42778032055477590091a8600fc76c8db300de11cc13b921d084a3d9c77642778066031ca5d89b90c2a185c33d868d0906020c17d40e5818e286c04340e3806652ec307861b018e021c0dd8202811301041d08e82808301046a1804f82aa42a47744041809e07ac4084019803209dc741401981ba038c00c8089042601048ab937c808300640448213014a029c05487c11b6601bc06e8d430066038c76c80e51dce010475386290c1e0b1c16482c30c363b847768ed717960d6c14785830532195c7724089814a029c05487c11b6601bc06e8d430066038c76c80e51dce010405f8d3d1d5e3a9c31482a90c1e0b24161861b1dda3b5c32b8089071a3b921dbc101098e14c213bc0e5049713e477340c5883a05fc03440379db23abc01b9059049500660548ee900323b8c775840f018a10341fb93791f4d031620784c509820eda00cc0a5014e02a40728ee709f23a0c3e08db301ba350c01980e31db23ba402080c51dca09dc226847900323bb41d691f90592111c1f188c926f634f4294841b07a50f8e76c829905520a7c0418eaf1dae08447ea804b0a524df44e34277818a3b9405280a70152039477384f91d061f046d9806f01ba350c01f80e31db2010413b829905520a7c7578ed712ba41bc7764277814a029c05480e51dce13e474187c11b6603746a18033007e038c76c8041017e1bb430e86230c221a34753848305da1c12062c0e51dce13e474180e31db2029405380a90f8236cc06e8d4300820e9c06286570c3a40ac40240c581ca3b9c2278041017e029c14c82a9053e3abc76b91030aea10bc35986990c221b0475382ef090500660718ed900de011402080bf015211341c68ed7075a0b0c22385750cba0a7c161804504ee006439180c4871b11341d68448806f350c69e80371d5d035e9bd8ea680833ba477587e1084a1f841fd80e51dce02a477690c1075643ac82b852d0a7a151c26384c11c76010430280d71db2038c07340d7814a029c05082eb07c636cc06b8819105e0e341d143e381ca3b9c77685b305920bac02080bf015201bc8f785f70cb63b842d0857517963b5c3e683e3232e2b6469e460581ca3b9c05f80df01aa037476c8db31d060b2403786050e551f86072889f24391cae3f0844d089e3b941d6872b07a212f46fd47e19a1637ec0bf8fb88e571f8439585291d5d227e0728ee701ba039e27c8e8281cb039c06d80e11db236cc6a180e5113e08148348eaf1c124dea44fc0e101b636cc0738ed9017e183c30d8d431dd200cc7758c77089a092c0448eaf05320a7c294885b9faa3b5a41bc44d091103960708d4301ca3a0c408cee91afa05540ae8dfb01ee397a3f0c3d328e211346858dfa8e4b1c0c54e444b8126209c2398b5a88470e7c0ea423d887a202a0dad2d523ba105c0da80f3050608f41898b22882f069c2558d7086774b5400e42d7847252b2126c50901e60a0c10ec2512239068e4de8a93021a24c20a6c29b133a256c87e89208147028c29480a3029a093404987451df60f3c16b833b074244fc18380f908460f2c1e290d300620e74140821d0ae2068c7b78db724b2118a0d1c1a31a1a2fd427185572419028e051814d80fa0284057841681470f1453d80a3227e03e418340a381460e843e940a383fe0f1453d93d5049a028c05d8417029a112a20bd36f07961242051c0a324b90936049945f0e4a0f3c126841727a20e840ff81f70fa609fc05e843710a22a6c88f4725a8be1c9489f830701f214a43a28283291d1c961d085291df5105e1e5945f0a12024c1e283cf049a4f441d081ff03ee1f4c19c841710224cea126c1fd04991b369e390cc8d1f0a04146801c8cc30234a248dde8c3f2fcc1c292e889c34414142888309c20d9a2cbc28528121cd4236858b9f4a3e2c8664485890a4e5225dd105050a17447b24385870a12ec6358ce914ea4ce21c2ccfb097631ac2cb861f184e0dec1c283870bc2162c67a866119f233f46e787290c0e1a3c535872504e646a4366923319391b3621588fd0d9a18dc65b47b59f5a0b6a392c4bb18d63bcc67446cd890a4dba347c37517e5198614289fc8b1712ec63583850b2e19841428f650ba2145c1b486cd0b22162c34781a510dd1b3627e861f184e17841bd8bf30bf21c9436f8e8b15e9198667d861f184e17841bd8bf319f2373c39286df0cc11a3e9748bf28cf3148436688368cc3488c57a461f8c3e12ec635461f97e60dd4535945319d1165e5f9837316e912ee1b68bf286870f2c78f43398f8e3fea173c5a705ce3da47b242d38f6a288a168c37514c9094e30f83731e5908a603990b88367015400e412f8402156202ccfb51225015602a889f00b21cbc8a0828d289e08ea02cd141051a228ca27823b054d01564519141051a0c2444f8a83289e4a941c1856b04860a9c02a8ec70696)))) (q (q (ReplayFast.packedGroup 6 0x2c76c819d1a86021c0048dfb01f603bc73780ed1c7600dc29480850dde0a6414f885a810b01e41fd921d01ae0eac7d48ee907ea395c8a584b91aa1002e0ce80091bf603ec0768e3b02f60a6400583fb243a035c1d5931d07e1002e0ce8d43010e00246fd80fb01de39bc03c80ed1c76002c0758ee7018e00e401b8019018a3ae422786111dca21bc1088ed709f23a0c04282291dd9021e043819d8032019c20e8ee8810f021c0bdcd43001237ec07d80ed1c7603bc73780eb00fe00dc37783fb243a035c1d58ee907ea452c29885e703b636b207dc0fb1dd105a612083d10a5210a20a8c29f20be3b5a043c29900fe0064043934d054503ee77380c7001237ec01c803702a2350c07d8ee5089e45c4062861d07f64874319863b023212bc08b84e281f705446a18ee7018e00246fd803900fe00dc02081251dc6487458180fb0ddd05460c2824b1d0504962038fa081eb138c07a84e8822f00246fd8037098e34cc71d40879a863abc01b8ed91a7a4d02019cee908be00dc00788e909ba11740194041801e0eb40048dfb006e021c02084c71c7634cc31c8fab0c36184c75c8d43030a42a474184dd1b76342a043c0871dce013e22d804e810f021c6a1811709ba42a2043cee3001237ec01b8f9d202213e4741808723ee39ba043cee3010e031c01b80091bf600e402d860d0d360f7c00b81251c76078c022806f00fa00640a8846d017a0b0435741519dc600dc0048dfb0072031c02d860d008a01bc77681511dc20b543574151806e00246fd8039018e016c30883951ef63b62092c03729163e7208bc8e91b66021c1d68ee3003201ac1e8844d1dd200246fd8037030a05cc7418e3b1a1604cc30c4087875a11cc0048dfb07f648747748bd7030a42a426e83d11b663a0c0b9844d1a1638ec30e863b247101061fd8019010e019c020408787f60eb42358fa10032045c04394d11dcd021e00c81251c7611fc27c8475010e3a0c1248db2824b0fec00484c7224e0f4208bc3fb1f4211ac00c844d08b6117c7738db3018e021c71d806701ad021e03780091bf600dc00c80ed204234cc16086390ab2186c6858e828083350c1fd8fa1001237ec01a80371cde045c226845b08be3b9c06b8db3018e38ec0e08041010d045e7d091351f1103ee30786312185039e71d80091bf603b40e18039006e48e431c8fab0c62094c08b40e5819e07ca06bd21d098e3ba2062ceb9018242fa004c0091dd102262048eea80834394a0b40098012003e20d8eea8013035c7718ee9018a350c004804102f605a47418e3b001e12247734041808203940934033902a3b9a004cee901ae3b8c0208d4300123b9c0198f931d0500ce2308db308b63b9477583a71a52350c0608033089a1a7430d8087037606fc8518e6e8013039c01b80d71dc63e747d580cd07fa3ba4072804102f6002409286a503a2185c75c8db28013113406b8ee3008200dc40283df1dca0024474805b1b66183c044861b1cde021ca0b81bb1f2238ea072cee901ee38ec07c8e6f006e505c31c861b00823f0422680d71dc613ac7c9817f1d06350c064800f1dce11848658db281af010438e83ab07a2113406b8e6f01ca04a401580eb01f603dc71d81510a0e3c0c9ed4151875600dc47d83f320d6500477280bb282e18e432486b1033a10c41a782970f99039602083ab07a21c746d380410e3a0eac1e880a301ca376c00c811b00d600ac020871d07560f44051803702a2149428485072906007414a88fb20d61f3449c41518e3a0eac9b2852b0a8e0fd42628ee881cb010438e83ab006223140938ee900821c741d583d10146035c7378037003210440b4817b1a8638ec741938301ca084ca4984e281cb184c064803f00e200dc00c8eaf040a3b6418082c1013d035e02083ab07a2006407c80891d0604a40e78bf528da0fbc248824a811303e40e58128809f0064232848e808312f477440379dd200dc773841500823a0c00c8155006e3b9c02790230405013e01b8ee7011236cc0278d430066030400c81bb01ae124424480bb08ce1194234844d1dc63b9404383a70c321a642178eeb0aea1f3414980a30ae5035e01b84151dcd022601b8ee708c200dc7738489006e3b9c20a8ee8806f00dc0aa909501123b8c0208e830032055406b820303be38ec0ee8e6f00e207847708fb127ee011401b84731a86487406681591bf63a041d0844d1db241bc1638eed0d3e16bc815820681af02247718045006e11cc0208e83037607440e68dfb1cde03bc06b80e39a86487401a8d43019a01c41cc83a11dc23b6480382c71dae53fc9be8d3d0a523b0206bd019006d022601b8155212a350c01b80411d0605540448dfb02b238ec77481df098e0edc2038151129a4cfc7d38eea811305540e892251dd1021616e846d210900de0448ee900320554804847300823a0c13b8e3b03be00dc1fd921d1dd60eac1db84c707ea05444a68fa6806f00dc0dd8db3003205548048d4300663b640428eaf1a7a423c82c94ba810b00dc0dd8db3003205548048d4300663b6406380e31dca0eb407280d70c1e186c5ce828f0109039620d852904860f4c84887d281c7010474182771c76077c01b81bb1b6600640aa90091a8600cc76c80c7089e45c407280e30c3a16cc9be902b1dda106c29484250ada3b8c296907084ef00dc0dd801902aa) (ReplayFast.packedGroup 6 0x1e4a044c47d038a13ea01ec03d0132256201ec9610bb202244a9895f0e7617b401e893f06ee1e4a01ec9610bb2257c2f687150c0e02244a9803d12a202740e5c6c50be9027638a860712be074c4b0813f04721d0448694610f9d00f62ec808912a6257c23b81d1007a029c48585910bea44ac486408992aa2584044895912be11340e5895108fa029c2fa867112ad02664b0808992be026449f808926ea17d204cc299013102264af873b1fb207b44a7837112ae02243c98952813325842ec893f013a258449f803b00aa02620f6c0550075074e4a981bb0e7e1ceca52871683a3254c0dd873b0f2617ca0e5c3cb12a5067624e91288337009ca3f418f848e30a20a7c329029d05ee1be896682e7252c1b9896082a302b405785b0827b0ae41408030826709f4242412587d6179426c90490b9e1342086c10f021a2e0a071c72f027d035e5f180c597b204945cf917f01ae04945cf80c5179a0464071813f107e17cc38b86d90e1e1b1c35c8bc1106627e40998545047212dc085829b0cea1f3a099c47527ca4e1a092c11901ae038c09f883f106608e41a790151f5a2a9a08cc0d701c604fc41981190472045c025901482332f6458784a32026446c6d541178a12086411c9461088600c2071c0d71066038c07389f906ee2c3c5ec9135035e03ec1e288e316020e5c87a82b881f70e0c07ac3c511c5039e051833a81c7405406b80a3251d035e0628bcd23a62faa062c0c501ae251c5f540d781c603145e080d70be61c3c35c849308ea27e40e38455085644345f140d79fb21c5435580c501ae2fac5e08a9f17b20f347e88bb126fe257a071c3cd0a89035e5ec803b018a2f0441985f30e1e1c5436f86b90d56035c2288bb081af17a47e8849b09b62d7c4ed811f11ee0c842fa40c5818a26645f140c59fb217d438786df079e23dc5f540a78b2a4bda04ec5f51d7a24a204cc36f129d02263388954810f176c9ee8536801f003c57940859ac209a478d405ba77e4984278404f952a08ac5824037877a1002019d4cb1e65006637b80178d7e1baa00ac8d123e500467958d7704d63b52005c011079604fc005807b00ee0af403b807b235a00543fb400b8022005c205841d001605c4297852a8017005c20e840b00220d34019800a802f004400b84df0a56102c80f88c4802f005c008852b0a661c0c53e825e802f00441e5813f220e10cc804861f014e02a42d5840b002d00460028433006e137c2058011238e200c3bb80192856050c41640198e323adc2e985cd099d004629383c1006e006400284330f9e2c0400882110b12137c2058005256a135c0b88016802300643e782110a4e00142199447006e01841e583c100322c0404c87cf0422084c1b180111f2a05f40ed862a802300643e78005006e149c20584df0866084400885a7278e0e8c82084d6806f006480480a1118a0b6c07091891f764254002843308160f341e087cf083a08440938fa5006e40247d280a50142425400b834d2282217c7b781d30c5501064ad8e148033102c20e8033083200648c4834d0fde3cfa01bc1db27de29a44d581ed1d5900ce012802b0aa90066205813d1d09005e0ce88451e91003e2cc859515e1002e295900901422312004c9eb06da283a001c00f011200246fd819d1a8600fc007800b1d06000c7728075006e3bac2128eed002e3b9c06680191dd2131c71d811701da18ec8b38d3105923b841ca8ed88033003c07a8ee8802f00642a7800f801e002c7418ee91dd6161477683990bee3b82007c01700163a0c00783fb010a487200bc00b1d063b9c0078033019a005a019c0031dca3b8c40286a50c2e002c741800f001237ec01b8ebb002f41046a1400f9dc6000c77283a71c76003c00b83e5006618e4358842f0aea010429685a680833b8c0018ee5074e38ec007801707ca00cc31c86b1085e1674776403586be4ef2019ce3b001237ec01b8d32802f00246fd80370d423eac699400f9c76003c773844d1dd21054244400f889a000c772800b1d06113c6d9871b17c206ec7378473001237ec0768ee3008a002c7418ee9030a038a005c24b001237ec01b800b002e38ec91c863b0ca6003c04e81f2801f005c71d80091bf603b400783fb00063b9403a80372042365c0648ed91f1e350a00bcee900663b8c7c180171cde07ac01a80031dca003c7c18d43019200fc1fd80750c4e1ac441b8d08806b03fc0f180790012006416080bd08d23bb416482d5059e3b647708ed723263c140ed4033898e4c6a00bcd43019200246fd800b006e191c3ff400f9dd2003c7378079002e078c01994b11a8500ce0018ee5001237ec01b8019007e00d4064805b0c1a1a6c87882c1017a119c4028ee2802f3ba420a80e71b661184244400f9dd200246fd819b0ffe350c3258f810c7605cc91c8e3a801700246fd81bb038639e46d940039dd200246fd8037001e36cc02081251dc6013c773800b018e070c0e08e831cde06146a1921d0006183400b81331c75005e07f8530801f3ba4007801908be005c2468ee6802f006422f8099012e0eb41e88b0d095e00246fd819d1a8600d40dd8ee900660494771807d006e0ff4066805b0c1a183c34d8631023203ac00b80ed01de41cc71d8e6f0a5a078c0c78152810b00640b5806a801700dc043819d1a86002c76c808526fa348c14c8150810b)) (q (ReplayFast.packedGroup 6 0x126c25e84ce825b04b4185830d10de04b42e8830b061a07d424d858d00f600c425e83ab10a50c862c490a50b1907d6096830d06160c242e8849b064207d48e4803107860efc43783ab0b0e163474889cb065a198486b804d05620d040ea81f7073e0ce444a8f6d1a7a15a41518d271e810d06186830926ce3dba196c12d06160c3419091c900620c241e182a710f50c8609685d128e604b4185830d036e08fa096c9050a12145c97f85e9093604b4190839d072e152c16c83408643126c4018320825b4bfc24d8905028e142428b85e9025a0d2484082d8825b0e4c6bf4025865a00ac0128365025a04aa1b2c32d028e0d942538f7d004a04ac1e482a70bd214fc43d4365865a0094863432d804a00b419683d528e21bd2196c4a7028e0c3401685e9065a359c4e68d830c990cb60128147061a17a40959237079e3e649294025805a00940158d69065a48bc1b2923721b90d96253830d00560d92196c4df06590d966c18fdc865b00b401580250bd22642195c36d06320eec08880588647180400e431f878220bc1f585670a0e0f7c26842d58bca1292166c84d06c900462fd8e7d00210b2e8148e7d057105de095909502ee4f4213ed38b147509e61be8686821b243c0868a0102222792105c1c10079082611783190cfe1a04368867883a30dec3434013848e0c142f184ff045e3a2c36e86e70d0a1a5c3338683063e0c8c29b853904da09bc93882d505e2056400941c186da01620dfc36b03a506661ba836d1431050e46e837322d903c61a7838081df14242c489fd1f4a1b32060d17d0be902667a2831b00f201ec03b807d1cee3c3c6e880991cca0cbc1968efd1e9e4e2410580c11c5203bc0e08279033215d42bb864b0cbe05442968e3081833d1404c8e65065201ec787832f065a0b3403c9389028601dc6e88025004e0c6c0608127120a149c11f40c19dfa3b446eb870b0411026603b8dd100f63c3c03c8e77004a3d1418d91f101e218e432480991c5203041958f4f216e06ec0df8f9f1d59030603c8e7701e201dc6e8807b1e1e02840368efd059641dc6b980c12061026618d80791cee47c431f8ff70c72186c078807d1eba01dc6e8807b1e1e3d140e080390c06419c7af938906563bf42fe8e31074e14b47c28f5680b325bc13e897303a225ac3a483f90e2a181c1fe805912f24eac8ef89770b22447c21587170db21c3c35c90fb013237821fec97907f21c5430381d112d609f44b986370b2216642cf897487f33f644bd41d192f60fe40e8897687f319c44b8427d8f0a25ec01e8fd90e1e0fe44b5876112da25ec01d8fd90e2a181c355870f0d721b7c3a6897908f218dc22893030b22016413e897487f325ec7ec870f0bb246044bb83f9133225c21fcc03d0dbe25b40e9822f11d649e20e8c5d90aea0fe401e8fd90e2a1c34303872107fa165487686c50bf216d4175836d06f611cc0e8840d131e1524476440d87fa15d47ec8715007a0db439e81d087fb0fe401e85d9134e140484381d287f30fe401e83fd081a0db44bc89a328a64d8a206c3f9007a0ff42ba8fd90e2a181c362836d06ea07442068911123603ec48a43fd9fb21c3439087150c0e17643a1874712ca165487685f906da2fea1fcc5751fb21c3434287210e2a181c371831b11760fe437885d9007a0ff4182859522161b142db85f911860db42da92fd058e4b8c1ba81d100b24f342068919169a247a206c0a3131a25ac8bf898a87fb15d47ec87150dc60fe44a489a30eba0ff405181d3054e3eb44cf93cd160245fc4d5946b26610ff69b1803c87f30dbc2ba829903a10fde1ba891680b300f44c48059130a0fdc14f836d03da25a21fbc36d12d201644c2837306ea250c011891280b300f44c48059053e14048ac822f03a501664c4837312860164051897d1fb2114c2a241a386fa2d4a087c1a3021e04444d941d383a624dc01e836d125624f40f6803b0be624e48a0870f04e61bc449d930c83a700f41fb836d1256074c4848e9712690fde49e893107ee24bc09f822307ea3f6438b89350db237840f5803d0bb20db41ba833312561e5448443f7927a0fd41fb83cb05450fde23e8933014e24d4338893887eb2a7c1ba89c715c62bac8bf8cfe852317741484253a8be094a1f9c5dd29390fc64ef872487df208485d40c7818e45c21f2c46720890976283825c87c70154959414f8202053a1efc51318f90f461a58d78876f035c5fc40078b46001a1d6c1551e6d0e562849498871b0feca08438b80964e9a1afd1dd154d0d6e85a847085f7143c2c042dd80aa0fe2167c34b1e890b0e28393d5114e134418485bc85472a3c7548ac705860a7c1518a8f15763f6438a860706e60dd453c89b900462b0c362854485872b1c1518a8f054e088c01d836d0bb22aa47bc80550a022b0a151cac7151e0a8c14f803b0bb20db4554918100aa2b0a151ca8f237e028c6f9429f991e2eac14f82a3180e2eaca298de685470c6c514429f86da30c214bc4e10b2d0a562ad82190c4a045c9a94293887a4494788936e851f08fc153427d87d6155c4e1427781761112135c2690005094e08b855a8497142407982111d92290a124c3c514f509068d182bc845714a47a042298b3245ea103c22f15d908161ba892484070dcc4a541d386ea00f20e8c03d06e6250400e890a813b0db401e4099838e) (q (ReplayFast.packedGroup 6 0x194031804703b2024c1ca94871fa212fc0c281d5004a0e7c244811f0f5a15c485e91f4823f018c032804703b2024c24481d5073e0e8424d8395290e3f4425f8185004a0acc2c68589161a0b9c29481e080cb3f440128065069a065a032c025097a05ec032811f05f606342f2817922761c7c551419780c612f48cc8025097a05ec032818d249608e485e4179804a126c2f292ff02f20c4a032c17b097a018c7e8804700ca00940dc83c322760f1c1d585e5032e15a42448dd88373009425e817b031a011c6f6849b023e3f4403180310372133c6c791a31ab239c46b593d5027e0ae41f28829069a0e5c7838f2f06a231720dcc5e5008e047c01284bd02f606340188063039a058c18381b8839b179424d811f004a12f40bd818d0062018c7c3835926de06e69dc909c831b126c8d787190bca134a0bdc49b097a047c0238fd1004a05ec3f380c920b64fa475b417b89363f441d584cf0b9a51a426b40d58bc2361a035c025093617943ed831304264222032c06500d603540eb4047808e073c08f8079004a126c0bd85e51a1e1f6c0c68313042609020c6c0790bca206425e84a482f7056c0238063097a466402384bd00f2018c9dc924a82b73f44012834c808f126c02383ab00c612fc7e88025277e056c245904682b706340318047078612247e8849b097e06141e3802f004a4efc2b4817b037207fc0e682bf05fa056c1cd825b0ade349a0dcc4890cc620540ad4185830a01ac06a81da831b011c1e389b682f70a7c2a282ab050e20a41f08384808f018c24d84bf1fa200949df8079031a06e40bd83d30912011c11c8b010a52149c0828069069a1f6ca49825f03c34fb49be82a2808f0afc15c81cd21ea011a0bdcfd100c6009417f900907a60d3424483a1072e076c68982b500b2205409f817b1e5d06e689f83a10126028c243418d80f206940c68093227e28ac1d08146831b06e4011818c8373069403c806307a600c458082810646063e1cb82b8831b018c1e941799f46145ca57415b8ae60d347a041518eb626041b340639b620f3403184db004a0d342b58f44828f418c15f412d805e145c096406380c60efc1e48b5f023a0bec0a39099006201ec190414780c60efc7e883c90506480c2c68321088220942f2858a825b0a0c19040639fa20f2409682a710f6136c7e883c9025a0a9c03183bf079a126c01293250fce1d6c40c88e3249a09cc1408f7d1af6187c67185a719fa15ac9408f01031e2be2096c063077e0f3409690910eb504b67e88025079a054443d40c980622064a1d40639fa2136c1e4802501924bb40318147205e04b20a3c06316be0f348d583bf1fa20f240a38d6880c736c403183cd0ad5018e5af84db0192056c030806309ad056e1e6849b09b6032408e854b0b9a10a493183cd047e084408e84db01924bb41e4802517d2466c6a3415180761dc2064c3cd09b60f2435d8409081603240f081e70326056c0c640c98192102c20483cd07921aec94984db004a46f40a8802b0426083c1088be9221a0da489e8b5f02b64df456f803b15c9056e0bc8e2082a3126c64d40c9a39200941e48fd107ce032409684a107923f440a3c28128b504b67f4913d012e1f0c15b40c987920a9c1f383eb2766102c2049293077e136c01281e103ce4434459818d0e5a33f40088ade805303240678d52804b009405980290bd2126c7d191bd1cda2c8a012c6fb004a2d7c0968029120a009426d83c91cf6126c01284db13aa04b42f480250052126c0a380b3120a52ac52289c32346450410d81b91bda018c2b583c9054e056a0a3c02509b6126c7be814700524724719402582a209740128029025a126c034827b04ae0a9c8b08829061a12241978f40861b12247138d6f1cc63d8c0ac8d1884af097413d825700520f0c8e48031028e154213dc25d005217a424d91c904f627343e8427ba39217a41c991630fa100d62f481470c5e00d41a4425d816600a409685e9093609741e189050a32468c10d82b9073a0e5c02e425d816600a409685e9289a24120adc5a719fa17ec3aa4025804a126c25e89d4804b472405980290bd2126c0a383b107a600c48d18745004905462b980b382b647240598147036d02ce014890502b60544286849b1b0617a416c80b282b700a4293890482a30f342f480290936360c6bf8147120a1434285812d0ae209ec12e8d4f239e23540a89190804b009409140998b4e3d8a014c029061a0c2c096886f013201dc01881b707860eac1df8e91240a26dc15384890ae60cb44148329064e0c946b78f5b1e9a3aac7318ef9019201d40ad90d8865b12242b993ed065a0bd204cc30b061a0cdc018812d061202644db93fa866f0264096830906160c341a0802928361bec8d8812316bd026619b830d06160c2409681b727f614a404c434194560f3c8de93fa866f0c2c186886f061200a425e81db24f604b49fd8223066e06dc40e880306da0bac44c888921da224219bc30910f60c243b88f771fd50cb67b68e5885eb15a46e041f586160c3401883ed0a220bd4a024029805220bc1d0880280530c2c184812d005236641d081f507864fdc80b8a7283eb0e641d0830b005236641cf8309025a270c0ff81f507860f1c1d5832d15960cfa196c06b061a0c2c184833706be01347348489056637a4153940510522b5a0fac5e90756) (ReplayFast.packedGroup 6 0x53e1a583cb0a0e179c389832f029e008472b835d01724a949bc85ad0d5a1e7c25641ff869600f406b84e3014648ac034839f075a0084811902d05a6495408741e78d8a2eda0e5c5f301ae1c543038bb703961ec45db41e196ca31fa036c06d139d075e036931483ab01b480141cf80da0ea200dc06d0035073603692e282b301b46cb413180da3d4a081c06d1c7d027e036809e819b01b435740c780da1a7a041c06d0c5901de0368fee806714a476140159a26062c00c4005a176087c2838567039a4f6400280151e720f7c0e78033085100560e68567002a441a019c567000a357c20a8f4100663cf42368342806703342b3804507f614b495083a70d3a1a8481586b10c363eac03b83090aba0cd40198f0a80ef159c28385e706ba040c3e780771b8a10b432b8083018d040e18d80eb02064d947298e1702b204c200ac5670a0e4f640028d5f04b20f7c1e583fb0bce517c7f383c115ce00543e782e50206041c9b284450642394c7398e17272e41840ac82991db637120e6c5670399073e2b38df5039b101c7a241c18ec230b20dcc4e9004a13aa0cbcfa50b4e2a6c23494d124b5061699b935682ff08bc10485c30b8a148437284b482f739741654179a886187a0bbd14d175d05ce9658a7e823f2f7c1ba8a5682270bbc8298f6a81bf3ca41348efc819701a47a2806701ba3a7406f899501963c646e282990552478c82f8ec68143179490c400ba12a01a48048fbb0142051c089800b023e2a1ca4b411f879a05da089d09502263eec8324113a12a0afc17f9008819705544ca817f1b8a461c6b18e1680bf4df40018f19058a3c646af80cb05e63ffc02f40e7a93e14aa04ec113154101d6538859514dd006601e8205003210ac4d2809d1e26016200cc9af01ce05cc01e8205007a01d44d6827303a6047c4d480a30031047e87c88f32445006603a89ad04e6264c08f80190af9047e03a8d1881f714142c9857881cf00f4102803d06da016477989a480eb00f40e0803d040a01d44d4803d0046080a03ac06d135e00f43b1875f06e60dd41b6894b124a016414280550f5a4d3c4b3822300e6187c6818247139d01ce1428b8e80e3143c079406f84a61e02036c11f0be61c3c378806d00de047c47888ff03da01c2037c70f0d7220c43f9807500de0dd43cc80a308ae22fa038c88f06da0eda036c0fb0e1e039c0bd811f00761c3439086b90d1601b403a806f02f2213c47785dd00e221fc142819700e60dec26a809321f622e2039c5f923420612038c07100e643da0cbc78f06ea208a0c2c591288622b20bcc0e70e1e05ec38687210d7201b40c28591032e17d43fd81a3100218942ad9461101a2c040bc83c1100d065e0c281b901ce1c3c0bd86b900ea01bc1b681cd0146065c01190fb1179073674f928b00da0a520c6c2850c4a03ba0c2c1b901ce1c3c0bd868b030a06320dcc70f02f61c5437184fd0a12141c42b88ad0b3249bc3e5418d80e201cc2fa87fb225643dc40041858e1e1ae403a806f06da43ec0c68375030906360518197221222f20c2c79722561df2073c70f01ce05ee378807300ea4482073c0e727461fc2073c11f007605ec3f68185027e1f641b683750fbe1db407387e8830b1fa438786b9049644043f2417b86e6047c01d870f10461fec3d485090ce6047c1f981850b22088c2c3813f087a206a07dc70f0de203ec87f817b06e606341b78800831b01542fa417b8e1e1bc407d90ff02f606340dc805528a6236a0dcc70f01f606e41b681cd008e21da0e6c36d226621c20dcc70f01f606e489988128373011c40b418d8e1e03ec37890ff25120154415417b823e1fc40f687df06da1f6207dc18d02f603ec2fa8055100206e41b787d883731c3c0bd85f50d7201b403a806f21f62034126881a81f71c3c0c681b900aa0dcc3f880550d7201d403790fb117a03ec46d41b986da19cc3db81b90fbe089c0c241b986da1ae40cb83750ef9065e051910110d50636411836d10fe01540bd88ee830b01bc03982ac82f7047c03a807321a23f620bcc07500de4d720adce552321052e22087f91f160aea08fc8e51072052c0bc8903023e1e8400e945310c2178448381a900e201d403780730b2a056c8d488c106f6024c33783670ff236920bcc839023e1e840368179242e06a41b987f51032448a0bcc14b1071056e03a806f00e61adc87d414b86da225a08fc3751071031606282a70532146c12140c5818a047c1bb815b093a44747ec870f0dbe0dcc14c851b0295056e1b98eb1018b00ec1b98299036627a41b9811f1332031414e85f4823f00ec1bb82990a36047c1b98fd90e1e18ac36f8055029716a4060411f80760a640d98fd90e1e44cc1dd40af9c0e39140ac8d4c815b0e24605406b80f601f405680af28f10196096823e808f047c2f2804700ca076404980631fa2126c25f818503aa475c0dd802502b6052c28384890e6e0e843ed839900d604040bc88290a763cbc56d896682f304fc15985291abe385c1ab8e7322b6394a0a5c04700ca07540fb8063023e17940ec80931fa200941e9922d0756052c823411f9fa200941a6804700ca076404980631fa2126c25f818503aa009408f84890ae24f541d0825f26fa0a8c0e98d2727da131c29d411f80ca126c031804703b2024c1e983ab023e3f4425f81850912507c17a411f8936))))) (q (q (q (ReplayFast.packedGroup 6 0x16546764013828a32d40298ce317ca02c4610836d18ba004c6768cef08f222aa009c02105422f940298ce311c2239c0098cee81632f941b68c5d0162015467640b1828a32d4677847900a622ac671405385420084692802319de33b42ca8145196a11e414c88e715da1d3c37f87010d721b1c3548cd3008e32fc0f4861f0392007c9bf80b10806116425b80531ac507a615080211a4a008c6778145196a11e4676874f0dfa1c8438086e10dfe1bc457692f123fa30820e4c56705850516677814519c6008405182a0828b051436f8ffd18ba072428e852309fa088c99994cd16d107267fe8c5d0042072467641459a4a1bfc010814503d2024c15041e984920084473882708c633b40f4885104b20a2c0fb80bc84b309244138ced10a2118c0f4843b11ce2eb20f4c63d16d2008412c868f02f207a212ccfc7034a47aa124c4731efe1d3c2da8d8519da164486f861e83ef07dc93341798b2216640bc414580421bfc28d88e7028a2da400e8fd5110620641b481a51c5a16440f4d1b315d9051647380210126112c676828523b6220c17588190b6e448c2c881e8825b2c1c0628bdc823f0f2c00f40218e66096408f826b06ea2f945f185d9028a2f7409685f5004216545e8824917be0d5454b4249969a007c2f79179246504b640e82850c4a04b4a3093f4828b146c12c811f04920512135ca5d04d6280c3c58259023e1ccc2ee814514aa296c13d8a59225618942848591146e212c2f783c10e2a13dc00f427b8e6609ac3c58259023e051452a8a5b140617743c4829921da165434485ef06f60dfc38a86070e9e07341aa8a570a0e09ec40c83c12466007a13dc78b06c60a042688a4c84d7096408f805514b22974010824884b30db492f4249849227c452a81ed14b217642809087137d09262f9870f0de20dd45ee81ed228217d413988f9076d047e50a8375172d008639985f30e1a1c8438786f1061242d48a38021023e0d6c09840218e6608e4010837514ae141c268819480432f7c28384d1004108b628b802b051a0c3c10d80f3251907c606981f109f50726225801c838f143c0038d1b045a16220e0c59914d9063613f93c70575054623a8151096e1b2c36386bd0da611640e384fa82a311d40e281c9270e44c422c40f580d6008c0c640b580d6063200fc01f016a09242ec815101ea15140e0829f0146008c15385ef044608e412c804b1751096612485d902a206ec1b68865185a30ac12bc33302221e4a0e0c0f5049207b42f9870f016a095c1b681c084af09245c280b5803e054402380b4803f007c1b98b3d02a203d4124875103da0de414f401f82a21d4407a824903da0a7ca2f801f1751054612b82490bb203d44e88a0d10120a140f6829f2256156c2a286250b22045c3448d0706f60bac0a880a52199095e12480f506ea2744506878303da0a7c2ad8625022e289a07ac257158a092412b8a0d01ea00ec8a082730be61c3c37888f90a89095e12480f50be61c3c36f88f7049203d401d85f506da30cca298c9081eb03d42fa836d06ea30cc51680b522fe324207ac29f0492095c12c8545141a3f642ca87150d12181c1bd874f04d60dd40c280f5175109ae2a28a270d8a03d451042598492095c14f80a304b215147ec87150c0e1d3c12ecb2706da061212cc24904ae0a7c2a280a31fb21c54303874f00a21c2212bcb3f0ea109362ca86f30e4e3ef2124cbb3049228c2009c299050a1eb49a7822300e6187c009806c84934dc461b8c9522fe02d2120c3f70079087e82f80e284370c3c6e5420982220752102c62500dd056e0ad911e821f04ac1fa81d3021e2aca101d233141907fe2b882488143427c05041e1856a0a9a0e5cc3f06da2eea0d9c0cb27d9023605291dd110e02340a3804a829f4a641af41318396141c18490b50662053a041c0d30105021e2cc84ff063617cc043822925721a2438a8ad30c0e197c98180d30261037e06f8d7281cb0b1c072819b8caa027a0cac1950a0e179c18485d50366066c85a81df8396127a0cdc1950bce066a0d9c5e7032a053c0cdc1b307c5053e2f38507032a42d418481cb05ca00840cd814e839708e4273419b81460dd4526414f8bce0654184814f21910656010836d004240040ca80a306e62ca20cac02106da30ec01085f30e1e19f409f822306da40040ca819b063231542f9836d0e2e1b6438a8607189204440dd887303a9066e01085f30e1e0db40ca86c70b8a0c542598c48832b0654315802106da21e45458239232906560a7819501462a2c11c80210be60db438a8607232a219c436819b112211dc17585ba832b008454585e713ee26ea0a7c3cd029e150c00280210bce06540d9c309069601541c181e0832b17cc387867d04460db4363834b065601642e292d10775053e010836d029e42d443c414f8ace179c1f785070782150c11c83cd00420db400288d105b609447cd8713020e0d2c952805909ca46da010c02107ba2f42010c1cb0796138c0a780211f06515c79f40218be61c5c36c81cb079606cc0f5814f09c6141c2f38021032a064a0d9d45709f506562f3850703960f2c271814f004235740ca8769014606cca2b8f3f27e63c5c7f6826b14ed008601e81ff0042408c0ef8f3f09f23a6a0ffc20327f9053e28381cb07960d2c034803d09c6179c0ff814f073e345c101d365024d) (ReplayFast.packedGroup 6 0x42740a740d18182018401d8013140a007c1ba8a6308fa029c530842108f60df450b406180c20a9c4db83d280c306ec14c809301a205540fe913f00c215cc06e839d072605b40b387d3205209d206ecd5f1b8a4f0c74e40d18ae6211c275804709d101de0f88076818300ec00f8a991fb2207c2b98beb0182055406881bb08fa1e4c053911700262eec2fa81b51611034600f803b17d627cc0688fd90e2e1b6404440d180763f6438786c701a212dc5e340d1807615cc5f580d1003e11f40538f5f002617d44cc848881a300ec54c8573018213745e940c1803e0d3401e80cb082501860be8573019500e64ca80cb069a05c40be818302aa38a47568e651ba200e40e180c301da19441b98ff880b71c0c1314041802600b406080610082016c28485870882162488383c1042223348c683a327d6517c128947d0716287c0688859047503462848589220e46341e68559040203740684041a8be018488385090182162410887cf04a20f341e0805b05c2043c8c58399221e51f41c5942d21ea03fc871916f09ca056c020410fa20e1424060858901ea417a07cc96309dd0306060907f12c645ac07984ee81833e9403083cd0782016c284910713ea0304203840b29fa11bc2518d8b1f1636249be875b09e22bdc56c814b099a376c07c8127219e064a07cd3fd0322074a060c06100b603048b583c10fce3e947c58d89091e0e8c07c81fd01de18aa07cc3cd268e44d427240c181e6018402d80c081e7441ca2f85cb0ba612ac27682d7272d0306883850913ea3e941e0945f09de11042c18ad90b5e3e2c5d6848f0b9a2bdc05b818d0746433c6ed81b103fa4d1c6c990a926fa3832030c05b09121424a4380f880b71424883945f01e6084410e402da8be004c02d806127aa094488e806128be14249ea8251220e0e4401680c109de13c42208faf15b10306a2f806127aa094407e83911f8200b448e80810abe169490c84ef09e250b43eb81ab01fe410ca32848b0402030207ec42104a501862848a43033a01841e3833d01024e5c85893cb0a9a122407cc1b3003d03061d1848b1f1e062a030c19d11a613ba02dc00507820f34009910728be02042198061080e1014205805b0422094401880c128fa452c0d780f9034e46340c880d1a6fa043a060c5830a9a041427a405b8026001404080610816101c1f4843307820f2c1e687e30b4a154c85580130a12441c060805b01a22b647d1947c81a342ac28485d301fa399c9fe820a81831424883945f0182174c25582d7298e1da481c8875241903062ea8fa310320c4c57e90e681030fc4a504061800a158488380811b060f2c1e6945f0abe168c2d280c102263e0ca4b815500c20ce40fc812d074605dc5df88b505b603ac09c8f3f1ca21e1c7988f0901a25202096c1e509e1044e214919d26fa46e49f58e39241a06fa060c55f000a441c04085611b06168c20e84150b4a0f3427284f115820304089812f21c5044ea2f80f905b604a40d48a7681834df41d0864080a7007c0508489213e51d2017c5950be900861c086950105004e010802f0026014c06081ed176903060108013005e17648c08cea80a72f8c010c05302e6004c017802101822ba40f681e8818317cc38786df22fa112c11a4053802600bc02981130be61c3c36f89e122fa4bec0604113802600bc28d81ed018a2dfc096405380a60084089804717a1044e009802f23a62f12029c0130afe00be029820704d600bc02a8b96805f09dc12c802f028a004c7ec81130e2a2c5c55286070c6a0f2c608411384f609dc135802f002609642a18223028a0a1c5e88b0717be044c1228432850f09ac54b427b84d62a5c017801304ee166413581450bb25274583427797c609ae1b9802f002609640a285d916ce17bc38a860704d611e41e58b4484d7004c5bc85b516ae27fc5b14259840e00bc029945f028a004c00f825904d62cac5b38055162e055c11182a7220e1cbc364892d10322d5c446940682af17642f7870d0e2e1b6434287150c0e1c3c33e847d24e248cca0984fb0b3617dc14880ed02ae0562135c02f028a0dcc12cc01f00262a5c583939f17c5081e103802e84933f942848321231609dc405420786da051469c4053805e014c0a2c02101460514103825906da092212cc0131fb21c5430382588493004c1038fd90e2a181c0a280210146092412cc5f50d8a2ee2124c013040e3f6438687210e2a181c0a28021014604fc11c85d9049230f445b8cb11b9e1d3c1bd88a90e11092600982071fb21c5430381450d8a333c103814500263f6438a86070d8a235c38b86d90042028c09f82230bb206ec0238cbb041308241994207828a004c01080a300463f6468e802101461ec45dc41e9952e0db4557414580422f8c3ba801307ea33ac5f1836d18b63f6438786f10e2a1b8c386872103d2051467341e9a79a47f460f41458042004c051813f17c60db462d88df19a202c629482c2805f4b240588c590026176467085ef0e2a1c343038721005e004c2ec802119be1b148768dcf0e9e32b4039c2eb06f611cc2a4402f8026233c0108285269e01cc66e802f1fe208a2058c36d17b900be0178013004207b42008cdd06f649446704053804200744ec401397ca014c6718207028a32d40298ce300260a845f2836d18ba33bc23b88d915922174175807f23b6)) (q (ReplayFast.packedGroup 6 0x17cc88a870e80b7016c02c40e9845e2ad2062c2830d45021e009803b018a013c07480d7010e17cc38a86070e1e0a4c4cc9133179103a601d80c5009e01ac0f685f30e2a181c06b80870fd6004c0559125003e164491940c58be603a42fa40958b920252027c03b0be61c34390870f0de20c6c0628139009e14042ec859511f2373c99e820d0856171c24a812c80e30074598404f8be61c3c36f85230a3600ec2818139018a19dc0438055124e013c7908070809f19dc062803b0272021c493851b0a06050c1a5844d04860514117804f0faa052c2b9841b073a107c69f414b846217cc38a8607114216442da85b70d120b1c7e480d3212a1c146da414580aa40ec95b41438a3600ec09c80c5099619dc0438055256e249c0a180032076013e062803b0272021c493850f0a3617cc38a8607045e09942db85912692013a0a1c03b099619dc02a8f210a36140c038c071002504e6062803b0be61c3c36f823322fa2ddc02a8b33025f0db406b412d89de004a090cd6b0025044e8bf8012820b51544fd40f38946137c95740ef80262fb416880f301de319207cc773002503ce1b68bec81df45fc66c40e183520a141b3934f22d6213202bc057262230fc009917f14720dd45dd4057a4e6015a010c1cb25b217cc38687210e2a181c18d80e110fa16542ec874f21da17e4163802081c30dc41b689f30a2a0bac87640cfa62232aa05dc0bb1982009466b40bb8176033c1848cc90be604c4387870d215a3312067c383078e238c00940bb99ee331c0598cda811742d418481df06b9022604981f706c61354191813280ef16cc910406f8c6e43a4164807680b71594508811113cd015e1b68b86808b00ac60480610a52006a01ec111005b130c199402b805601a400d802b00c2431403380e1005a06242948e20805b14a4065402b808a00b401585f30e2e1b6401e834d0912007c1ba805b138e28fc491805727ad00f61a68489003e00f40c28d5b26a2015c4d9405b80360d342448061003e11f4115402d80c20f3c016802b00c2006c2948489003e17cc38a86ab00b60ffc7af83db030e05d41ce839315fe398c7938f4b00de35bc2b18ef880df1c0c814825b150a08ea02dc01f030a0dd423e94d2805b00ac030801b0a5200b4244801f03664a4c2f98f450e2e12f426e86d91c2e443402d402d80c2006c244802d0a52149c015801f00de521c2f993ed1bb212f426e84b9030e17ac2ea8fa3202a0c4c9e087b1020a03bc15981bd001101be00f8061003612240168529078e149c015808100de022c2eb80890bde37642af8715030e05d42c8860707262bfc80a8f4b08fa35bc2dc8ef90ac6398a045c529078e149c980849b09ba360c57e84d280df007c0d98089260213747a2402da8be14a41e38527103201bc82f8fbf06421f8c1b180f3072600b407c40899f5e154c235911e80b729340448cd08057018404583c70176517c00d85290056212402d81890195016e030801b008a02ec045802b022614a4244801f019e14a4040805a8227450c96940cfa8be0f1c424849f006214246ed80cf1e824df469340cf830e05d46de920918e60acc190402b80c2006c294808b02420f1c02284891fa202ec284945f003e00ac108821304724e5c3f183210b1e525423688c703660e740c4839302ea34847a58fd102aa06ec2f5828910ea2bfc01484f901ca3c9a045c0610176011400d801f019e1224294823b0422084c034834d272e1f8c9f688fb01161532067c0610176517c00d8239008e13a492540bb80360184067804701760d3427485291e8902ee00f80610036033c02385f30e2a181c3558045091208e40dd815503f607f409092d300ce46c47e983c71e460784580914b0a523eb417c92091c6a067c86d8393022602ec7478e41025a0f6c12e83fe825b2bfc7a5802909f2334407285ba8227007c7d780bd1a422bfc1608029033607ca054c0a9093a111c27740cf808a20fc06785f50be61c5430381850e9d033e41f801f008a1dac2ee836d0bde0dcc38a8607003a2c949d58b30808b0f3c030401b80c22a2c0228061027e006c05180cf003d03fe41f8fcb2569033e00e85f30e1e0eec38b86d90e2a181c35586c7096220fc23e84fb0b6a16ec1ff8b790b36033c0e7404580260184545813f0036028c96a911d092a17642f7870f22260eea00dc061003e006c07f8a8b022641d42f9870f0e2a1c5c23e86c70d56181c36c84fb0b6a16ec1ff8403096e02240ae80cf03e60b24022819a8227142409f83c528be18941168143114e034207fc01b00c236ac2ad90148037018409f83cf00c2007c36480ff0036044c2f9870f0e2a1b1c30380130962477424a8f15076e40541ba88191b062942089c74b003e4c2c00dc5f522d217642f7870d0d0a1c54355870f0d8e0dd45368a07138a0c1491884b1096e11f40ab8499092e0454201822504ce006a07fc0610ae2176429584fd01fe17d42f787150e1a1b8c3428375140e2714533926f0bee3f3207fc5d90bde4aec03085710a56174427e85d9003e17bc38786f101fe043c766847d2825043e1fa83b706ea1d9c50440ff8bb217bc38687210e1e03b6378862b2546451c95a40dd8a12034604a801281830dec9284061807601846e480d10076018406080130676493a068c50300c30184068803b01820db40098375142e) (q (ReplayFast.packedGroup 6 0x3c006831b0be61c54303800500020dd42f987150c0e40547f5836d06aa16543bf900103320c7c1014009801240543628fea80030edc2fa926b0e9e16548f486c521da120410182ed00020f2c4f540058be61c54303800d001e00141a5808700de022c006800f000a0d2c043806f0be61c3c1dd8059044604fc38a86070dc6089c18b836d00e62ca40098507013e240202cc5f30e1e1c54303808b06da00f402c408b876e17d405386c508fa047c519406f810e17cc38a86070e1e028c09f82230416022c0ca8095076e17d4037880f0e9e0c7c0c2406f8c0e1aac31b937f0b2201ba04ac36d007a313461c86c51895022e2f9870f0e2a181c03b803d007717cc38a8607076e17d4362803a800b0014019d35b00250016009800d001e4774a29808b0a0e06540028901003e027c09f8489012a088c06b836d164e00cc7a0409fa3ba27b40064095832a17cc38a8607246616440fa408ba8a6022c41f92b506aa46d481b408ba8a647742f9870f0de2028c09f82391602094404580d720a20db48d28c6881170e94a2985f30b4e1c54303808b0fba16642ca836d18cd022e2ec92331e923d1c683801f081e109c17882ed156e3cec39180c680ef313466185b50c6e529c01dc355007501ce36383bb096617042df883f256a08a41aa85990b6a17d403b833280df167c00f406786ea1f7202dc08b0261015e02b83cf0019015e00683cd001a04fc02b91cf003e00ac0598195076a016c24485a70ae20f1c58080a903de019c8b28f590b3a070202dd1cf1f5a0f1c5804057801a04fc7ec87150c0e27dc1e6801f0056179c07f403f9fb21c5430389d728de0bbc8748a3c801b003402d80071b91003602d800d000e1e9a010c12f18c500367ec870d0e421c5430385d90532016c003800f00ae0c6c03790ed0e9e373c36282f105da00043c6808300421a5407840019fb21c54332800706ea0dc41c086910d26196404f8043007e0004006823704dd01be02d806e80af004c02b806f876e001c91f4057800e01847ec870d0e4217646e7805706f60ef4471877080b7016c043800700de17d41b68c6080df016c7ec87150c0e001c039836d00de318a039cfd90e2a181c00383b700df1b14010405b800e4dcc009800700b6003c030806f18c2001c8bf8cd480b7001c030800f002601cc02d8c6322fe335a039cfd90e1a1c8438a86070bb243b43a78dcf00e6015a02dc007184a182c66b8cf300b6004a02bc00700ae033a037c0071846182c678801319aa016e1f585e501e64bba007c05b00de025414c80c5002603f47ec83f50e2a181c0078637019603a40eb87bb07921efa074cad507922b32065c09500de016c00980fd07ea031400f847d014e2b5457080250055003e04a806f00b6004c07e83f5018a003c2ca8ad5079a022c01540c580b6025403780c501fa004a062c0cb00b6031409f82231fb21c5c36c87150c0e17641fa80e90f9217d41048acc81d317647ec870d0e4202541fa80c50e2a181c14c86c50f79032e02d80c5027e3f6438a8607012a01bc1ba87ab1522004c08b85f50d8a0fd2062cfd90e2a181c04a829900de03141ba87a5002610841fa81d70be90316009805b012a028c3b28fd90e2a181c14c806f08420fd40eb89c4812b01bc04a801306764c9a04ac01300b604fc983806f2642024e0d48fbe80b7016c0378007002645fc56e406f800e02545588095063a024c0dd80950be61c5438b86070db20db43d98aab07ea0dcc03781d4812b025406283cf018a0fd47ec87150c0e2a4436287b11f6503160038a98812b001c54c8a8d0f5626cc7ec87150c0e025409f8a9107ea11e453b9303047252340098a9504a2141c268838b28d60f041f693c8812b2a344d98093814629da048c67100250226398852a80b7001c4e0404f8b3218dc6ce40078be61c3c36f89b1000e0a9a01dcc4106da2ef2003c0070122022401d851b009e016c043d4530025013e1c183090e22138c2b982ce800f013c048803b216a001c04385f30e1e1b7c47b86692806088c6e6874505020f0c5a540918be61c3c00380870dbe02449d2836d01d2500a048c5f30e1e001c04385ff06da49fc0744007928a013c0448087007617cc38a86070a3615cc00380911df5001e044851b0ae6013c043803b0be61c543038007012302440dc839d1e890246175801f089a0a640aa834b1d8e032c117813707ea0ac42dd8883049e11cc56881b2800f022428d8573009e01ac01d8299057e0ae4048899504fe0a0c04981550696226c7638f191abe02f49c08007058a0b64001409380b6266400940898112024c01d804f0696046c035801322aa0314a3380ab012a09441a2411b8112021c2f9870f0dbe23dc3348dcc8113024c027927d009e0f24043803b0be61c3c1b680930216046c2ff8223045e3bec8e493d3072e2ab4184808881270f2404385f30e1e013c09c81430126042c2ff82231df6291c1d0830681270f248ec8093227e07641d081a1034a024c3e981470265050e02783c90272021c2f9870f06da476404980590bb246040a185ff0216044489f81d9189607741d087d3028e09fc24284170025050e02781390792021c1b685d923024764111874501d2004c1de8283082e00c209cc3c900b7021c027813905360db49ba892103da016a09cc0870be61c3c2ff822f2586) (ReplayFast.packedGroup 6 0xbfc16f8886805b0004015850f0432495c00285e5005a00ec6a083110a960a9a016c00100561084009402b8002001400d8061005a00ac009843d209900b600280070002006c030802b0f8e02ac665402b800a00ac0008013054e001400d80610a1e179425185d507d62bf426c401b805a006c2e98001223a004a016c01b06160014147401b800a00b42818005000e00b400d80010a1e003c009923b0b22335c7518b588077175492b821900724eea016c0010a1e179c009802d007308641428e66805b006c002802b800e403a014c0050a05006e000850f1202004a002c00128be00140ca831f22de143c00d9107036e00a41e2885f002500a62f3805321920c9c050401b803614a409f401b800200140ca801b042e517c540401b800200140ca85e700aa0b8c00940099fca1b22002c005003e00ac00080810012006c24480a109c600e41c6401b8002006c014824b002500a60008005038e164400f85f30e2a181ca2f8625014648cc80a40098a52006a002c00128be159c00282db0796518400d803d0102003400485910fc6157c15783e9080a43ac9f740098002006c01e945f0ace001416d83cb28c20024006c14901ad0026000801b0bb217c438a860728be159c00282db01d60f2ca3082390102003c2db82eb05e20bb4004834d02aa003406f8f9502e23ab40ac8e64801b0d340aa82eb0002003c203841d030e05d40c087b90abe39648ff81091c8221042d29043038a03949c640099e8a10749be400580020f3400d803d0bb2159c1e583fb0102003c82f823b0fc60a242c885f10e2a1994303800d293a0014272841d02aa00242db82eb00bd00262ec85f10e2a181c0aa818702ea060472087c523fe21040148d07038a03941c9938c800b088c0008575001e00241a681551dfa3c3c907866d0c2200141759143060209c46e880bf2521001606f93e702fa3e54002400d81ae0dcc5ae400980820002002cf291dfa37447878ead130638a2000c001001a00245458005032a02cc2f389f7002500260048001002606ec02b4009800a000400680130012450495281af1516473c10883c7006100262f987150c0e0004006800f079e00ec1ba8008800b000400683cd0055000602c8375001e00340008005005a012400d8fd90e2a181c02285950d8a48cc00f8013169a0f2c1e0805b146901160068001000a00b402c8375003601145a683cb07822944009805b9f5a47745804045801a0004002802d00b20dd41b6801b0472088c2838045014640543cd80b114a101160228155003e3f64387867d00b631146098a3f24e207f408580f880b73f6438786b90cfa0a6423a84930026016c5048a4924e2045447a405b80a247747d68c550626134202cc00f001a0004002802d00920edc2f987150c0e1654919801f169a0f2c0f3401ba176006a024c5d90bde1c5c36c87150c0e1c3c2fa836d06ea01247f59051110a028c09f8c43044602540ea40498bea0dd42ec85ef0e2e1b6438686850e2a181c38786c70092007c00d80450446055402d8333062a016423e923324d213ec16482f103e6193c06688c310a9016653680590961016e00d8223003e331c0ab8c16809317d41ba83cb0ace2d340098a4f11961ed2016c02d007f17d41b692a306e601c2016cfd90e2a181c016801f1e2a20fa016cfd90e2a181c016801d001a0014000800f0796150c01e883f007e0dd40f3403da6d6083c219402d907e00340078fd928de165438a8607005a1b14919811f164900b62ca800f28de00041b691d115f50016000800f000a00f401685f30e1a0124390805b1c5e2dca02dd46f0b2a2cbc0d18b1a805b00f40168005001a028c0cc87ea807b00b40028001001a003c01e80a3202a0d547f5403d8be61c5438686e30d0a016c02e8355007a04d458f405d96ee2c744578b3080b7016c1b791b518d9016e2f987150dc60d549e69212805b0014000800d005a003a01ed3cd162500b62f9870f0e2e1b6438a8607027e088c016836d00ee0dd401e806700b6220402e40679806222c033405b86aa016c62140678be61c5c36c87150c0e1b8c02e93cd20a20754621405d98d20754620402d8be61c5430383b70bea1b141aa8bbc800b00b4002805924f1016e38a86072095016624a911b002500162f987150c0e1b8c000800f00b2001408783550d8a09f202cc00d0be61c5430386e3000200140878595006b48cc08f4005806a17cc38a86e30b4e00040bd800f0bea0dd45038a6d14ce070412392fd000a293c77f84df003d00d6007801d256a4a8c1aa8daa805b00b400e92a8805b17cc38a86070dc60004006800f198600d401680a300b218dc66390af1989016665390af195100b60078001006a330c2f987150dc600b201acc15182e0d5460c402da53a42bc94d40058002003c095834d1c32256c49093cd02190006006800f000e0c6c2f9870f0e2a1c3438b86070e4219140028001069e0c248a0838304e600d42d391a700ba00b4095814d19863874701804301da02ec12085b704d2040c0b040358612141c0ca805b12020b72016c00122820c2475b8005001a469c02e802d00b2172437c402d84e6053409585f30e1e088c108802d006a454a016c12b0b4e13940168e2b00ce27ba02ed141234e0e0c006800f0696017419f8059113a0e8c0b78f97276d016604482a68003)))) (q (q (ReplayFast.packedGroup 6 0x14400290d700a50016002801b00a644d421a84390856024402f81ad035e221c3fe8223027900162c88599000a4494043402180be113401d802100de01042c88005288609fc86f80451a22014a022c4410119010623c805321ae10ac37586bf0e0e16d201dc0510036024404384791b09008600d809100a200ec003847916b5006e0548049076e006c02f80210586014a010c50700a2017c2b3801f012e014c01085e50e6e0544020401b809202a402880f5000e006c04385050b3234dc36280450dfe1bf418490ac809302a4028804900260dc41db805d010e014c00d90d7085611e402f80fb04f2001c02285090886217a02ec3b700a2017c02e86b900a602b400f92b10856435a02ec01b00be017402980ad863e2d3202ec6ff0da61a9c02e801f26fe0752055c5070bce393a054c3cf076e02a4002800700a60104055847d023d02ae0518021246a004c25186c70e9e1c1c36c84fb038a12cc27785c1134102a6051805f0c4a01ba053c0130ce2014a050c04906e2112c010403b80760eda04ec08703a20a5a01dc013084200ea04bc11300a500ee01d863d2392038406c8d1480770a1401d85d1012e0bea01dc06b01c2028402a849d01fa0a14884821924ae00ec2218bad057629cc4718819014a3e9406d8da307260da404e854d238206bc0a991e50029028605080fd0432110c1eb40a1844603f404885d10a1e4414043837b0cd500ee035828524ae00ea04fc57b228a373a04ec4a325ad025e0d78368812b47ec00f402386da008a000c0010209024e000927681230004077408f800205e200ac001002901d600080748117000404e401980020062044c00118e1021e000861e81030004421407780022a22039c001107901c6000877a80df000443d4067800220a2032c001133901860008cfc80bf000441d405d800220d202dc0010f39016600087a280af000462b405380022f6a028c0011785013e00089c8809b0004520404b800229c2024c001174101160008b8c808300045e7403f80022dea01ec0010fed00de0008c46805f0004627402b80022262014c0011125008e0008ab8804300044fd401b80022a82007c00114a500360008a0a801300045254007802617d40009241007e0144000873918dd001601783b6800300340028029014604fc11c80010096004a002c0050012001c01040058be61c5430380090002001c002800f06da0244629400f8002001c020400580120014003800f00460db400d4023a0962f9a007c009000e072a006c009000e4b640008005001a038c004823d0025003600285f30e2a181c2ec8009001e00341b780230c6a52742cc8c4080470024809400d801a0024002800f0046484c76e8b328047000400285f30e2a181c01187b11691008e0048599004618dc5924023801a003c31b8b14801b002400392d9001a002401480050002517c28480e304aa202c01186ad047a10dc6ed802b024e01340479061105e02b47b280b71ede108c1a3402b8ea61d5c05e80ad278e14d2011c0090002001407182490012000400280e310161424a2f844310be39542208029001a417c3f189fd1f4a0ba47c58535233613948048168801b0034003800925b10036000945f15163f946ed905f27be1f8c2c885f300120f3c38a8607001e00348d9863716850026004802b079600dc00080090056150c014802328be4d541468ddb0f9d00de00080090056150c0148023012500ae002803d005646b498e8f8b048600a400082a71a360e5c200402b800a00a401580450ad600f40048001001e090c281806b1bca0e4c01b4045a052097c1308b20807b0004142802903760014007856b00d603842f987150cca1eb401e87d300c900f61118285053215d417582fd056a09b413884bb071e1884785402b80aa0002004c0010012015403040098052001400080230012087c4fe87e305d21d6a014c005000200ac02280b500a600a401e804f0be60db438a8607003e012450783d90549014e01480050331013e02283cd007a0a9c1118045005200040158005016a013c2f9836d06ea17643bc8a0f04ae2872027c0010056001402280b520e900f6000803d008901261ba8028808b00ac0038029000a00043b88375052e297c0608a62805b26547c790648053035c003802d000a2f9c014802b000249441bd940f0ee10106009867117a500b6014800100560014a2f8055076e038c020916f160200b43b785f30e2a181c82587ea808300040148055200100f6284800501a100b6a2f83bd03fd00a60098005001e00a43d7860b075d00a60158001005203f4002802d17222e6c7ed87150c0e412c08c4029800200b4153822300560014007800717ce2e1c73680290c160bac5cc91db050a025c7d28e2c805b00ac0028001001e001c009802d17ce2e1c210860b173100b6000802b000a14243c8402b9b5600ac0028001000e03746e4402b800a17cc38a86070056013c973402b800a17cc38a860706e60dd44ee904b13a5006e00d8c5e8053091c8298fda8037318c8258c3e800b001400d8028800b001c002802b00364b62015c01300024b5400d8007000a372200dc005000e0004015802d00361084665401b800200ac30485a500360a9c7478005001e00e63e3850f136e212c07082850c12495c01d91db1cd2368c109875b00720e4c2a0937c8077) (ReplayFast.packedGroup 6 0x3c0ed807f08b21af435f86d70e0e0752004c01b0166008c00d80b306da015c00d80b306da024c004801502fe024200ac0b3001e028c01b8017002a021a00bc4b7005a1b3c1818d2e8013006c059800f06da00a40158093037602a405180370026005404380ad09123f0425b80090d961b1c0aa86070da6075200ac5990c6e1bfc01d86b90d6a04b2009c479006d003e1db808906ea00740254009895e006409384eb02223892003c5090042005410c40038006001c85a8010800745041408383216a00241a591a700060cfc008823f078e21a2001c00906960e0c8a0805500c2169c00e90b5234e0cfc001813b0022227409483a31c3205ac042808a8013450402a80610b4e021c00e8281254a42d41848011009200c400483c3265602d2004c12300ca08fc8a984e51c55001e8a08281254a42d411f80ab020e01040184001800e02cc02c800f000a0004048800904460042000c3090001003e059800f016600342f0807500b2001c0098273003e00ec00b85f906f60d9c1b1875b00be173409680530766014444384d9099e29cc9df81750745005e39387290dc2181c00b401f8122001c0598075002609cc006805b00b20a640088223003e021c681824700d9007e111803b01221404059800d0bc201642f28fa30a3e22ac36e80a70e4217e41bd92af024a4d2c1b340138166003402c80130de61bc437086ff0022088c00b86c30121005e0598059009e4f342da80870392029a009c8f9266a024404380b100210026059800706124504139800f001219fc3749335005a021a004d14104e6002c1e8800900ca0c642e185c522ee15ea008c01100be02e405282cd0ba6004a008c011103200f400880271a2a001c002801f01220ae42e980b304e60d8404b842b21f20dd437b804b002e013201ec0110ba6221c029812c804f00442e9881900a204b200fc01f078a206200fc5d1000e0c3c18880e7061e0c443e7806706120014059852d004e01dc3a783750dfe1c04383800d009a002435c86c70d521b6406a8459096237841bf80c3039e007a013c3c71031004600280b300ee001401380070166004401e809106ea00062ca804f0002488c36186db04e609348a085e1001900f6016803586ea003a016c03b1b050046003859501660a6404385050bbe0044016809106ea1b1401a804c805b021c28285df0022165412686db0dc2364472485b71d16010c16281cc804f0a140c79104804b01ac14283630e6a005602e881880231bfc37e86f10e42027a005c025005a0d34005804500c60014016804700220244012801507861b54893803f1f6e001c97f9198802b002c00880630912019c1e98f4105aa15a2005c02d004a0d3425e802d008a00f401380151f72002a013c011004e126c264940c807b00940088091008a018c0238027005a006411194030c8612f414c81eb259a4f8c1cc83a102be00f49df8120807b14ec0578e4b014e034c16382f70cf6020a016c4dd093612fc013801100c626dc8de80450ae6001426e8047012200946b48215042608443ed802d007e001c2c481970129009e01e8047000a009c03180a700ed00fe47b806f06ea1b6c40c800d00961784126403d80c6009c01e80a7007d00f61b980a7076d009e0348027007a01e423080630daa4a1c02282bd050201ba03cc03d00d21184031807925b60afc022407980c600f401393e320463e040348461002200640128469008a0afc1a68573072e01e42fb8f4880f33a546aa8d9502ba3fd47074069807a018c244403d80d23f44008809100f2020401e800080f3004403185731d9d01a6012834d1e8200440318572802300441a98025069a01a403183cf00ce12247a0406980220d4c012834d00220d4c00c8525224e018c1e78067091200940348e130a76356c9c9815d02023a6201ec375000900461e7801100c600941a6803c8023004424d811d078e01ec11c8b0110de01e404b407b9fa201c2008c3cf002101de1ba804a8023018c24d80110912019c6c190bd0ae2018404c4011802201dc00c84dd116501de0318077007b12f401e407782aa00941a6403d8912019c79f4027808e006e00e80728023004400e801101ee00941e3801b28be0884018401b802201dc1e3814109ba0f3c07b80630936009c03c88191b062fa4223801b08da01840338f60804f004403b83c7079e03dc01e8027019201c201ec3c7250a01ec02c837728b600f203bc0f70245004601291af01ee018c24d83cf078e00c4050807d1fa2059405b809b1b0642f42b880610b4e374c0088076816f018c9ea939d0ae101f6012816301ee4efc7fa8123014a01f2050c3cf004a46bc07b88c501423fd47e8806e814317340128163014a078c0a0941500fb011c431406380c601160198072804b00940398025006701c400ec045003a01f4050401d8166007405b821b006600c205bc04100ba025a05ac48900ce14b42b88f62816701140508033002601f41dc80c881430114050408b8116013a054c091045e0014040401f87fe007a053c47d003d004e2788012814313cc009409789ea004a046c43d0025017e0d6801280bb110c0094053887e004a028c439002501260d78012808b06a400940418952004a01dc4a300250086a2f820480371194a734005876e004c0108051014e0084028801b0122001c05080070042)) (q (ReplayFast.packedGroup 2 0x864747808d0071004600983750012016400840158026000c0048375001a01640078001050a005417f804f013a18247fd838700be0d9a00ac013001e00040048285011e000c00685e11a2a0094111837b0eb1004e0388009801e0db400d80b30012042c0178111003207f489f8013006e00a400c81fd0376) (q (ReplayFast.packedGroup 1 0x2c1b6805680030004039803300030014004806f00260024007837500b2000400380110026003c1ba80010012000c006801501160274304850f0b4a) (ReplayFast.packedGroup 0 0x600cc002801d0002002c01a40038006001403940038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33975 : (runProg 6 (evenMask 217) (s33975,get4 s33975 0) p33975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h47 h48 h52 h63 h64 h66 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u63 (R u48 (R u47 Z2404 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2407 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2409 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2411 47) 48) 63)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s33975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4259 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z801 96),Z4956,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5427,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3323,(R Z7105 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z263,Z4401,Z263,Z263⟩,⟨Z1054,(R Z5067 u84 84),Z1054,Z1054⟩,⟨(R u48 Z2050 48),(R Z5669 u120 120),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3569,Z7412,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z427 65),(R Z4712 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5197 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3828,(R Z7632 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z588,Z4843,Z588,Z588⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5316 u90 90),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2758,Z6888,Z2758,Z2758⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4290 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4991,Z859,Z859⟩,⟨Z1861,(R (R Z5486 u45 45) u124 124),Z1861,Z1861⟩,⟨Z3378,(R Z7154 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u43 43),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1081 30),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u120 120) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3647,(R Z7459 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z479,Z4747,Z479,Z479⟩,⟨(R Z1364 u28 28),(R Z5220 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6757,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3880,(R Z7714 u44 44),Z3880,Z3880⟩⟩,⟨⟨Z628,(R Z4878 u45 45),Z628,Z628⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5338 u90 90) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2848 u39 39),Z6927,(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4316,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5010 u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1911,Z5537,Z1911,Z1911⟩,⟨Z3430,(R Z7225 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z335 7),(R Z4547 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R (R Z5130 u45 45) u84 84),Z1129,Z1129⟩,⟨Z2217,(R Z5776 u120 120),Z2217,Z2217⟩,⟨Z3689,(R Z7520 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z526,Z4770,Z526,Z526⟩,⟨Z1389,(R Z5255 u120 120),Z1389,Z1389⟩,⟨Z2644,(R Z6804 u52 52),Z2644,Z2644⟩,⟨(R Z3988 u90 90),(R (R Z7761 u28 28) u52 52),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨Z657,(R Z4915 u84 84),Z657,Z657⟩,⟨(R u98 Z1741 98),(R (R Z5370 u90 90) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z185,(R Z4363 u124 124),Z185,Z185⟩,⟨(R Z968 u84 84),Z5043,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1963 98),Z5573,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3503,(R Z7283 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4641 u45 45) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5161 u43 43) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2283,(R (R Z5825 u45 45) u120 120),Z2283,Z2283⟩,⟨Z3778,(R Z7588 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4797 u90 90) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1490,(R Z5286 u45 45),Z1490,Z1490⟩,⟨Z2663,(R Z6847 u28 28),Z2663,Z2663⟩,⟨(R Z4042 u124 124),(R Z7845 u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4934 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1788 u39 39),(R (R Z5393 u45 45) u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7061,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4268 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4963 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1847 98),Z5449,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨Z270,Z4408,Z270,Z270⟩,⟨Z1062,(R (R Z5071 u84 84) u124 124),Z1062,Z1062⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5676 u43 43),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3579,(R Z7421 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z436,(R Z4733 u84 84),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5202 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3833,(R (R Z7648 u28 28) u44 44),Z3833,Z3833⟩⟩,⟨⟨Z592,(R Z4847 u124 124),Z592,Z592⟩,⟨(R u96 Z1584 96),(R Z5323 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6892,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4089 u45 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4298 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z876,Z4996,Z876,Z876⟩,⟨Z1869,(R Z5504 u124 124),Z1869,Z1869⟩,⟨Z3385,(R (R Z7168 u44 44) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z322 71),Z4490,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z5103 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3654,(R Z7479 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4752 u84 84) u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1370,(R Z5226 u43 43),Z1370,Z1370⟩,⟨(R u98 Z2602 98),Z6764,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3884,(R (R Z7728 u44 44) u52 52),Z3884,Z3884⟩⟩,⟨⟨Z635,(R Z4892 u124 124),Z635,Z635⟩,⟨(R u1 Z1674 1),(R (R Z5355 u45 45) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6939,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4334 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z5018 u120 120),Z932,Z932⟩,⟨Z1922,(R Z5542 u43 43),Z1922,Z1922⟩,⟨Z3443,(R Z7246 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4590 u43 43) u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5140 u45 45) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2225,(R (R Z5786 u120 120) u124 124),Z2225,Z2225⟩,⟨Z3710,(R Z7548 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z538,(R Z4781 u120 120),Z538,Z538⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨Z2648,(R Z6814 u44 44),Z2648,Z2648⟩,⟨Z3993,(R (R Z7768 u28 28) u52 52),Z3993,Z3993⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4919 u84 84) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 Z1749 98),(R Z5377 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 Z2955 121),(R Z7018 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4173 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4378,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z976,(R Z5048 u120 120),Z976,Z976⟩,⟨(R u71 Z2013 71),(R Z5578 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3517,Z7300,Z3517,Z3517⟩⟩,⟨⟨Z386,Z4675,Z386,Z386⟩,⟨(R u71 Z1175 71),(R (R Z5168 u45 45) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5830 u45 45) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3784,(R (R Z7593 u28 28) u44 44),Z3784,Z3784⟩⟩,⟨⟨Z576,Z4814,Z576,Z576⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5290 u45 45) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6865 u44 44),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z4053⟩,⟨⟨(R Z754 u111 111),(R Z4940 u90 90),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1797,(R Z5404 u90 90),Z1797,Z1797⟩,⟨(R u121 Z3060 121),Z7075,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4274 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4969,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,(R Z5456 u45 45),Z1853,Z1853⟩,⟨Z3353,(R Z7130 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z289,(R Z4412 u120 120),Z289,Z289⟩,⟨Z1072,(R (R Z5077 u84 84) u90 90),Z1072,Z1072⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5683 u45 45),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3609,Z7439,Z3609,Z3609⟩⟩,⟨⟨Z456,Z4737,Z456,Z456⟩,⟨(R u121 Z1280 121),(R (R Z5206 u90 90) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2547 121),Z6737,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3860,(R Z7688 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z596,(R Z4856 u120 120),Z596,Z596⟩,⟨(R u96 Z1638 96),(R Z5329 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2825,(R Z6897 u44 44),Z2825,Z2825⟩,Z4102⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4303 u90 90) u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z880,(R Z5000 u124 124),Z880,Z880⟩,⟨(R (R Z1895 u39 39) u45 45),Z5526,(R (R Z1895 u39 39) u45 45),(R (R Z1895 u39 39) u45 45)⟩,⟨Z3413,Z7195,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z327 71),(R Z4504 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5109 u84 84),Z1105,Z1105⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z5728 u45 45),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3663,Z7496,Z3663,Z3663⟩⟩,⟨⟨(R Z514 u15 15),(R Z4758 u84 84),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1376,Z5231,Z1376,Z1376⟩,⟨Z2632,(R Z6783 u28 28),Z2632,Z2632⟩,⟨Z3927,(R (R Z7737 u28 28) u44 44),Z3927,Z3927⟩⟩,⟨⟨Z646,(R Z4904 u84 84),Z646,Z646⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5360 u90 90) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2877 u127 127),(R Z6957 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z156,Z4348,Z156,Z156⟩,⟨Z942,(R (R Z5026 u43 43) u120 120),Z942,Z942⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5551 u43 43) u45 45),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z3470,(R (R Z7253 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z343 7),(R Z4630 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2237 u111 111),(R (R (R Z5793 u43 43) u45 45) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3756,(R (R Z7562 u44 44) u52 52),Z3756,Z3756⟩⟩,⟨⟨Z544,(R Z4787 u90 90),Z544,Z544⟩,⟨(R u30 Z1449 30),Z5272,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2655,(R Z6835 u44 44),Z2655,Z2655⟩,⟨Z4010,(R Z7821 u52 52),Z4010,Z4010⟩⟩,⟨⟨Z689,Z4925,Z689,Z689⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5382 u43 43) u45 45) u90 90),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u121 Z2962 121),(R (R Z7032 u44 44) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4383,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5054 u120 120) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2024 u111 111),(R (R Z5584 u120 120) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3524,(R Z7341 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),(R Z4683 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1201,(R Z5183 u84 84),Z1201,Z1201⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5853,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3803,(R Z7603 u52 52),Z3803,Z3803⟩⟩,⟨⟨Z580,(R Z4818 u45 45),Z580,Z580⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5303,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6877,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u48 Z776 48),(R (R Z4944 u45 45) u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1813,(R (R Z5409 u90 90) u120 120),Z1813,Z1813⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7082,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4282 u45 45) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4974,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1857 98),(R Z5470 u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3372,(R Z7136 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z296 u66 66),(R Z4416 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1076,(R (R Z5082 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z5698,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3620,(R Z7448 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z462,(R Z4742 u43 43),Z462,Z462⟩,⟨(R (R Z1312 u28 28) u58 58),Z5216,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2556,(R Z6746 u52 52),Z2556,Z2556⟩,⟨Z3864,(R (R Z7695 u28 28) u52 52),Z3864,Z3864⟩⟩,⟨⟨(R Z620 u15 15),Z4864,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5334 u90 90),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u63 Z2830 63),Z6912,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4307 u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5006,Z897,Z897⟩,⟨Z1902,Z5532,Z1902,Z1902⟩,⟨Z3424,Z7210,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),Z4531,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5113 u84 84) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u98 Z2164 98),(R (R Z5750 u120 120) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3672,(R Z7510 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z520,(R Z4764 u84 84),Z520,Z520⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨(R Z2637 u52 52),(R Z6789 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z3978 u84 84),(R (R Z7752 u28 28) u52 52),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨Z651,(R Z4909 u84 84),Z651,Z651⟩,⟨(R u65 Z1703 65),(R (R Z5365 u45 45) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6980 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z162,Z4356,Z162,Z162⟩,⟨Z961,(R Z5032 u45 45),Z961,Z961⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5560 u45 45),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z3491,Z7273,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z363 71),(R Z4634 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5155 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2241 u111 111),(R (R Z5805 u43 43) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z548,(R Z4793 u90 90),Z548,Z548⟩,⟨(R Z1473 u61 61),(R Z5279 u43 43),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩,⟨Z4034,(R Z7832 u52 52),Z4034,Z4034⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4929 u45 45),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R (R Z5387 u43 43) u90 90) u120 120),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7048,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4388 u43 43),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5061 u84 84),Z1049,Z1049⟩,⟨(R u48 Z2044 48),Z5658,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3547,Z7398,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z418 65),(R Z4700 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R (R Z5188 u84 84) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z5864 u124 124),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3823,(R Z7625 u52 52),Z3823,Z3823⟩⟩,⟨⟨Z584,(R Z4823 u120 120),Z584,Z584⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5308 u124 124),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6884,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4065⟩,⟨⟨(R u96 Z790 96),(R (R Z4949 u90 90) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1817,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1817,Z1817⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7096,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4260 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u112 112),(R Z4958 u45 45),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5428 u120 120),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩,⟨⟨Z267,Z4402,Z267,Z267⟩,⟨Z1056,(R Z5068 u84 84),Z1056,Z1056⟩,⟨(R Z2053 u39 39),(R (R Z5672 u43 43) u45 45),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3570,(R Z7413 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z428 65),(R Z4715 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5198 u90 90),Z1235,Z1235⟩,⟨(R u57 Z2515 57),Z6716,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3829,(R Z7639 u44 44),Z3829,Z3829⟩⟩,⟨⟨Z589,Z4844,Z589,Z589⟩,⟨(R u96 Z1580 96),(R Z5317 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2761,Z6889,Z2761,Z2761⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4992,Z864,Z864⟩,⟨Z1862,Z5495,Z1862,Z1862⟩,⟨Z3380,Z7158,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z319 71),(R Z4479 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5091 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5709 u45 45),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3649,(R Z7470 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4748 u120 120),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1365 u28 28),Z5223,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6759,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3881,(R Z7721 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z629,(R (R Z4880 u45 45) u120 120),Z629,Z629⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5352 u90 90),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2863,(R Z6928 u44 44),Z2863,Z2863⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z5015,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1914,Z5538,Z1914,Z1914⟩,⟨Z3433,(R Z7236 u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z336 7),(R Z4554 u43 43),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5134 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2219,Z5779,Z2219,Z2219⟩,⟨Z3696,(R Z7526 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z529,Z4772,Z529,Z529⟩,⟨Z1390,(R Z5259 u43 43),Z1390,Z1390⟩,⟨Z2645,(R Z6808 u28 28),Z2645,Z2645⟩,⟨Z3989,(R Z7762 u28 28),Z3989,Z3989⟩⟩,⟨⟨Z663,(R Z4916 u84 84),Z663,Z663⟩,⟨(R u98 Z1743 98),(R (R Z5371 u90 90) u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u57 Z2946 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4154 u43 43) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4364 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z969,(R Z5044 u120 120),Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5574 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3505,(R Z7285 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4642 u45 45) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5162 u43 43) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5826 u45 45) u124 124),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3780,(R Z7590 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5287 u45 45),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2664,(R Z6852 u44 44),Z2664,Z2664⟩,⟨(R Z4044 u124 124),(R Z7848 u52 52),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4935 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1790 u39 39) u43 43),(R (R (R Z5394 u45 45) u90 90) u120 120),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨(R u57 Z3033 57),Z7063,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4269 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z4964 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1848 98),Z5450,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3339,(R Z7124 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z271,(R Z4409 u120 120),Z271,Z271⟩,⟨Z1064,(R (R Z5073 u84 84) u90 90),Z1064,Z1064⟩,⟨(R Z2078 u112 112),(R (R Z5677 u43 43) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3591,Z7427,Z3591,Z3591⟩⟩,⟨⟨Z440,Z4734,Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,(R (R Z7650 u28 28) u52 52),Z3854,Z3854⟩⟩,⟨⟨Z593,(R Z4850 u43 43),Z593,Z593⟩,⟨(R u96 Z1585 96),(R (R Z5324 u90 90) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6894,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4092 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4299 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,Z4997,Z877,Z877⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨Z3386,(R Z7169 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),Z4494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1090 30),(R Z5104 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z5719 u43 43),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3656,(R Z7481 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4754 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1372,(R Z5227 u45 45),Z1372,Z1372⟩,⟨(R (R Z2608 u118 118) u122 122),Z6779,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3895,(R Z7732 u52 52),Z3895,Z3895⟩⟩,⟨⟨Z638,(R Z4895 u120 120),Z638,Z638⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5357 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2874 u120 120),Z6941,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4337 u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z5019 u124 124),Z935,Z935⟩,⟨Z1923,Z5547,Z1923,Z1923⟩,⟨Z3445,(R Z7248 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R Z4608 u43 43),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5143 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,(R (R Z5790 u43 43) u45 45),Z2230,Z2230⟩,⟨Z3712,(R Z7555 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z540,(R Z4782 u124 124),Z540,Z540⟩,⟨(R u96 Z1426 96),(R Z5265 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2649,(R Z6816 u52 52),Z2649,Z2649⟩,⟨Z3994,(R Z7780 u52 52),Z3994,Z3994⟩⟩,⟨⟨Z679,(R Z4921 u90 90),Z679,Z679⟩,⟨(R u98 Z1750 98),(R Z5378 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u121 Z2956 121),(R Z7020 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4379,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z982,(R Z5049 u124 124),Z982,Z982⟩,⟨(R u71 Z2016 71),(R Z5579 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3519,Z7302,Z3519,Z3519⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨Z1182,(R (R (R Z5169 u45 45) u84 84) u120 120),Z1182,Z1182⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5832 u45 45) u120 120),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3787,(R (R Z7595 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨Z577,Z4815,Z577,Z577⟩,⟨(R Z1499 u125 125),Z5298,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6869,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z4054⟩,⟨⟨Z758,(R Z4941 u90 90),Z758,Z758⟩,⟨Z1799,(R (R Z5405 u90 90) u120 120),Z1799,Z1799⟩,⟨(R (R Z3069 u124 124) u127 127),Z7077,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4970 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,(R Z5461 u120 120),Z1854,Z1854⟩,⟨Z3355,(R Z7132 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z293,(R Z4413 u124 124),Z293,Z293⟩,⟨Z1073,(R (R Z5078 u84 84) u90 90),Z1073,Z1073⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5684 u45 45) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3610,(R Z7442 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨(R Z1282 u90 90),Z5208,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2548 121),(R Z6738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,(R Z7690 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z597,(R Z4857 u124 124),Z597,Z597⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5330 u90 90),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2826,(R Z6899 u52 52),Z2826,Z2826⟩,Z4105⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4304 u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5002,Z882,Z882⟩,⟨(R (R Z1897 u39 39) u45 45),Z5528,(R (R Z1897 u39 39) u45 45),(R (R Z1897 u39 39) u45 45)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),(R Z4506 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5110 u84 84),Z1108,Z1108⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5729 u45 45) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3665,(R Z7497 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4759 u43 43) u84 84),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1377,(R Z5232 u120 120),Z1377,Z1377⟩,⟨Z2633,Z6786,Z2633,Z2633⟩,⟨Z3931,(R (R Z7739 u28 28) u52 52),Z3931,Z3931⟩⟩,⟨⟨Z647,(R (R Z4905 u84 84) u90 90),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5361 u90 90) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2888,(R Z6961 u28 28),Z2888,Z2888⟩,(R Z4133 u84 84)⟩⟩,⟨⟨⟨Z157,Z4352,Z157,Z157⟩,⟨Z943,(R (R Z5027 u43 43) u124 124),Z943,Z943⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5553 u43 43),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z3471,(R (R Z7255 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z344 7),(R Z4631 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5149 u45 45) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2238 u111 111),(R (R (R Z5794 u43 43) u45 45) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3759,(R Z7563 u44 44),Z3759,Z3759⟩⟩,⟨⟨Z545,(R Z4788 u90 90),Z545,Z545⟩,⟨(R u30 Z1455 30),Z5273,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2656,(R Z6837 u52 52),Z2656,Z2656⟩,⟨(R Z4014 u43 43),(R Z7823 u44 44),(R Z4014 u43 43),(R Z4014 u43 43)⟩⟩,⟨⟨(R Z699 u94 94),Z4926,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5384 u43 43) u90 90),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u121 Z2963 121),(R Z7036 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4385 u43 43),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5057 u84 84) u90 90),Z1023,Z1023⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨Z3528,(R (R Z7360 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z401 1),Z4695,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u32 32),(R (R Z5184 u84 84) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5854 u120 120),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3805,Z7613,Z3805,Z3805⟩⟩,⟨⟨Z581,Z4820,Z581,Z581⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5304 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z6879 u44 44) u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R Z4058 u90 90)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4946 u90 90),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1814,(R (R Z5410 u90 90) u124 124),Z1814,Z1814⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7084,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4283 u45 45) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4975,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1858 98),(R (R Z5478 u43 43) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z3373,(R Z7143 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z298 u66 66),Z4470,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1077,(R (R Z5083 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z5699 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3642,(R (R Z7449 u28 28) u44 44),Z3642,Z3642⟩⟩,⟨⟨Z467,(R Z4743 u45 45),Z467,Z467⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨Z2560,Z6749,Z2560,Z2560⟩,⟨Z3866,(R Z7696 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4865 u120 120),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1649 96),(R Z5335 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u63 Z2834 63),(R Z6915 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4308 u90 90) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5007,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1903,(R Z5533 u43 43),Z1903,Z1903⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5127 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u98 Z2171 98),(R Z5764 u45 45),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3674,(R Z7512 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z522,(R (R Z4765 u84 84) u120 120),Z522,Z522⟩,⟨Z1385,(R Z5249 u43 43),Z1385,Z1385⟩,⟨Z2640,(R Z6791 u52 52),Z2640,Z2640⟩,⟨(R Z3985 u90 90),(R Z7753 u28 28),(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩,⟨⟨Z652,(R Z4910 u84 84),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5367 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6982 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4358 u120 120),Z163,Z163⟩,⟨(R Z964 u84 84),(R (R Z5033 u45 45) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1951 98),(R (R Z5563 u45 45) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3495,(R Z7276 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z364 71),(R Z4635 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5157 u43 43) u45 45) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2270,(R (R Z5811 u43 43) u120 120),Z2270,Z2270⟩,⟨Z3763,Z7583,Z3763,Z3763⟩⟩,⟨⟨Z551,(R Z4794 u90 90),Z551,Z551⟩,⟨Z1484,(R Z5281 u43 43),Z1484,Z1484⟩,⟨Z2660,(R Z6843 u28 28),Z2660,Z2660⟩,⟨(R Z4038 u120 120),(R Z7835 u52 52),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4931,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,(R (R (R Z5388 u43 43) u90 90) u124 124),Z1765,Z1765⟩,⟨(R u57 Z3020 57),(R Z7049 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4390 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,(R Z5062 u84 84),Z1050,Z1050⟩,⟨(R u48 Z2045 48),(R Z5661 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3550,Z7400,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z421 65),(R Z4703 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R Z5193 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R Z5866 u120 120) u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3824,Z7626,Z3824,Z3824⟩⟩,⟨⟨Z585,(R Z4824 u124 124),Z585,Z585⟩,⟨Z1553,(R (R Z5310 u120 120) u124 124),Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u61 61),Z6885,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4066⟩,⟨⟨Z795,(R (R Z4950 u90 90) u124 124),Z795,Z795⟩,⟨Z1818,Z5419,Z1818,Z1818⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩,(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4960,Z811,Z811⟩,⟨(R u98 Z1845 98),(R Z5445 u43 43),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3328,(R Z7114 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z268,Z4405,Z268,Z268⟩,⟨Z1058,(R Z5069 u84 84),Z1058,Z1058⟩,⟨Z2057,(R Z5674 u43 43),Z2057,Z2057⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5199 u43 43) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2518 57),(R Z6721 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3830,(R Z7641 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z590,Z4845,Z590,Z590⟩,⟨(R u96 Z1581 96),(R (R Z5319 u45 45) u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4294 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z866,(R Z4993 u43 43),Z866,Z866⟩,⟨Z1863,(R Z5496 u120 120),Z1863,Z1863⟩,⟨Z3382,(R Z7163 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),(R Z4480 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1084 30),(R (R Z5094 u45 45) u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2123 121),Z5711,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3651,(R Z7472 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z488 u66 66),(R Z4749 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1368,Z5224,Z1368,Z1368⟩,⟨(R u98 Z2589 98),(R Z6760 u44 44),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3882,(R Z7723 u44 44),Z3882,Z3882⟩⟩,⟨⟨Z631,(R (R Z4881 u45 45) u124 124),Z631,Z631⟩,⟨Z1659,(R Z5353 u90 90),Z1659,Z1659⟩,⟨Z2864,Z6931,Z2864,Z2864⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5016,Z917,Z917⟩,⟨Z1919,(R Z5539 u120 120),Z1919,Z1919⟩,⟨Z3437,(R Z7238 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z337 7),(R Z4558 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R Z5135 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,(R Z5780 u120 120),Z2223,Z2223⟩,⟨Z3707,(R (R Z7527 u28 28) u44 44),Z3707,Z3707⟩⟩,⟨⟨Z531,Z4774,Z531,Z531⟩,⟨Z1391,(R Z5260 u45 45),Z1391,Z1391⟩,⟨Z2646,Z6809,Z2646,Z2646⟩,⟨Z3990,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3990,Z3990⟩⟩,⟨⟨(R u30 Z664 30),(R Z4917 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 Z1744 98),(R (R Z5374 u45 45) u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u57 Z2947 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4373,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z971,(R Z5045 u124 124),Z971,Z971⟩,⟨(R u71 Z2007 71),(R Z5575 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3512,(R (R Z7288 u44 44) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4643 u45 45) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z5166 u45 45) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5828 u45 45),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3782,(R Z7591 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z574,(R Z4810 u120 120),Z574,Z574⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5288 u45 45),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2665,(R Z6854 u52 52),Z2665,Z2665⟩,⟨(R Z4049 u84 84),(R (R Z7851 u44 44) u52 52),(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4937 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1791 u39 39) u43 43),(R (R (R Z5395 u45 45) u90 90) u124 124),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u121 Z3058 121),(R Z7064 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4271 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z828 1),Z4967,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1850,(R Z5451 u120 120),Z1850,Z1850⟩,⟨Z3351,(R Z7126 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z287,(R Z4410 u120 120),Z287,Z287⟩,⟨Z1067,(R (R Z5074 u84 84) u90 90),Z1067,Z1067⟩,⟨(R Z2079 u120 120),(R (R Z5678 u43 43) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3598,(R Z7434 u28 28),Z3598,Z3598⟩⟩,⟨⟨Z452,(R Z4735 u90 90),Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z5204 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2542 121),Z6734,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3858,(R Z7671 u52 52),Z3858,Z3858⟩⟩,⟨⟨Z594,(R Z4851 u45 45),Z594,Z594⟩,⟨(R Z1605 u127 127),(R (R Z5325 u90 90) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6895,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4097⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4300 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z4998,Z878,Z878⟩,⟨(R (R Z1893 u39 39) u45 45),Z5522,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨Z3388,(R Z7186 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z325 71),Z4495,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1099 u54 54),(R Z5105 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2131,(R Z5726 u45 45),Z2131,Z2131⟩,⟨Z3658,(R (R Z7484 u44 44) u52 52),Z3658,Z3658⟩⟩,⟨⟨Z493,(R Z4756 u84 84),Z493,Z493⟩,⟨Z1373,Z5229,Z1373,Z1373⟩,⟨Z2613,Z6780,Z2613,Z2613⟩,⟨(R Z3903 u84 84),(R Z7734 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z641,(R Z4899 u124 124),Z641,Z641⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5358 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6942 u44 44),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4338 u45 45),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z5021 u43 43) u45 45),Z938,Z938⟩,⟨Z1924,(R Z5548 u120 120),Z1924,Z1924⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4614 u43 43) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5144 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,(R (R Z5791 u43 43) u45 45),Z2235,Z2235⟩,⟨Z3713,(R Z7557 u44 44),Z3713,Z3713⟩⟩,⟨⟨Z541,(R Z4784 u90 90),Z541,Z541⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5269 u45 45),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2651,(R Z6829 u28 28),Z2651,Z2651⟩,⟨Z3996,(R Z7789 u52 52),Z3996,Z3996⟩⟩,⟨⟨Z680,Z4922,Z680,Z680⟩,⟨(R u98 Z1752 98),(R (R Z5379 u90 90) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2957 121),(R Z7027 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z194,Z4380,Z194,Z194⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5051 u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z5581 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3521,(R Z7303 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z389 1),Z4677,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R (R (R Z5170 u45 45) u84 84) u124 124),Z1189,Z1189⟩,⟨Z2339,(R (R Z5833 u45 45) u124 124),Z2339,Z2339⟩,⟨Z3789,(R Z7596 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z578,Z4816,Z578,Z578⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5300 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6874 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4055⟩,⟨⟨(R u48 Z771 48),(R Z4942 u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1805,(R (R Z5406 u90 90) u124 124),Z1805,Z1805⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7078 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u43 43) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4971 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1855 98),Z5468,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z3357,(R (R Z7133 u28 28) u44 44),Z3357,Z3357⟩⟩,⟨⟨(R Z294 u66 66),(R Z4414 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1074,(R (R (R Z5079 u43 43) u84 84) u90 90),Z1074,Z1074⟩,⟨Z2083,(R (R Z5685 u45 45) u124 124),Z2083,Z2083⟩,⟨Z3611,(R Z7444 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z460,Z4740,Z460,Z460⟩,⟨(R u30 Z1294 30),Z5211,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2550 121),Z6743,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3862,(R Z7692 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z598,Z4862,Z598,Z598⟩,⟨(R u96 Z1640 96),(R (R Z5331 u43 43) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u63 Z2827 63),Z6900,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4305 u90 90) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,(R Z5003 u43 43),Z887,Z887⟩,⟨Z1899,(R Z5529 u120 120),Z1899,Z1899⟩,⟨Z3418,(R Z7198 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z329 71),(R Z4518 u43 43),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5111 u84 84),Z1114,Z1114⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z5730 u45 45) u124 124),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3670,(R Z7499 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R Z4760 u45 45) u84 84),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1378,(R Z5233 u124 124),Z1378,Z1378⟩,⟨(R Z2634 u52 52),Z6787,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z3939 u43 43),(R Z7749 u28 28),(R Z3939 u43 43),(R Z3939 u43 43)⟩⟩,⟨⟨Z649,(R Z4906 u84 84),Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z5363 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6969 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨Z160,Z4353,Z160,Z160⟩,⟨Z954,(R Z5030 u45 45),Z954,Z954⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5556 u43 43) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3472,Z7258,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R Z4632 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5153 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,(R Z5803 u43 43),Z2239,Z2239⟩,⟨Z3760,(R Z7566 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z546,(R (R Z4790 u43 43) u90 90),Z546,Z546⟩,⟨Z1458,(R Z5275 u124 124),Z1458,Z1458⟩,⟨Z2657,(R Z6839 u28 28),Z2657,Z2657⟩,⟨(R Z4018 u45 45),(R Z7825 u52 52),(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4927,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5385 u43 43) u90 90),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7042,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4386 u43 43),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5058 u84 84),Z1044,Z1044⟩,⟨(R u48 Z2041 48),(R Z5654 u43 43),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3545,(R Z7381 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z402 1),Z4696,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1205,(R (R Z5185 u84 84) u124 124),Z1205,Z1205⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5855 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3806,(R Z7614 u44 44),Z3806,Z3806⟩⟩,⟨⟨Z582,Z4821,Z582,Z582⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5305 u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2719,(R Z6880 u44 44),Z2719,Z2719⟩,(R Z4059 u90 90)⟩,⟨⟨Z785,(R Z4947 u90 90),Z785,Z785⟩,⟨Z1815,(R (R Z5412 u90 90) u120 120),Z1815,Z1815⟩,⟨(R u63 (R u47 Z3228 47) 63),Z7090,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4284 u45 45) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4976 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1859 98),(R Z5484 u45 45),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z305 7),Z4474,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1078 30),(R (R Z5084 u84 84) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2115 121),(R Z5700 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3644,(R (R Z7451 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨Z470,Z4745,Z470,Z470⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z6753,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3868,(R Z7703 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4866 u124 124),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5336 u90 90),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u63 Z2836 63),(R Z6922 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨Z88,Z4313,Z88,Z88⟩,⟨(R (R Z913 u66 66) u84 84),Z5008,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1905,(R Z5534 u45 45),Z1905,Z1905⟩,⟨Z3427,Z7218,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),Z4539,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5128 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u98 Z2177 98),(R (R Z5765 u45 45) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3675,Z7517,Z3675,Z3675⟩⟩,⟨⟨Z523,(R (R Z4766 u84 84) u124 124),Z523,Z523⟩,⟨Z1387,(R Z5250 u45 45),Z1387,Z1387⟩,⟨Z2642,(R Z6796 u28 28),Z2642,Z2642⟩,⟨(R Z3986 u90 90),(R (R Z7757 u28 28) u52 52),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨Z653,(R Z4911 u84 84),Z653,Z653⟩,⟨(R u98 Z1739 98),(R Z5368 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u57 Z2939 57),(R Z6988 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4360 u120 120),Z164,Z164⟩,⟨(R Z966 u84 84),(R (R Z5034 u45 45) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R (R Z5564 u45 45) u124 124),Z1954,Z1954⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4638 u45 45) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5159 u43 43) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2272,(R Z5823 u45 45),Z2272,Z2272⟩,⟨Z3775,(R Z7584 u44 44),Z3775,Z3775⟩⟩,⟨⟨Z557,(R Z4795 u90 90),Z557,Z557⟩,⟨Z1485,(R (R Z5282 u43 43) u120 120),Z1485,Z1485⟩,⟨Z2661,(R (R Z6844 u28 28) u44 44),Z2661,Z2661⟩,⟨(R Z4040 u120 120),(R (R Z7838 u44 44) u52 52),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩,⟨⟨(R u71 Z733 71),Z4932,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,(R (R Z5391 u45 45) u90 90),Z1768,Z1768⟩,⟨(R u57 Z3022 57),(R Z7051 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4397,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z5063 u84 84),Z1051,Z1051⟩,⟨(R u48 Z2047 48),Z5667,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3564,Z7404,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),(R Z4704 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R Z5194 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2507,(R (R Z5869 u120 120) u124 124),Z2507,Z2507⟩,⟨Z3826,(R (R Z7628 u44 44) u52 52),Z3826,Z3826⟩⟩,⟨⟨Z586,Z4838,Z586,Z586⟩,⟨(R u63 Z1566 63),(R Z5313 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6886,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4067⟩,⟨⟨(R u96 Z796 96),Z4952,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨Z3319,Z7098,Z3319,Z3319⟩,(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4267 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1846 98),Z5448,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3335,(R Z7118 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z269,Z4406,Z269,Z269⟩,⟨Z1060,(R (R Z5070 u84 84) u120 120),Z1060,Z1060⟩,⟨Z2069,(R Z5675 u43 43),Z2069,Z2069⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5200 u45 45) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3831,(R Z7647 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z591,(R Z4846 u120 120),Z591,Z591⟩,⟨(R u96 Z1582 96),(R Z5321 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6891 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4086 u43 43)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4296 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R Z4994 u45 45),Z875,Z875⟩,⟨Z1864,(R Z5501 u124 124),Z1864,Z1864⟩,⟨Z3384,(R Z7165 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z321 71),(R Z4482 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1087 30),(R (R Z5099 u84 84) u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),Z5712,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3653,Z7474,Z3653,Z3653⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4751 u84 84),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1369,Z5225,Z1369,Z1369⟩,⟨(R u98 Z2596 98),(R Z6762 u52 52),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3883,(R Z7725 u52 52),Z3883,Z3883⟩⟩,⟨⟨Z632,(R Z4891 u120 120),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5354 u43 43) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6936 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z5017,Z926,Z926⟩,⟨Z1920,(R Z5540 u124 124),Z1920,Z1920⟩,⟨Z3441,Z7243,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),Z4571,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5136 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,(R Z5783 u120 120),Z2224,Z2224⟩,⟨Z3708,(R (R Z7529 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z535,Z4778,Z535,Z535⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3991,(R (R Z7765 u28 28) u44 44),Z3991,Z3991⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4918 u84 84) u120 120),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 Z1746 98),(R Z5376 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7007 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4376,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z973,Z5047,Z973,Z973⟩,⟨(R u71 Z2010 71),Z5577,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3515,(R Z7297 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4644 u45 45) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5167 u45 45) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2292 u124 124),(R (R Z5829 u45 45) u120 120),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3783,(R Z7592 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z575,(R Z4811 u124 124),Z575,Z575⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5289 u45 45) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2695,Z6864,Z2695,Z2695⟩,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z4938 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1796,(R Z5403 u90 90),Z1796,Z1796⟩,⟨(R u121 Z3059 121),(R Z7072 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4222 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4272 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4968,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1852,(R Z5455 u43 43),Z1852,Z1852⟩,⟨Z3352,(R Z7128 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z288,(R Z4411 u120 120),Z288,Z288⟩,⟨Z1070,(R (R Z5076 u84 84) u90 90),Z1070,Z1070⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5681 u45 45),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3608,Z7437,Z3608,Z3608⟩⟩,⟨⟨Z453,Z4736,Z453,Z453⟩,⟨(R u121 Z1279 121),(R (R Z5205 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2544 121),Z6735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3859,(R (R Z7683 u44 44) u52 52),Z3859,Z3859⟩⟩,⟨⟨Z595,Z4853,Z595,Z595⟩,⟨(R u96 Z1637 96),(R Z5328 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4302 u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R Z4999 u120 120),Z879,Z879⟩,⟨(R Z1894 u39 39),(R Z5523 u43 43),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3390,(R Z7192 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z326 71),(R Z4502 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R (R Z5107 u45 45) u84 84),Z1103,Z1103⟩,⟨Z2136,(R Z5727 u45 45),Z2136,Z2136⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z496,(R Z4757 u84 84),Z496,Z496⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨Z2629,Z6782,Z2629,Z2629⟩,⟨Z3915,(R Z7736 u28 28),Z3915,Z3915⟩⟩,⟨⟨Z644,(R (R Z4901 u120 120) u124 124),Z644,Z644⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5359 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6955 u44 44),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z141,Z4347,Z141,Z141⟩,⟨Z940,(R Z5025 u43 43),Z940,Z940⟩,⟨Z1928,(R Z5549 u124 124),Z1928,Z1928⟩,⟨Z3469,(R Z7252 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),(R Z4628 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5145 u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2236 u111 111),(R (R Z5792 u43 43) u45 45),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3715,(R Z7559 u52 52),Z3715,Z3715⟩⟩,⟨⟨Z543,(R Z4785 u90 90),Z543,Z543⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨Z2652,Z6834,Z2652,Z2652⟩,⟨Z4002,(R (R Z7792 u44 44) u52 52),Z4002,Z4002⟩⟩,⟨⟨Z683,Z4923,Z683,Z683⟩,⟨(R u98 Z1755 98),(R (R Z5380 u90 90) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u121 Z2961 121),(R Z7029 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4382,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5052 u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z5582 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3522,(R Z7322 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z392 1),Z4679,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R (R Z5181 u84 84) u124 124),Z1195,Z1195⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z5835 u45 45) u120 120) u124 124),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3801,(R Z7601 u44 44),Z3801,Z3801⟩⟩,⟨⟨Z579,(R Z4817 u43 43),Z579,Z579⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5301 u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6876 u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z4056⟩,⟨⟨(R u48 Z773 48),(R (R Z4943 u43 43) u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1808,(R Z5408 u90 90),Z1808,Z1808⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7080 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4279 u43 43) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4973,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1856 98),Z5469,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z3359,(R (R Z7135 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z295 u66 66),(R Z4415 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1075,(R (R (R Z5080 u45 45) u84 84) u90 90),Z1075,Z1075⟩,⟨(R u57 Z2091 57),(R Z5695 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3613,(R Z7446 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z461,Z4741,Z461,Z461⟩,⟨(R u30 Z1305 30),(R Z5214 u45 45),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2551 121),(R Z6744 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3863,(R (R Z7693 u28 28) u44 44),Z3863,Z3863⟩⟩,⟨⟨Z599,Z4863,Z599,Z599⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5332 u45 45) u90 90),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2829,(R Z6907 u28 28),Z2829,Z2829⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4306 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z889,(R Z5004 u45 45),Z889,Z889⟩,⟨Z1900,(R Z5530 u124 124),Z1900,Z1900⟩,⟨Z3422,(R Z7200 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),(R Z4524 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R (R Z5112 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z5745 u124 124),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3671,(R Z7508 u44 44),Z3671,Z3671⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z4762 u84 84),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨(R Z2635 u52 52),Z6788,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3974,(R (R Z7750 u28 28) u44 44),Z3974,Z3974⟩⟩,⟨⟨Z650,(R Z4907 u84 84),Z650,Z650⟩,⟨(R u65 Z1701 65),(R (R Z5364 u43 43) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6978 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z161,Z4355,Z161,Z161⟩,⟨Z958,(R Z5031 u45 45),Z958,Z958⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5557 u43 43) u124 124),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z3489,Z7264,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),(R Z4633 u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5154 u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2240 u111 111),(R (R Z5804 u43 43) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3761,(R Z7568 u28 28),Z3761,Z3761⟩⟩,⟨⟨Z547,(R (R Z4791 u45 45) u90 90),Z547,Z547⟩,⟨Z1461,(R (R Z5277 u43 43) u45 45),Z1461,Z1461⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z4030,(R (R Z7828 u44 44) u52 52),Z4030,Z4030⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4928 u43 43),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5386 u43 43) u90 90),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4387 u43 43),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5059 u84 84),Z1046,Z1046⟩,⟨Z2042,(R Z5655 u45 45),Z2042,Z2042⟩,⟨Z3546,(R (R Z7393 u44 44) u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z415 65),(R Z4699 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u32 32),(R (R Z5187 u84 84) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5857 u120 120),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3808,(R Z7623 u44 44),Z3808,Z3808⟩⟩,⟨⟨Z583,Z4822,Z583,Z583⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5307 u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2735,(R Z6883 u52 52),Z2735,Z2735⟩,(R Z4060 u90 90)⟩,⟨⟨(R u96 Z787 96),(R Z4948 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1816,(R (R Z5413 u90 90) u124 124),Z1816,Z1816⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7091 u44 44),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4289 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4977 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1860 98),(R (R Z5485 u45 45) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3376,Z7153,Z3376,Z3376⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),(R Z4477 u43 43),(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨Z1079,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z5702 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3645,Z7454,Z3645,Z3645⟩⟩,⟨⟨Z473,Z4746,Z473,Z473⟩,⟨(R Z1363 u28 28),(R Z5219 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6754 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3875,Z7713,Z3875,Z3875⟩⟩,⟨⟨Z626,(R (R Z4873 u43 43) u120 120),Z626,Z626⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5337 u90 90) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u63 Z2840 63),Z6925,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4315,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5009 u120 120),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1908,Z5536,Z1908,Z1908⟩,⟨Z3428,Z7222,Z3428,Z3428⟩⟩,⟨⟨Z334,(R Z4543 u120 120),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5129 u43 43) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5766 u45 45) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3677,(R Z7518 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z525,(R Z4768 u90 90),Z525,Z525⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨Z2643,(R Z6802 u44 44),Z2643,Z2643⟩,⟨(R Z3987 u90 90),(R (R Z7759 u28 28) u44 44),(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩,⟨⟨Z654,(R (R Z4913 u45 45) u84 84),Z654,Z654⟩,⟨(R u98 Z1740 98),(R Z5369 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u57 Z2940 57),(R Z6990 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z4362 u124 124),Z166,Z166⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1957 98),Z5572,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3501,(R Z7281 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4640 u45 45) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5160 u43 43) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2277,(R Z5824 u45 45),Z2277,Z2277⟩,⟨Z3776,(R Z7586 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4796 u90 90) u120 120),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1487,(R (R Z5283 u43 43) u124 124),Z1487,Z1487⟩,⟨Z2662,(R (R Z6846 u28 28) u52 52),Z2662,Z2662⟩,⟨(R Z4041 u124 124),(R (R Z7844 u44 44) u52 52),(R Z4041 u124 124),(R Z4041 u124 124)⟩⟩,⟨⟨(R u71 Z736 71),Z4933,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z5392 u45 45) u90 90),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7058 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4199⟩⟩,⟨⟨⟨Z247,Z4399,Z247,Z247⟩,⟨Z1053,(R (R Z5065 u45 45) u84 84),Z1053,Z1053⟩,⟨(R u48 Z2048 48),Z5668,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3568,Z7406,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z424 65),(R Z4711 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R Z5196 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3827,(R Z7629 u44 44),Z3827,Z3827⟩⟩,⟨⟨Z587,(R Z4841 u45 45),Z587,Z587⟩,⟨(R u63 Z1571 63),(R Z5315 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6887,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4068⟩,⟨⟨(R u96 Z798 96),Z4955,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z5421,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z3322,Z7102,Z3322,Z3322⟩,(R Z4258 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33975 ok33975)
