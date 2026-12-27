import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s40217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 7010501415318493364236) (lf 57349)) (node (lf 6375596055) (lf 100060658843655) (lf 6375596055) (lf 6375596055)) (node (lf 104466222497946) (lf 981879282807259180) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853205) (lf 9150593986731289870426) (lf 14832853205) (lf 14832853205))) (node (node (lf 1122437) (lf 3424567) (lf 936849887629803542) (lf 1122437)) (node (lf 10773348927599370608644) (lf 6711509003) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13356277955) (lf 1144013269855141940) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 134702523695130) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5436088337) (lf 3457383) (lf 101166210678822) (lf 5436088337)) (node (lf 792728653582860428) (lf 1117015862219309152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490495625) (lf 8265096213702441074752) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 7453115184498247565320) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416458903) (lf 85767678558219) (lf 12416458903) (lf 12416458903)) (node (lf 169328347742228) (lf 8634031075386093895708) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322158224) (lf 123151745466444) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 7010528434717234380808) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335429) (lf 3227925) (lf 7305766414088694906892) (lf 1335429)) (node (lf 53328528793629) (lf 1144014369970962486) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956087) (lf 9371999926323713490988) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 9372063005305799114848) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217805837) (lf 3342661) (lf 7453277323980437848090) (lf 42334217805837)) (node (lf 12282355879) (lf 1008922873824018516) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 100062269636662) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 134701181108260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422724115) (lf 3359091) (lf 936849889374634032) (lf 3422724115)) (node (lf 11879702695) (lf 1144040758250029158) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173196812426) (lf 9150639008433912496192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17114718383) (lf 6493929528659879837704) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404368998033136959498) (lf 864785690750451723) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512780695877238806) (lf 1035913683048103964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531270608053633044) (lf 1144037459110920268) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 7674701293364533772296) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 7231844334202947633172) (lf 2483101701)) (node (lf 12953329821) (lf 1053947873035026443) (lf 12953329821) (lf 12953329821)) (node (lf 12819292335) (lf 900818888232075316) (lf 12819292335) (lf 12819292335)) (node (lf 1144036915530023070) (lf 134702523547656) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 647185) (lf 3178833) (lf 7305703374689027883040) (lf 647185)) (node (lf 828759099600830600) (lf 123154631229526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 134702926594110) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 3359103) (lf 108864000032838) (lf 46732801122323)) (node (lf 11879702701) (lf 8486276978811053899804) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 17181573296) (lf 7010456377123196321800) (lf 17181573296) (lf 17181573296))) (node (node (lf 1279039888305635340) (lf 1116987274648551468) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651925142) (lf 819749696892747820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 8265123246295321624660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153061708850118878) (lf 999873891047030792) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 891794097059708948) (lf 13221798021)) (node (lf 6644097059) (lf 1053952271081603079) (lf 6644097059) (lf 6644097059)) (node (lf 106115691323553) (lf 981883680853770292) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821457) (lf 1103478675661520916) (lf 17248821457) (lf 17248821457))) (node (node (lf 1302663) (lf 3391835) (lf 7010555471708161441828) (lf 1302663)) (node (lf 8633859947400709554314) (lf 119853479051275) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 7822320312737077985344) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 1103496271203270726) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670533) (lf 123154362793995) (lf 1071964470836527172) (lf 117108525670533)) (node (lf 3557187603) (lf 900805692481929244) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 1035937872303915080) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 981883683873701940) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515701) (lf 9150485875051465343020) (lf 1515701) (lf 1515701)) (node (lf 1558297154224209946) (lf 1053962166686400598) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3244301) (lf 828755799320117260) (lf 548869)) (node (lf 10805829783) (lf 100064618528822) (lf 10805829783) (lf 10805829783)) (node (lf 1548469) (lf 1116987273641639980) (lf 1548469) (lf 1548469)) (node (lf 14832803997) (lf 1144034160576069722) (lf 14832803997) (lf 14832803997))) (node (node (lf 1646729) (lf 3309887) (lf 8191210135125922136086) (lf 1646729)) (node (lf 11611185285) (lf 128649974611975) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 8043645207327418089526) (lf 13624729795) (lf 13624729795)) (node (lf 7047258149) (lf 1103503964831989786) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456909) (lf 3309929) (lf 7674737338654227218470) (lf 11879456909)) (node (lf 1433647) (lf 126450683117579) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 1008911876090413120) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538450182190) (lf 5903624711100845686792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12416458901) (lf 85768618082311) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424759956) (lf 1035913683047989276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 136347495612492) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 7231916385199915925512) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3227927) (lf 8191246158425383026700) (lf 1335431)) (node (lf 53330676293661) (lf 105558217064455) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732696719620923834398) (lf 8486322028001467220020) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 1117021358502264932) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017453136398098442) (lf 3260743) (lf 7453340374375221149722) (lf 81000834017453136398098442)) (node (lf 127005875364007) (lf 1035944471588290644) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561655931074) (lf 1144014369366573110) (lf 116561655931074) (lf 116561655931074)) (node (lf 131407143526567) (lf 1103503965637296166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 3539315) (lf 8191246178216592326704) (lf 10134659219)) (node (lf 12819226795) (lf 1117021359777448042) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 981894675969966152) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 7305586267904576503816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407060603027) (lf 94567060308012) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 9150638988642703196188) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 139646433263692) (lf 14832803989) (lf 14832803989)) (node (lf 140753864720572) (lf 7453367386077380771848) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 8191102047635353419796) (lf 4630618117)) (node (lf 123708011454621) (lf 1144019866924613643) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 981883680853688372) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818464) (lf 1103503963624030216) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 385055) (lf 3342673) (lf 999900283084193824) (lf 385055)) (node (lf 101166882275464) (lf 126452897726550) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007486189767) (lf 9150566945342316298294) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059760200) (lf 134705074077790) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10182836931262867980292) (lf 3473791) (lf 114361558171728) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 8486313007608072929308) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 109957874368584) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 8191047997842755108872) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 819754097288069172) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 8043645201829859950636) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711852233) (lf 1008922871475208276) (lf 16711852233) (lf 16711852233)) (node (lf 1148553160883421374) (lf 5682263784414951669772) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 319495) (lf 3178801) (lf 828747003898052630) (lf 319495)) (node (lf 15235063971) (lf 1144024264971190279) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 1144013269855027252) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 134700107366420) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3539291) (lf 101166076461092) (lf 1695903)) (node (lf 24741897609229) (lf 1117012563684425818) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 8486403099391829803072) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207784521898) (lf 134703731245130) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 47832446984211) (lf 810733698323546123) (lf 1071978764487688286) (lf 47832446984211)) (node (lf 1482931) (lf 9371846795140289593372) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 8634112164368642523208) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 6272640657369000624136) (lf 2007253) (lf 2007253))) (node (node (lf 8117414157133615939724) (lf 98965107015732) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 1008900880974053420) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1053965465221333078) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548875) (lf 3162383) (lf 765688909446594572) (lf 548875)) (node (lf 12819095707) (lf 1008906381149601846) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 1008900881242652716) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 9372063002007264231514) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 352267) (lf 3440961) (lf 891795196571336726) (lf 352267)) (node (lf 56628540137507) (lf 136347495530507) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103490771094913056) (lf 1892455) (lf 1892455))) (node (node (lf 14026940553) (lf 3506539) (lf 7010555475006696325162) (lf 14026940553)) (node (lf 7449485359) (lf 136348502524004) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385788735498) (lf 8634058116775067467840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 7674512142180183867400) (lf 16040943847) (lf 16040943847))) (node (node (lf 1319049) (lf 1053928081825431563) (lf 1319049) (lf 1319049)) (node (lf 1499191) (lf 8486484144393913319452) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1035947767908483148) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3162395) (lf 8781559983183671934988) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 954868679756480523) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 9372063008604333998182) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 6346382602072256233604) (lf 3490121) (lf 7305649331493499338784) (lf 6346382602072256233604)) (node (lf 11208532105) (lf 1144030862645379156) (lf 11208532105) (lf 11208532105)) (node (lf 116561454579844) (lf 9150539923744552026166) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 1103489672254357546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3424633) (lf 104465953521726) (lf 10403111059)) (node (lf 16040583343) (lf 1144050653854679160) (lf 16040583343) (lf 16040583343)) (node (lf 5436448837) (lf 1053952271081635912) (lf 5436448837) (lf 5436448837)) (node (lf 17248936145) (lf 675614717875765256) (lf 17248936145) (lf 17248936145))) (node (node (lf 14698111123) (lf 954857684640038923) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841255) (lf 7822230229749414133804) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 1117021358502264908) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 8781532959386884407304) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 101165002719252) (lf 9463472261)) (node (lf 123708011454609) (lf 109960223178824) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1053941275965358132) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 1103472078054785036) (lf 15101321437) (lf 15101321437))) (node (node (lf 1187979) (lf 3473749) (lf 7674737335355692335136) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 136347495612427) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 1035927976699265078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960547) (lf 1103503967247908926) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295408787) (lf 98965106622475) (lf 7674737351848366751806) (lf 14295408787)) (node (lf 11879686289) (lf 7379562406379015110684) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 828750301493461000) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 900818886352863243) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 9371810775139363586092) (lf 12953526455) (lf 12953526455)) (node (lf 1843401) (lf 1053958868151599188) (lf 1843401) (lf 1843401)) (node (lf 17249067201) (lf 6272559594774731063308) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1368199) (lf 3326257) (lf 6125039690877872898070) (lf 1368199)) (node (lf 12013887651) (lf 116553870311435) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 9150566944242804670516) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 1103478675795738646) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 3375457) (lf 828755801064947750) (lf 1140957193)) (node (lf 3288702989) (lf 123154362826848) (lf 3288702989) (lf 3288702989)) (node (lf 12101532530700077023240) (lf 105558888251456) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 876589) (lf 5534653800828964536328) (lf 876589) (lf 876589))) (node (node (lf 84023517546408279781031942) (lf 900805696441352220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 85768618475548) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 981901273039798348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 7231871349203642138632) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 1116991672695062580) (lf 2214846491) (lf 2214846491)) (node (lf 12819341467) (lf 1116987273641558060) (lf 12819341467) (lf 12819341467)) (node (lf 122610245066907) (lf 136347495727190) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7231817308207136849932) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 792710507210866700) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 1035927978913873974) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 1116987273641754668) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 1144037459110953056) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1400971) (lf 3457347) (lf 7305631313796454940698) (lf 1400971)) (node (lf 10847144912192639614982) (lf 116557292945492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042021443) (lf 954863182198439990) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1103478676735262756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 936849888971980842) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1053968765702455398) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 1035933474257403968) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718439) (lf 5903633718300100444168) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 1144000076319801372) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8486511165991677591580) (lf 34638307581975) (lf 34638307581975)) (node (lf 981901281160872082) (lf 123152013983820) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25233924200) (lf 101164197412872) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 828747003763834900) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 1008911876090232843) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 900818886621462580) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 1103464381204840456) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 774704907278172292) (lf 3260747) (lf 7674593220167616217120) (lf 774704907278172292)) (node (lf 12416589989) (lf 119856096297046) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 100062269718582) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 1103489672657010736) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161240211) (lf 3539321) (lf 999906881764573252) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 774704902915325980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12248998395249496195084) (lf 8265096218100487585864) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17181819088) (lf 6125012661583527231496) (lf 17181819088) (lf 17181819088))) (node (node (lf 18143888236557) (lf 1008900883859898412) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 9150395803058917769260) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 1008922871206690900) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310388959) (lf 891787499989942280) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 882786897804951572) (lf 11074117765)) (node (lf 2885984291) (lf 1008916274136809483) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 8265096207105371308084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1103489670241091596) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695889) (lf 3408215) (lf 828753601907441700) (lf 1695889)) (node (lf 129204227498147) (lf 139647305891926) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453701) (lf 9371981917422762115126) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 1103496271069052996) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295474325) (lf 9060319243) (lf 891820485338775620) (lf 14295474325)) (node (lf 12953460881) (lf 8043645193033766928412) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 1008916274405441608) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 8191075019440519381000) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682645) (lf 954862086109429812) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 9150639019429028773972) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 7231790286609372577804) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9740205138888510980100) (lf 3506485) (lf 8191075027137100775446) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 119852807847947) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 9371954894725486215220) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103490770423824406) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731785) (lf 3514795) (lf 891813892429758502) (lf 2214731785)) (node (lf 95119232770189) (lf 1053965467167572064) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 1035933474257207360) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 85767007469579) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 1144000075715411996) (lf 1482805) (lf 1482805)) (node (lf 15101206735) (lf 1053958868151468108) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 8191102041038283653128) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 1144013269854748683) (lf 2080595991) (lf 2080595991)) (node (lf 12819194011) (lf 8265096202707324796972) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253801626) (lf 1144050653250650198) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 738667311682322444) (lf 90117)) (node (lf 6375858207) (lf 100060658843659) (lf 6375858207) (lf 6375858207)) (node (lf 103366039781530) (lf 1008900880974135340) (lf 103366039781530) (lf 103366039781530)) (node (lf 14832853149) (lf 1035947767908565082) (lf 14832853149) (lf 14832853149))) (node (node (lf 1187977) (lf 3522871) (lf 999900282413105174) (lf 1187977)) (node (lf 11611185315) (lf 9328951372) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 9371981916323250487348) (lf 13624713411) (lf 13624713411)) (node (lf 6778806341) (lf 1103489671180615706) (lf 6778806341) (lf 6778806341))) (node (node (lf 5436219409) (lf 3178857) (lf 1071957877524906022) (lf 5436219409)) (node (lf 846773498580123788) (lf 1144037459715145824) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027399305) (lf 954868680830386240) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 8190984947447971807240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1319063) (lf 981870486713761803) (lf 1319063) (lf 1319063)) (node (lf 103916265447573) (lf 981870486714236956) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 6711590988) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7305676339897124077576) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597573) (lf 3277077) (lf 7453340366678639755276) (lf 1597573)) (node (lf 53330676293663) (lf 1144014369366392843) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956079) (lf 819754093328646196) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 1053968763756265572) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 882806692369694746) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 116554944118791) (lf 15503581351) (lf 15503581351)) (node (lf 55531042021381) (lf 1035927976699068470) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 134702523793446) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 3391859) (lf 999900284157935664) (lf 5570207763)) (node (lf 12819243183) (lf 1144040758518464614) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 9371999937318829768768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485287) (lf 828744803935240200) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671595675) (lf 900814492534374444) (lf 10671595675) (lf 10671595675)) (node (lf 105015777091763) (lf 1053928081826021404) (lf 105015777091763) (lf 105015777091763)) (node (lf 186922681532436) (lf 126450683117644) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 8191210127429340741640) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 7305631310497920057364) (lf 4630585349)) (node (lf 15100813469) (lf 1116998269764829248) (lf 15100813469) (lf 15100813469)) (node (lf 12819292319) (lf 9371846808334429126708) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 3211601) (lf 882806692772347936) (lf 253963)) (node (lf 101166882275492) (lf 6711590919) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 981884781036519478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 134703329247300) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004465157) (lf 3383707) (lf 1071965575314260038) (lf 29139004465157)) (node (lf 1450159) (lf 810733699934355484) (lf 1450159) (lf 1450159)) (node (lf 7449747535) (lf 9371900862525073948744) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947))) (node (node (lf 1279038238836817932) (lf 1116987273641295883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076626847213796245654) (lf 9150404810258172526636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101239497) (lf 981901273710936148) (lf 15101239497) (lf 15101239497)) (node (lf 1153061708850118846) (lf 8781650052977196253192) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1105927) (lf 3244331) (lf 936830093333495828) (lf 1105927)) (node (lf 11208532131) (lf 1053952273028038728) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 1008905279020646452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206689) (lf 1103489670777962516) (lf 15101206689) (lf 15101206689))) (node (node (lf 1433735) (lf 3440987) (lf 7231916400593078714404) (lf 1433735)) (node (lf 1417261) (lf 1035947770123173978) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 900825484362317888) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 1103503967784779846) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136348821) (lf 126452897726475) (lf 936857581124190278) (lf 117110136348821)) (node (lf 3691405347) (lf 7822320292945868685340) (lf 3691405347) (lf 3691405347)) (node (lf 16040845519) (lf 1053952271081832520) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7453223270889304653832) (lf 1728691) (lf 1728691))) (node (node (lf 6936696433977169445004) (lf 981883680853491723) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 954857684640301100) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 1117012562409111638) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 7010528436916257636364) (lf 548871)) (node (lf 12819112095) (lf 100061329932299) (lf 12819112095) (lf 12819112095)) (node (lf 1548461) (lf 8265123224305089069100) (lf 1548461) (lf 1548461)) (node (lf 1008927827197329564) (lf 9371981937213971415130) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1138699) (lf 3350935) (lf 7674728322658879438870) (lf 1138699)) (node (lf 12148056197) (lf 128649974611979) (lf 12148056197) (lf 12148056197)) (node (lf 14161600707) (lf 8265006136212335362102) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1103472079396962336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3342697) (lf 8191246172719034187814) (lf 14026940557)) (node (lf 3288719403) (lf 126453166162020) (lf 3288719403) (lf 3288719403)) (node (lf 99739700883462732043010058) (lf 105559827857472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 828743704423596040) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1319061) (lf 85770967482396) (lf 1319061) (lf 1319061)) (node (lf 9002839869819446395028) (lf 1144000075715493916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 139646433149004) (lf 5839151171) (lf 5839151171)) (node (lf 17114783927) (lf 7305703361494888349704) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597575) (lf 3277079) (lf 891789699013197836) (lf 1597575)) (node (lf 53330676293649) (lf 105562176585792) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608588390430) (lf 864790089602433076) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 1144042956669141092) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 95117487743109) (lf 3293511) (lf 8191210137324945391642) (lf 95117487743109)) (node (lf 8486322024707295297670) (lf 1117009264881107028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954873085387358340) (lf 8043735279319965663286) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 127008828350631) (lf 134701315325990) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 3252619) (lf 891817192172601406) (lf 10403094675)) (node (lf 16040452267) (lf 1144042956669140999) (lf 16040452267) (lf 16040452267)) (node (lf 5167996997) (lf 1008916274136842312) (lf 5167996997) (lf 5167996997)) (node (lf 140203773452495) (lf 7453160220494521352200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14698127515) (lf 94563100622859) (lf 14698127515) (lf 14698127515)) (node (lf 135802505339063) (lf 9371999917527620468764) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295802005) (lf 1053968763756265548) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 7674728314962298044424) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3244321) (lf 882806691967041556) (lf 2483200005)) (node (lf 12953329809) (lf 109960223096904) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833775) (lf 1008905279020564532) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457250336) (lf 134699302060040) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647199) (lf 3375445) (lf 7305766425083811184672) (lf 647199)) (node (lf 101166882259080) (lf 128651921014870) (lf 101166882259080) (lf 101166882259080)) (node (lf 127007486173379) (lf 1008906378800791606) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621361843598311496) (lf 16443179112) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 1071971072872398928) (lf 10182981046450943836164)) (node (lf 1450157) (lf 819740899189112860) (lf 1450157) (lf 1450157)) (node (lf 6375989319) (lf 1035937872303800392) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 6051252706886319079432) (lf 811059) (lf 811059))) (node (node (lf 121506840682651) (lf 864790093561856052) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 8486511196778003169364) (lf 1745097) (lf 1745097)) (node (lf 17249067257) (lf 5903624713299868942348) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 581639) (lf 3211569) (lf 7010456384819777716246) (lf 581639)) (node (lf 11476983971) (lf 1144024265575612488) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 8265123228703135580212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 1103469879702585366) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 3244383) (lf 8781532974780047196196) (lf 1695919)) (node (lf 3020251149) (lf 1144034161180262490) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874249) (lf 8633977051981774651456) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071985919098699946) (lf 134704133898320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832447049751) (lf 819740903148535836) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 954848888547278876) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395921) (lf 9371981927318366765128) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007221) (lf 6494001586253917896712) (lf 2007221) (lf 2007221))) (node (node (lf 8117414155484147122316) (lf 98962757812235) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 94564711497772) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 1117015860944044118) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 7305586270103599759372) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 828759097855049740) (lf 286739)) (node (lf 14966579355) (lf 1008906378532012043) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 8634085127377715462188) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034719) (lf 1035951066443448416) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 614411) (lf 3506497) (lf 936831192845123606) (lf 614411)) (node (lf 56628540203047) (lf 136348770959436) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 900819987743703094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616163) (lf 1103503965234642976) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 11879587985) (lf 3539307) (lf 7305703380186586021930) (lf 11879587985)) (node (lf 3154468903) (lf 136347495727115) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 9150566950839874437184) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114718443) (lf 8191020976244990836744) (lf 17114718443) (lf 17114718443))) (node (node (lf 1515681) (lf 1116978478555529244) (lf 1515681) (lf 1515681)) (node (lf 34638307680295) (lf 8634058096983858167836) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 1053962166686400588) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 909828288926007304) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1335443) (lf 3195163) (lf 5903633724897170210836) (lf 1335443)) (node (lf 10625756967207516225552) (lf 105562176667712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 864790091213045812) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612367) (lf 9372063010803357253738) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 702640716170477700) (lf 3162443) (lf 7674584212968361459744) (lf 702640716170477700)) (node (lf 12416589991) (lf 1144030862041055243) (lf 12416589991) (lf 12416589991)) (node (lf 116561655931012) (lf 9371900852629469298742) (lf 116561655931012) (lf 116561655931012)) (node (lf 135805189808295) (lf 1103490771766001706) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013723795) (lf 3449251) (lf 891820490707484740) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1144050653250650123) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1117002666804346952) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936113) (lf 8781325793804024987656) (lf 17248936113) (lf 17248936113))) (node (node (lf 8043492070650799079562) (lf 981879282806915083) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841239) (lf 810742496698466348) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 1144042956669141068) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 7453376393276635529224) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 7231979442191768993812) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 981894678989979720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 1144013269854945332) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 1103475376589717516) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187975) (lf 3490133) (lf 8191246169420499304480) (lf 1187975)) (node (lf 10994736874783047434250) (lf 136348770959446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1035941177416278150) (lf 1053942375477182518) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960523) (lf 134702925938750) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108525670547) (lf 100064618266635) (lf 8191246185913173721150) (lf 117108525670547)) (node (lf 12953460881) (lf 864776895462899740) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 981894676641169480) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7231844327605877866504) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230797) (lf 98965106819124) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526455) (lf 900814488574951468) (lf 12953526455) (lf 12953526455)) (node (lf 2040033) (lf 1117009263874310228) (lf 2040033) (lf 2040033)) (node (lf 2105593) (lf 6493920523659648335884) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1630343) (lf 3375413) (lf 828750302432985110) (lf 1630343)) (node (lf 15235113123) (lf 116557561364556) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 9371927873127721943092) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 134702523662358) (lf 6913024035) (lf 6913024035))) (node (node (lf 2214731789) (lf 3408225) (lf 828759099599880230) (lf 2214731789)) (node (lf 3020201997) (lf 123152013983755) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614661) (lf 981890277923455040) (lf 114912455614661) (lf 114912455614661)) (node (lf 827469) (lf 5682227753418909384712) (lf 827469) (lf 827469))) (node (node (lf 10671546515) (lf 900805692213133323) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 1035913683047907356) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 1008922871206674508) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 1116991671687872523) (lf 2214846487) (lf 2214846487)) (node (lf 12684976283) (lf 1144008871808434220) (lf 12684976283) (lf 12684976283)) (node (lf 122610245001371) (lf 139646433263702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 882806691430170636) (lf 1106053)) (node (lf 8191210140627843104918) (lf 1116992772206690358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1144008871808630828) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 9371981940512506298464) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1663115) (lf 3178821) (lf 7453205266386399789082) (lf 1663115)) (node (lf 10847144912193109417990) (lf 116554004594699) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 100061330112566) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 1103489671851704356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1204243) (lf 3309935) (lf 999900283755282474) (lf 1204243)) (node (lf 7449468967) (lf 1053968765970890854) (lf 7449468967) (lf 7449468967)) (node (lf 981897982089117834) (lf 1053947873035321408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 6051207670890045292552) (lf 16040911055) (lf 16040911055))) (node (node (lf 10404098780955983101962) (lf 1144000075715018763) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 65424633159703) (lf 8634085118581622439964) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1035951066443415628) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 1071957875511640072) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 3375389) (lf 7231817312605183361044) (lf 1089541)) (node (lf 12953329823) (lf 105562176782400) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117047) (lf 7822320306140008218676) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479582) (lf 1103469878763061256) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 139275) (lf 3293515) (lf 8191102054232423186464) (lf 139275)) (node (lf 11879620745) (lf 123151745466375) (lf 11879620745) (lf 11879620745)) (node (lf 56630687883331) (lf 1035927976699150390) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 1103490772168654896) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 107764488405060) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 8043555121041219354652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 954873078876897352) (lf 1695823) (lf 1695823)) (node (lf 17181819056) (lf 6272586614173472079880) (lf 17181819056) (lf 17181819056))) (node (node (lf 15944730714125) (lf 94564711235591) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 819749695282135084) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 116554944135252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388927) (lf 8781541966586139164680) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 8781532965983954173972) (lf 13221601413)) (node (lf 6644080675) (lf 109960223293512) (lf 6644080675) (lf 6644080675)) (node (lf 175926222913568) (lf 954862083760619572) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 1103490769752735756) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1302667) (lf 3424599) (lf 828755800930730020) (lf 1302667)) (node (lf 15772000427) (lf 1008926172358901850) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9150639002936354357302) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 1103503967650562116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12147925125) (lf 116557292929035) (lf 8781541999571487998020) (lf 12147925125)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 8486511190180933402696) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 720650714149552136) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638221) (lf 954862082686615563) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622839) (lf 900814490185564204) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1008926169741606998) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105537) (lf 7305577262904345001996) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9740205138888510980100) (lf 3522869) (lf 720658410730946582) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 123151745384459) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570617411) (lf 1035926877187637300) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 1103503964563554326) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473609) (lf 3539297) (lf 909828290939273254) (lf 3288473609)) (node (lf 97318390243469) (lf 1053965465221333003) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 1053947873035124800) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 6272523563778688778248) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805764245) (lf 954848891969896476) (lf 10805764245) (lf 10805764245)) (node (lf 169328347856932) (lf 8265096193911231774748) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206729) (lf 1117009263874179148) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 747672311913824264) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112411) (lf 864791193073483830) (lf 4228112411) (lf 4228112411)) (node (lf 12013887643) (lf 954857685714108460) (lf 12013887643) (lf 12013887643)) (node (lf 990912328639266970) (lf 1008926170010091610) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 7305631306099873546252) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 828753600296828940) (lf 155653)) (node (lf 86441664369572614550798358) (lf 954863185621057590) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104465551409306) (lf 94564711579692) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305045) (lf 1053962166686482522) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490069641) (lf 3162431) (lf 101165136936982) (lf 13490069641)) (node (lf 12148056227) (lf 126450682920971) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 864791189114060854) (lf 14161584323) (lf 14161584323)) (node (lf 6778806309) (lf 1103490770692259866) (lf 6778806309) (lf 6778806309))) (node (node (lf 9731940489) (lf 3211625) (lf 8191210143922015158310) (lf 9731940489)) (node (lf 846771849111306380) (lf 1144037459110920203) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936859236700815496) (lf 9371900858127027437632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 5534689829625983565832) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237129) (lf 1008892084880637963) (lf 1237129) (lf 1237129)) (node (lf 103915996881045) (lf 1008892084881113116) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 126450683002956) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1138823) (lf 3162391) (lf 882782499758440460) (lf 1138823)) (node (lf 35736342732817) (lf 900825487650652224) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956063) (lf 8043600170231632674868) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 1117019159478976612) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 891813891624452122) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 116557293060180) (lf 15503646887) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 1053942375476985910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214755541699262988326) (lf 1103489671985922086) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812127763) (lf 3424627) (lf 7305766433879904206896) (lf 1812127763)) (node (lf 16040468655) (lf 1117021359509012586) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 954873077803089992) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 7010438362724686807048) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407194837147) (lf 900814488306286603) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 1116978477548732444) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 128649974808652) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 855758702970912776) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 8191075026037589147668) (lf 1409392645)) (node (lf 106113677893777) (lf 1116998270033264704) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325175) (lf 954862082686812212) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 1103490769484300296) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647179) (lf 3244369) (lf 891813892027105312) (lf 647179)) (node (lf 96768164659336) (lf 9060515926) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821735768159698950) (lf 8486484158687564480566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 134703463465030) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801187861) (lf 3408255) (lf 936859785516154954) (lf 46732801187861)) (node (lf 12953460911) (lf 8043591149838238384156) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 981894675970048072) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7305604282303086018568) (lf 974931) (lf 974931))) (node (node (lf 1279039888305586188) (lf 1116987274916986924) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653869361651826838) (lf 864785691555921964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950549) (lf 8486484175180238897236) (lf 16711950549) (lf 16711950549)) (node (lf 1153061708849987774) (lf 1071931485487693832) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 73735) (lf 3260715) (lf 999880488116797460) (lf 73735)) (node (lf 11476967587) (lf 1117002667811340360) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 98962758090804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005126304) (lf 1103490770289606676) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695879) (lf 3473755) (lf 792723701350400036) (lf 1695879)) (node (lf 26941055131685) (lf 1117012563415990362) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 8043681241621995257920) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857656139946) (lf 134703462809670) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7822230220957683957892) (lf 136348502523915) (lf 999907975907491910) (lf 7822230220957683957892)) (node (lf 3691405331) (lf 900805694092541980) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 1117002666804543560) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 8191093033839028895752) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8117288054694580748428) (lf 1008905281637974068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622837) (lf 94563771973676) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287405265141786) (lf 123152013983830) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 7305676342096147333132) (lf 155659)) (node (lf 14966595743) (lf 981884783385329718) (lf 14966595743) (lf 14966595743)) (node (lf 1548445) (lf 981879283478380588) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 9150639022727563657306) (lf 1826911) (lf 1826911))) (node (node (lf 106507) (lf 3375425) (lf 7674737329858134196246) (lf 106507)) (node (lf 810742502000967812) (lf 128652189450316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 864791190724673590) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 134702523744288) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715081) (lf 3441003) (lf 891803992664358950) (lf 10805715081)) (node (lf 3288719399) (lf 128649974808587) (lf 3288719399) (lf 3288719399)) (node (lf 99740291179273090748661770) (lf 8265123235300205346880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538449985582) (lf 7231790284410349322248) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1220745) (lf 85768618082315) (lf 1220745) (lf 1220745)) (node (lf 9002857884217955877012) (lf 8265123215508996046876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 1008926169741606988) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3293463) (lf 7674755338759085572108) (lf 1204363)) (node (lf 10625612834976808796176) (lf 105558217064459) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732696719070564040734) (lf 864790090273521716) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 1144050653250650212) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 95118293082253) (lf 3342663) (lf 7674737332057157451802) (lf 95118293082253)) (node (lf 11879637157) (lf 1117009263874179083) (lf 11879637157) (lf 11879637157)) (node (lf 109964384813188) (lf 954863183272247350) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726941383) (lf 1103512761730449446) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013707411) (lf 3375481) (lf 936853188446388286) (lf 12013707411)) (node (lf 12819226791) (lf 1144042957273284714) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 109957874286664) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 7674521149379438624776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 94567328743468) (lf 10671579283) (lf 10671579283)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1117019159478976588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 891813891221798932) (lf 4630683653)) (node (lf 15100813457) (lf 109960491532360) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833759) (lf 98962758008884) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457250336) (lf 1103463281961631756) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647215) (lf 3391829) (lf 7305793446681575456800) (lf 647215)) (node (lf 1400875) (lf 128649974693899) (lf 1400875) (lf 1400875)) (node (lf 927851487757353094) (lf 8486511180285328752694) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621361843598295112) (lf 1103489673596534846) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10537312403) (lf 3539327) (lf 122058139566174) (lf 10537312403)) (node (lf 106114751766673) (lf 819740900799725596) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 1053952271081717832) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 6125039683181291503624) (lf 679987) (lf 679987))) (node (node (lf 86322065875085) (lf 864790088797028363) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 864785693166534700) (lf 12416639157) (lf 12416639157)) (node (lf 2040021) (lf 8634085149367948017748) (lf 2040021) (lf 2040021)) (node (lf 2105599) (lf 6051198665889813790732) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122439) (lf 3244337) (lf 7305604289999667413014) (lf 1122439)) (node (lf 12013854883) (lf 1144024264971190283) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 981883681524891700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806339) (lf 1103473178237517846) (lf 6778806339) (lf 6778806339))) (node (node (lf 7600842271574581133446) (lf 3318163) (lf 7674737337554715590692) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 1144034160575987723) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077023300) (lf 9371846814931498893376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 876645) (lf 134705073422430) (lf 876645) (lf 876645))) (node (node (lf 10256632915856606773254) (lf 819740897712504843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 981870486714155036) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 9371999941716876279880) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 98965375451188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2039993) (lf 1035922479140929580) (lf 2039993) (lf 2039993)) (node (lf 121510733373595) (lf 126450683117654) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 7010555458514021908492) (lf 548883)) (node (lf 12819095703) (lf 100062269456395) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 1035922479141126188) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001999) (lf 1053965465221365856) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155211) (lf 3522881) (lf 828750302701420570) (lf 1155211)) (node (lf 10846928735012479320070) (lf 139646433067019) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 8633977046484216512566) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134700912672800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 3162479) (lf 792726999885283370) (lf 14027071633)) (node (lf 4228243499) (lf 136348770959460) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 1008911876358930496) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943823) (lf 666607518621007880) (lf 16040943823) (lf 16040943823))) (node (node (lf 1515657) (lf 1116978477548142603) (lf 1515657) (lf 1515657)) (node (lf 34638307680279) (lf 9371927859933582409756) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569923) (lf 1117012562409111628) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 936849886690279432) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597587) (lf 3244315) (lf 6124994653782087483412) (lf 1597587)) (node (lf 10805829789) (lf 981890277923356683) (lf 10805829789) (lf 10805829789)) (node (lf 17114341567) (lf 8486367063997741006900) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 1103458883646619656) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 774698310208405636) (lf 3195211) (lf 828753601639006240) (lf 774698310208405636)) (node (lf 11879637129) (lf 119855827861590) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 981884780365398070) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 134701583761450) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14161207443) (lf 3473785) (lf 909834889216999492) (lf 14161207443)) (node (lf 1450033) (lf 1144050654123114616) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 1144024264971223112) (lf 5436448781) (lf 5436448781)) (node (lf 16040730801) (lf 5903651732698609958920) (lf 16040730801) (lf 16040730801))) (node (node (lf 1286173) (lf 1008900883591462956) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 810742497637990444) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 1144050653250650188) (lf 65427317907527) (lf 65427317907527)) (node (lf 141304358953199) (lf 7674737322161552801800) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 1335331) (lf 981894675969933323) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 954862082821095476) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 1103478675124649996) (lf 15101321425) (lf 15101321425))) (node (node (lf 1302673) (lf 3539285) (lf 891800694129475616) (lf 1302673)) (node (lf 11745468587) (lf 139647037456470) (lf 11745468587) (lf 11745468587)) (node (lf 1035941177349128326) (lf 1116992771199893558) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181459531) (lf 1103490773510832196) (lf 7181459531) (lf 7181459531))) (node (node (lf 10537312389) (lf 105562176487435) (lf 891817186803892286) (lf 10537312389)) (node (lf 1581233) (lf 7822284264148849655836) (lf 1581233) (lf 1581233)) (node (lf 14966989007) (lf 8486484168583169130568) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7305631303900850290696) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 98961147199499) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184567) (lf 7822320301741961707564) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040009) (lf 1144030862041186388) (lf 2040009) (lf 2040009)) (node (lf 17249018081) (lf 828743704692031500) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3391797) (lf 7010483406417541988374) (lf 1122313)) (node (lf 1351717) (lf 5771984907) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 1008905279289163828) (lf 5570601027) (lf 5570601027)) (node (lf 15772475619) (lf 1103486372377247766) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473613) (lf 3440993) (lf 855785095410728998) (lf 3288473613)) (node (lf 97318390292645) (lf 123154631262304) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 1008911876090331200) (lf 13490512069) (lf 13490512069)) (node (lf 827437) (lf 5903588682303826657288) (lf 827437) (lf 827437))) (node (node (lf 12282159251) (lf 85767007469575) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 1053928081825824796) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502259728) (lf 116554944118860) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 1116991672963498036) (lf 4228128799) (lf 4228128799)) (node (lf 12819259563) (lf 954857684774584364) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253867210) (lf 1144040757645852758) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 909828289194442764) (lf 1138821)) (node (lf 1318945) (lf 1116992771199516683) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 9371981911925203976236) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 9150639026026098540640) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3195205) (lf 828753601236353050) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 981901276059746388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 981884780365316150) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 1103490771363348516) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 3342703) (lf 101166479114282) (lf 1543675923)) (node (lf 7449600047) (lf 1117019160485757030) (lf 7449600047) (lf 7449600047)) (node (lf 1053955576127045770) (lf 1116998268758032448) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 810742494416699403) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 9150593952646429409308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 186922681647172) (lf 1053965465221333068) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105589) (lf 7305766411889671651336) (lf 2105589) (lf 2105589)))) (node (node (node (lf 872488965) (lf 3391773) (lf 7305604288900155785236) (lf 872488965)) (node (lf 123708011454623) (lf 105559827677195) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117039) (lf 900818887292551220) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 1103472077786349576) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 253969) (lf 3342667) (lf 828755800662294560) (lf 253969)) (node (lf 12416491657) (lf 123154362794070) (lf 12416491657) (lf 12416491657)) (node (lf 56630687948871) (lf 1116992771199778870) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 1103503966308384816) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1220629) (lf 3219847) (lf 936857586492899398) (lf 1220629)) (node (lf 11215908654132681342992) (lf 8264916049926136627228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 8486457146985404858440) (lf 5436465227) (lf 5436465227)) (node (lf 15973613744) (lf 6493947543058389352456) (lf 15973613744) (lf 15973613744))) (node (node (lf 18143888187405) (lf 94564711235595) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 8043600165833586163756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1035944469373567060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310257855) (lf 8191264170624869285896) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 2886000675) (lf 109960491728968) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 9150539922645040398388) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025113761) (lf 1103496267310956556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433739) (lf 3490135) (lf 7010528450110397169700) (lf 1433739)) (node (lf 15772016811) (lf 1008926169741606923) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 134703328591940) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408773) (lf 9060401163) (lf 936856481612562500) (lf 14295408773)) (node (lf 3691421747) (lf 864776897073512476) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 8634085142770878251080) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7010501413119470108680) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682637) (lf 98965106901044) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 119853479051350) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17248821441) (lf 7453151215494289850380) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1188989884648439812) (lf 3359031) (lf 828753600967917590) (lf 1188989884648439812)) (node (lf 10773348923200854310916) (lf 6711508999) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644359235) (lf 1053941275965554740) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 134700241584150) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957257) (lf 3391845) (lf 936849888703545382) (lf 5435957257)) (node (lf 103915728511117) (lf 1117015861950873696) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512009) (lf 1116998268757835840) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833839) (lf 7010393326728413020168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237141) (lf 954848888546885643) (lf 1237141) (lf 1237141)) (node (lf 169328347856916) (lf 954848889621086236) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027399313) (lf 1144030862041055308) (lf 14027399313) (lf 14027399313)) (node (lf 7986798679) (lf 8781397851398063046664) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 864791188308672523) (lf 6375596059) (lf 6375596059)) (node (lf 104466222563498) (lf 9150539918246993887276) (lf 104466222563498) (lf 104466222563498)) (node (lf 999919527894007962) (lf 8486511200076538052698) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 7453205258689818394636) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 7305658327697637818380) (lf 286725)) (node (lf 10805829787) (lf 954863182198259723) (lf 10805829787) (lf 10805829787)) (node (lf 1581245) (lf 1035922479141011500) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 1117012562409193562) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490069641) (lf 3244351) (lf 7305766419586253045782) (lf 13490069641)) (node (lf 12148121765) (lf 126453166161996) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 864791189785149494) (lf 15235326147) (lf 15235326147)) (node (lf 7047258181) (lf 1103492969715548186) (lf 7047258181) (lf 7047258181))) (node (node (lf 10805715085) (lf 3228009) (lf 7305793449980110340134) (lf 10805715085)) (node (lf 846773498580074636) (lf 126452897726564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 981890277923536960) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182222) (lf 5682263782215928414216) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1515671) (lf 1008892087766876188) (lf 1515671) (lf 1515671)) (node (lf 9002857885867424759972) (lf 85768618557468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 128649974693964) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 8191120055436793167880) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204359) (lf 3211543) (lf 7674737324360576057356) (lf 1204359)) (node (lf 53328528777233) (lf 900825483422728203) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732417495893667069982) (lf 819754094939258932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105785658223678075989245982) (lf 1144040757645852772) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 909828290133966874) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 116554944118795) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681079912863791333380) (lf 1116992771199696950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 1103490771497566246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 3506547) (lf 7674737344151785357360) (lf 5570224147)) (node (lf 11745452199) (lf 1117021358502264843) (lf 11745452199) (lf 11745452199)) (node (lf 5436448843) (lf 109956934762568) (lf 5436448843) (lf 5436448843)) (node (lf 140203773485263) (lf 7231799291609604079624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537361555) (lf 94563100622855) (lf 10537361555) (lf 10537361555)) (node (lf 105015777091751) (lf 1144000075715608604) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 136347495727180) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 7305793433487435923464) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 828753600833699860) (lf 2483134469)) (node (lf 123705863938193) (lf 1144019867529101376) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 98961818484788) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 1103496267042521096) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 385031) (lf 3260753) (lf 936849888300892192) (lf 385031)) (node (lf 101166211170440) (lf 6711590923) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007083520195) (lf 8634058111277509328950) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 134704134553680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801122309) (lf 3441023) (lf 999913478834339920) (lf 46732801122309)) (node (lf 12953460909) (lf 810733701544968220) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 1008916274136924232) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7674539163777948139528) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 1144008871808172043) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 9150566961834990714964) (lf 1843413) (lf 1843413)) (node (lf 1153061708313116862) (lf 5534689831825006821388) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 188423) (lf 3309867) (lf 5903651740395191353366) (lf 188423)) (node (lf 12013838499) (lf 1117002668079775816) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 1035926877187522612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 1103503964429336596) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3490139) (lf 936849888569327652) (lf 1433759)) (node (lf 26941055131661) (lf 1117012562409111563) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 900825485301841984) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 1103512763877933126) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1237015) (lf 810733703893778460) (lf 1071965570348154950) (lf 1237015)) (node (lf 12282405043) (lf 8486403079600620503068) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1144024264971419720) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 738665112659066888) (lf 2040053) (lf 2040053))) (node (node (lf 8117414157133615939732) (lf 98962757812231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581241) (lf 981879282807177260) (lf 1581241) (lf 1581241)) (node (lf 122610379350219) (lf 1035951066443415638) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 828744804203675660) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 7453250294686092181516) (lf 286731)) (node (lf 10671579287) (lf 981884780365135883) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 8634058105779951190060) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 9371999951612480929882) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 221195) (lf 3408193) (lf 8191246163922941165590) (lf 221195)) (node (lf 1368103) (lf 136348502523980) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 900819986133090358) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1103489671583268896) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11879456905) (lf 3457387) (lf 999890383721447462) (lf 11879456905)) (node (lf 4228259887) (lf 136347495727111) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385855918090) (lf 981890278594658368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538181550126) (lf 7305577260705321746440) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1515669) (lf 1035913685262712860) (lf 1515669) (lf 1515669)) (node (lf 9002857885867424645268) (lf 981870487385358364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 119853479051340) (lf 14698586323) (lf 14698586323)) (node (lf 1144050661371723958) (lf 882806691161735176) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 1335435) (lf 3326231) (lf 8191264172823892541452) (lf 1335435)) (node (lf 10625756950164884652048) (lf 954868683179196480) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575607) (lf 8043645206227906461748) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862863) (lf 9371999958209550696550) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 95118293049477) (lf 3457353) (lf 828752502127362080) (lf 95118293049477)) (node (lf 12416508069) (lf 1117009265149542484) (lf 12416508069) (lf 12416508069)) (node (lf 954873085387358340) (lf 8486457137089800208438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 1103478677137915946) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161191059) (lf 3408249) (lf 999903583229689918) (lf 14161191059)) (node (lf 16040452263) (lf 1144042956669141003) (lf 16040452263) (lf 16040452263)) (node (lf 5167996941) (lf 1035937872303718472) (lf 5167996941) (lf 5167996941)) (node (lf 9372022478413690945710) (lf 8191029983444245594120) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14698143899) (lf 954857688062918700) (lf 14698143899) (lf 14698143899)) (node (lf 135802102669479) (lf 810742496027377708) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 1144040757645852748) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 882780300735184904) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630814725) (lf 3326241) (lf 936849887495585812) (lf 4630814725)) (node (lf 15101075617) (lf 954873081225707592) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588483047582) (lf 1035926877187440692) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556703776) (lf 1103466580496564236) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 81605370723245044590002182) (lf 3424597) (lf 882793494874718240) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 136348502523990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1103490773108179006) (lf 1925227) (lf 1925227))) (node (node (lf 12147925139) (lf 85770966892555) (lf 130854232637544) (lf 12147925139)) (node (lf 12953460909) (lf 8486322014807327686684) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 1144024264971305032) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 6493974564656153624584) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914386186389) (lf 900818890580885556) (lf 103914386186389) (lf 103914386186389)) (node (lf 136901614297269) (lf 8633941012189639344172) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950537) (lf 1035944469373681748) (lf 16711950537) (lf 16711950537)) (node (lf 17249067233) (lf 6124985642184786214924) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1237127) (lf 3309873) (lf 8191048005539336503318) (lf 1237127)) (node (lf 15235080355) (lf 116557292929100) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 8486484157588052852788) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1103475377260806166) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3342687) (lf 8191246171619522560036) (lf 1187857)) (node (lf 3288703013) (lf 123152013983751) (lf 3288703013) (lf 3288703013)) (node (lf 12101532526851584983048) (lf 954868679756578880) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 876621) (lf 5460866824533992112136) (lf 876621) (lf 876621))) (node (node (lf 10256777031044682629126) (lf 864776894657298443) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499315) (lf 1008892084881031196) (lf 1499315) (lf 1499315)) (node (lf 101553310987325458780586000) (lf 9372062992111659581512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7010510420318724866056) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1035926879402246196) (lf 1302559) (lf 1302559)) (node (lf 12819341483) (lf 1053936877918847020) (lf 12819341483) (lf 12819341483)) (node (lf 122610245066955) (lf 128649974808662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3260687) (lf 7453277316283856453644) (lf 548899)) (node (lf 14966579351) (lf 100064887078966) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 1053936877919043628) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 1117015860944076896) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1269899) (lf 3547567) (lf 7231844337501482516506) (lf 1269899)) (node (lf 10847144907794593103878) (lf 139647305891916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336097181763) (lf 9371846809433940754486) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616103) (lf 1103475378200330276) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 3244399) (lf 909828291207708714) (lf 14027202705)) (node (lf 7449468971) (lf 139646433263627) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 8486511185782886891584) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 5682272789415183171592) (lf 16040943791) (lf 16040943791))) (node (node (lf 828750302433935496) (lf 1116978478823964700) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 30239992635415) (lf 1008892085149630492) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1144034160575987788) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 999900281473581064) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597603) (lf 3277083) (lf 675621314945531924) (lf 1597603)) (node (lf 106113677910173) (lf 1008911878707740736) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372719) (lf 9371810779537410097204) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621479630) (lf 1103463281693196296) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 774704907479523466) (lf 3244363) (lf 7305658338692754096160) (lf 774704907479523466)) (node (lf 12416508041) (lf 119852807929867) (lf 12416508041) (lf 12416508041)) (node (lf 47833655337027) (lf 1008906378532274230) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 134702523875376) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013756563) (lf 3506553) (lf 936856486981271620) (lf 12013756563)) (node (lf 35737416622125) (lf 7379472334386467536924) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167947789) (lf 954873077937373256) (lf 5167947789) (lf 5167947789)) (node (lf 17248690353) (lf 6051225685288554807304) (lf 17248690353) (lf 17248690353))) (node (node (lf 18143888236565) (lf 1008900880973791243) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 8633886968994110799916) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 981901273039814740) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887615) (lf 8191246156226359771144) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 8191237155624174780436) (lf 10000375941)) (node (lf 2617548835) (lf 1008916276754251848) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 8043735278220454035508) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 134702523580428) (lf 17248821471) (lf 17248821471))) (node (node (lf 1433745) (lf 3359063) (lf 1071944679627227168) (lf 1433745)) (node (lf 11611234467) (lf 139646433148939) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 1144014369366769718) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1103492972534120516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147990677) (lf 109960223064075) (lf 7674737355146901635140) (lf 12147990677)) (node (lf 1450129) (lf 864776896133988380) (lf 1450129) (lf 1450129)) (node (lf 16040730831) (lf 9371927884122838220872) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7674566185375712411656) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638229) (lf 98965375254580) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515703) (lf 8043681230626878980140) (lf 1515703) (lf 1515703)) (node (lf 136354475966664) (lf 9371981933915436531796) (lf 136354475966664) (lf 136354475966664)) (node (lf 17249018049) (lf 7010429357724455305228) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1188959098322862084) (lf 3424565) (lf 7305631311597431685142) (lf 1188959098322862084)) (node (lf 55528894275619) (lf 119852807847943) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644342851) (lf 8634085131775761973300) (lf 6644342851) (lf 6644342851)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957261) (lf 3490145) (lf 882806693175001126) (lf 5435957261)) (node (lf 97318390292621) (lf 1035951068658057312) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 105559827775552) (lf 110514274869385) (lf 110514274869385)) (node (lf 630829) (lf 6051162634893771505672) (lf 630829) (lf 630829))) (node (node (lf 12282224791) (lf 85770967285788) (lf 12282224791) (lf 12282224791)) (node (lf 1466515) (lf 1116978477548535836) (lf 1466515) (lf 1466515)) (node (lf 14027448521) (lf 1035944469373550668) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 7674593206973476683784) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612447) (lf 1144013270459334708) (lf 6375612447) (lf 6375612447)) (node (lf 12819259547) (lf 8043735273822407524396) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867162) (lf 1144042956669141078) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 828750301761896460) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 936849886958714892) (lf 1204357)) (node (lf 35736342749213) (lf 1116992772475125814) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211743) (lf 9150638997438796218412) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 9371999954911015813216) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 24740957921293) (lf 3227973) (lf 7453250302382673575962) (lf 24740957921293)) (node (lf 15503515811) (lf 981901273039798283) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 1008906378532192310) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1103503965503078436) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812111379) (lf 3482023) (lf 7674737340853250474026) (lf 1812111379)) (node (lf 11879702699) (lf 1117019160754192486) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398212746) (lf 1144019866924908608) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718415) (lf 6272568599774962565128) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404368998033204142090) (lf 819749693805658123) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11437512784544503578646) (lf 9371954881531346681884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922681647124) (lf 1117015860944044108) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105565) (lf 7453340364479616499720) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 828750302298767380) (lf 1409359877)) (node (lf 10805813393) (lf 1035933476472012864) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117023) (lf 8265042163909842763828) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621381278) (lf 1103475376321282056) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 385041) (lf 3457357) (lf 7305676353091263610912) (lf 385041)) (node (lf 12416589961) (lf 123151745466379) (lf 12416589961) (lf 12416589961)) (node (lf 98530627489893313900199942) (lf 1144014369366655030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 134701986414640) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004465171) (lf 3416479) (lf 999907981276201030) (lf 29139004465171)) (node (lf 1369129474381430800) (lf 774704904525938716) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465223) (lf 8634031099575349706824) (lf 5436465223) (lf 5436465223)) (node (lf 140753461969072) (lf 828747002958528520) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1279039888305635348) (lf 94567328940076) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 1117009263874195540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773386943) (lf 936823496263729160) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 8191246162823429537812) (lf 13221666949)) (node (lf 3422871587) (lf 1035937874518523976) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 9371900851529957670964) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 134699570495500) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695883) (lf 3359067) (lf 765702103586127908) (lf 1695883)) (node (lf 15771984035) (lf 119855827943514) (lf 15771984035) (lf 15771984035)) (node (lf 57729796874311) (lf 900825483691229248) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411765419) (lf 1103512763743715396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295670933) (lf 119855827861515) (lf 999906876395864132) (lf 14295670933)) (node (lf 3557187619) (lf 9371810766343270563868) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 9371954905720602493000) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 98961818288139) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 8633977040986658373676) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 1035947767908483158) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989885118226438) (lf 3408183) (lf 8191102048734865047574) (lf 1188989885118226438)) (node (lf 10773348927598900822020) (lf 9060515916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97322144410151951708749891) (lf 1116991671688265780) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1053968771877191842) (lf 1103475377529241626) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 3288604689) (lf 3424615) (lf 999900283486847014) (lf 3288604689)) (node (lf 846773498580123812) (lf 1117015860944044043) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027399365) (lf 1144019866924712000) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324303) (lf 7305541231908302716936) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805764233) (lf 85770967367708) (lf 10805764233) (lf 10805764233)) (node (lf 1387137825643986964) (lf 8486457122796149047324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206673) (lf 119852807929932) (lf 15101206673) (lf 15101206673)) (node (lf 7986798647) (lf 828755799051681800) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 900819990092513334) (lf 4228112407) (lf 4228112407)) (node (lf 104466222563482) (lf 9371900847131911159852) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101305051) (lf 8634085152666482901082) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 828752500785184780) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p40217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c07652f390662292978c3d7077d4b2623c92c89bc3383c6ff86171bc1494e92980cea4570c4c91552ef822e4baa976c8a5116b24f445a52eb81320c7c076451f8136147a03dc065019e204449d87f900f6001c95f52e986a203b292ac0cf24aa05ba291c09b0a454b9e0678811127623042938570a5cb01c419080eca5c7139c2b752db83f6023c96d52e18c8615d25a8c45316a14b7e2aa8640a5bb0e6491c52db824a4b661cc9274a5af00f40534819819e2064476891b0e1d4b5693b8862a5a703ec2a292c4a59f14f40328479259d4b4603292cf89c21302966c0fb0a961a64962481b9036033a216c7ad08594b2e032816ea5931b5c288518b8c8a462a963d27711894b1627188a780ca229a961c811019d4b06171833aa57f48b414b4923927e248c3a752b780ca4ada95ed27710d94aee07c807f80ca01fa95cc18f03cd4ade0208076a56b03e41869238a567019492552b180ca010c2748078a55f114c19f52ad8c8a15d291cc06524ba23b442d82950026001c91c525d80ca2004416925ca4a7494c14d52ab905220d291fc019019e48fc3f1486791da219a954c3250e5d227e495889e915b222c4564b419682033a409c813019d490606792410335462e067857523162042953c3250e714a9694a845aa54749e411652a180ca03c40518079253f49dc404529d824a05b294dc5890c1e177a94cc60f1c310b3e04882ce90cb246443252979192222c407526d812a042417d926ca52b24c444847eb91da1faa913c0cf244e01e23f9c7f311a547068e08648a5271dbc3ca5291928a238649f88e0926324cc498528f9032033a946c8dd11f2252a466c93f11994a2e195873aa5130f442325219a4320dea943c7790c2e1eca942c93922e94a0e1aa8464a50321ec44b89390f2d25064a18941243549fe2ab80eca4fb158c31e4853820a214a42fc93b10bd49ee12e86a10539215e4958856a4f3212c93bc92b0ff949c60349270a4eb019c067925502e11f9e42b87e7122e1c2a939c37b10d748643ca486190c221ac19d5271807e01da937c0ff24bd201e49e8806a4db01640585263927a2182929d25310ad493e0349262969307c40dc80cf014a2d06408893b1009214e04a805101611fbe5a08b4904f22e823f6c8ad019e1fbc40d47e190a6216c3f087ed0ff222ac9274815902a033a453c0cf102220543f087e70ff2229c927d24f00f549ae06784c1102a49a649588a6a4cf216c47688aaa4cb21bc19d526384ba0a5a930c4790b6e131292fc0cf10221f84434833aa4bb01dc002816ca4b7028c19c880710d724f443552598136495e2a880eca4a349440674829925620a292ac82924a724ac40a5251902e468c0b6486f8fda21ba927c0090981209649d8824a49b019c02080f9249701dc924c0cf244f489c3fc5247923220da91ad23510a549160fc816ca48724ec4294833927a20ca451c93b11454906419923f927a204a91ec837123222e291dc847045d20ae415891910b148e60b68077246f209491ac93b0ff148ce424881f927a207a918c35508d948be3f6885aa45b216c06787ed103148ae12e8294a4530ce40678869244f24ec4085181a2fa1e4a441c76f23011fd63e687190f8509be3fa888284db09b41378764a44b167c911c8d30f2e1fce3f98936a4430224164521f8ede486c3fbc7f7128148763b886c50f25486e3b787b2a43324bc43ac93f10e9485e4978796a4131dac90447f192621fc4448845491af235c3fbc7f7125a1e5a90ac33508a9484e3f088c10ae1484608a8252a41f16142cf520d882e1ea2905c77d097216ea904c3670711481e3b387d30f3548163a6837ca4071dbc3cb5201a33a00e28ffc2290c9147f6324858511ea47ee467859ea3f3161c2ef51f78ef61eca8fac40d02ae47c28f9c457073e223443ec94310f947c63b3836907ca0e228f7c8cd127e23ca8f6c22908ad47ae0ac81e6a3d316242ef487790ee115c3f88890a3cf25044a18872a3cb0d741be51e38ed20da40af8388924b24943a751e1907e233e49988ce91bf237c4a1883aa3bf1e0c3e151dd827204dc3b251db919647664a188dea3af16ec46591d59286235a8e9c3ff08020dd417051d18cfe1d928e7c93310ed47361ac834501d919fe01980350cfd472e139832b05c1472620987a8a38f0c9c17051c58f26470e32391c1926224cc47a51bf8f961e6a8dec77b08420e728ddc5850b3946e600f80350955099e1338265080546de1ff84030132099419482e0a36b157c8c851b3886a0ffa32dc4890cb546c604d85590912148a8d7c853127621a28d6c40b080546ae2af82170c7146a6187833d085221a4442c93b1109469e20887a8899b01cc26651a59152468e48c882aa34310241b48386a33f037c0728038a33b099c1348764a33701cc2ac84cca3331e0c31b51978e721d0419291958ac603b28c9c5552323083431c518f8a7a15ca8c6c0d301c2094a8c5c93b1181196e04d85590a35194e32d86530f51462604d8483231118ee2a9807309e6120426746378c7603a431b51898aa2146a8c3c4190f5123f649f88fca30b1d8c3ad820f04220f028c1c6b122dd46063ca917f8f6245f6496917b928625028bcc7730f2d45de09c81b2a2eb1dd43cb45938b22164c01c51738f2e45c63a3837aa2df09ac19382aaa2db183c8b5c5890bb9) (ReplayFast.packedGroup 6 0x7f40fd9088a79b11e427193baa797157c10393b30be2091c31c53c9841a045497e53c780ce16dc49391a502e1109e1878453084d4f1602180fb09d201e29e1c6750dc54f061878453277f4a3c2358426a77b010c26e93bb89824ee69098078a76f17fc0d9801f01654ed602880b2a76717c48bb53b18d2a1c2a951c45303ea4a8a9d7c1ff073205b29d6c0f7009214cc0535265a4ca20b29d5c1db0f5149c633e9270825f00d4096812f09aa4ea635386ad0ec94e9e30487a8a74b12342458764a483024418a9240a74748d414b529d87324a744158294a7430e6408e922b105605b29cfc553099d4e7627c84d2a73713e42665399921e238c2ee53978c5e1f3c9cac71f0f814e4e2c385dca723183c117538f84ae4adc91a8294a71b0d9c1c3538b8a8223e29c4c06f042a03b29c3c03d09ce14cc03c9385a53e02929c1c803119215d2399c7330f514e0638986e68fcf1f9c927536f889e10349b7537f8a862042984c06f26111cde39b87a8a6fb03c401e8076a6f70c5c40a537981d616029bbc5d903414dd6092819aa6e70c54418885f26e6004c169537383f6066a9b8c44f26df0dbc201536d88320c129b5c43301d94da6191821925fd4d9e10c9194a6cb19d4374536388e212fa9b0c71501d94c6e10a806f26354d7e01d807ca6bb08bc052880710914d6e18686970e1546561989194a6b3157c2695357904220229aad279045d4d4e2af84cca6a314cc052534f8aa613329a6c37b10ea223c22a534b82de00668d18018a693154c2c05347821607840595345806e12b29a1c7a10e814d060a5816f104a207299fc5b702e148ee47c923aa67b05bc955819ca677208c00c53398dd219f414653378902135299ac2e301694cce34884d4a6631efc320519da33a0a32997d27700f14cb63f48872a65711c426053298af61d02993c331264b158407653238f7e0cc42275321806604cc1c4828ca63f16ec986c8dd10894c0e4129244a5c749dc03f52dba4ee01da96bc10b01694b4e24084aea5a3499440052cda5aa01da965d23700ed4b2624384850ec94b0e0fe88f8a57f01dc91b9244a56b150c2b847b786621edc22752af90fa21ca430c30b05ca096443082d0a55b23dc323525b81ea011c176925aa54304542c043c58b0e126c2ce43bd877a1d741e25267a4ce130292dc08d24b52d060468b40a4f701a495f525380d2494a5a4c0f31691498604992d2a49b0c3496647e180d61f824a1c1f3249920de18a8836927f03f4971493d8a824ab249dc30f255d24ce04992c892570c6496d492980d649ea493c54724c1249604692a0924307cc986491f80e64c0a48ec1f32595246e0f992b4923314fc9684915811a4b5a03bc06500ed01f6032807c80f3019403c419b811e066a14ac0690529029e04680a685a30244168419d811e06720d0c08f0341130603584c081470234051450d8126143225fc06b097d131603584c4898701ac261419f811e067a14cc06905310a76034829c853701a414d417180ce05c20b7c06702dd05b6033816c8a17024c285450f8126143a052c08d014902a604680a885a70244169451181261442487c933124923fe49988fe91b724cc46d48819266220241ec93f10791f9649587e4920f24ac48348219256208247cc93b25851f7e49d87de916724ec48a4897927622ca44ac897112921ee44b887a9087225c421420591f2081247bc8f911ed239e47c88e691bb23e446e48d391f2234a458c8f91161210647c884088ff247c23f490b923e243a480c91f120122fe48f88be915f247c45747e992861fa2445c88b12392426445890a91df222c47748c991162322450c88b114123b6476891a913b23b4484484d923221323f1c93d0fc5226649e889c90a324f4428474f92521d3a422c9270e9d1fa6490874e88ff226423f4205908a081200cc7e900311f963f280188fc71f8c00c47df8fbe0062951c0f900ca4a8a915c06924554916092806724894c660f89318a3e310248f851e38812478a8e5c0992395471e04c91c6a37f1d9c8df51b58cb246d228dc09b0a3502e604a80b8816b025405a438b8ed60e2a1c6c76b0719460e03891828a3b026c28e452181361482155c07105550b8604c82e0899f01cc267417980de05e2059c095016502c604a80b0816f025405b45ad8ed216b21c4c76b07110e3e3b5838e870f1dac1c3479b8ece1e6a8bbc09722ed06ce04b81b289a301cc26844d380e6134a8d0c76b2341466e244919aa2df01c48b7531d8f9e1ea298dc33124fd4a8e9518076a633023c08f81b7033549c633d80388ffb1ff4495886d067d079607d927083c707943d381e2a62f0c3c07f9316906f02440fd883703354a760fd806907324a728c9c65d23254c5e229833ca62b1d643745313861e0cf226ac07309a94c464148886906f20dc169530f88161002444c71310cb1f343e3483790ca20da235c8ed1111118e23587a108c548b630b8c00917b222c45e4831927620c242dd22d05391fae00c87eb10b54c3608e816ca617025c10992fea6130824076526b89be49aa983c2e524bd4c16195872e852f01a414b52298aaa1cfa40bc4532451033e40b80cea607045c980c55301d94bfe08b92fd8aaa03b25a0cb41014d208e48c8822a5f7114c11652f9812249d297bc35725c9484e45187f89023033c9098810a5eb)) (q (ReplayFast.packedGroup 6 0x384072863f00e22b5455e8ac90c8e23c48bd87af0d421a548875577883655ecabe84b915aa55dc55e557d964255dc57b557b94d655dc52b557980e644faabbc76d2aeb1ecc956894aaae701c403787872ae30dbc1e1556f884247dcab6c4552ad722544a655698c0606ac0f35557a962555c47c556780e601c438c86bcaacb10d4ab1c40708d1558630187a8aabf01c403784452abb0dbc1e3555b80e201bc1b383c2aab30fb48df5557883a0e72aa9c9ff14222824aa98a04a37f1e0c8df55558efa4c3490555538b0a482c32391d511e1554636b82d2aa9f1ffc45484e1097e002403c554d8dbe1b8435a442783ea109aaa5c30d24f51f863f08296a3e707e40fd91f2aa930b84aa3c36f2a8b102c1ff554384ae550618d8296aa7f15bc997d32f118954f644f88b6aa77158426755398cea1baa9cac7cd272954de39286750d6954d606c80d70f7e1cbaa99c4830a3554c608f81bb033954be3c587c2aa5b143438588ed117554ae2ed81a0885b080c18e842caa5307e40928170aa4f019c100928eaa4b12443b2552381a60344241805f007154862f9865aaa3f0c4c14e551d826a05e299ec1f9024a06dc99e50e1a1c21c2aa8dd4030f315466a8a8764aa2f233c44855158aba1b6c248851ca8b3101ca2c468190e621ec3f489390d021e4a46fc8df0381544e20387a8aa231c643c487c0aa1f1dc43c951a78fba469aa6ec7450e8e5372a86c6070cc951761e6945caa17082ca3b550987d253f2a83c6110bb954162108456a6cb026c04c9364aa073db487b84dd21f1540687890fb0dae440aa7fc78529fb1f5c3cd54fb850e0e3a9d1d3a300f1192e306864aa9f302241655315a3aa16f256cc09b01324c52560c6f113891fd63c487f495732ae4560861115b153de23c923ea9eb006449054f3849e11b2422c84511a61672a78c6f515e953b6304841329d9539e37b94e6a9df1be43d8503f8e221cea81cd03f207206e47ea54e98bfe53a2a75d4eb135953b63b4940ea5034a041be54eb8de626fa870c8ed251d405617482e52029400680082e721c153a604d80970c5617e2a73c6f51505539628485dca9c7161c2cf54e18136025c30094d4a9bf21e4469920ea9bb167ca6dc37d29b321ec46a54d7812a026418154d58b1e17eaa67c411299d534e1a58302a79b15149e654cf812a0264a6754d1813602649c054cf868e0c0aa66c77529995326a64839ea99b0e7ca65c797299309bc49c54c78c22177a94fc03d00f24a7c48a54c58482119aa61c095012e05f40c181e2a983243c4a3544d88225132a5fd23702d90bce43a82f3070109ce13882730ec952f68b6860f11c252ee4798648a9730244185928ea96f4b5c20c80b2a96b151423c84c525da1442a59c6590c7d52c603482570fbd52be2a484790d421312a56c6a1098552ae0929254a953024c2a388f8a94f0c641018814a94b03d407f8ef4a947056c1c754a182120bdc05a549f8eee1ec2a4ec1132937082c07654998226525e10680eca92b15842695173911e224443a893122e5524e3ec873a928325044964a7fa8ee03b404b84029497524c525849f14fd524e250849b14b5524629485251fb1523ea019174a7ff181c3b387d527fd4ee69dc84bea91b4a442ef548b822a041c7ef54898a7e13849dc84c2a90f1b5c4305485807a14a405254838bb6142aa40c6b1055551fe3ea87a89017491c40580a4a6eb07e49ba547d80f251ee9638570a8f31b5c386547781320ca40765475823a04947e454738fc61feaa38c03f00ed49560339254a55707e40cd92ab02dd4b5696a82cea8df0b9ca36c25d059d51ae0308038a8d3096417482cea8cf1f3c3e054658cee1e343b254638616096417282d0a8c3153434a84c0a8bf083c098817889671564259545d86ce105c1c4545b821202d2a2cc42f06de0ff2a2bc5250c8d0f961f28388a7bb106c9ee544f8b0a513aa2ac617250e514e324945191ee252aa27d2870b3e233c4a3544d868e11b2a25c3e52893055c1c45447850e0e1aa22c7d70f51510e30287a8a88316140e191e10b3d50fe20d9286a87b0ca4227543b8ece50ea259c489099d12a62548023096550ee3e987a8a873016ca1bc483095550d61ae887b06f550ce3088648a8630da420145e58c421792a17c8cd0b3950b62c785aca8570f7c1c75429835607aaa13c7db06aa1ceaa12c6170c91508e1ae8421073d508616d91aca83f1034a0ec7d90f51506e20d83fea833233430b941791e6191aa0ac7db0e71504e30885e0a3f747ec47154098c065022918c7db2461504625388991185503e3ed87a8a81b163c2fa52e986824ba2a05c40b0f5150260d585f6a8031c8438f80ed280215fc33254078e4203b2a02c7730f2e500e94a8456a803091c11c80eca7ff10343d453fd82c60e329fdc93122e92c260a281c2950b2a1458453f98836115a542c6f315094fde3a986e2a7eb1c4c9f9c2db0dc94fc616d83fca7df099417053ed926224329f5c34708c94fa69ed883ea7cf1ef41ff53e5811e02349f1c22903814f8694d93dfa7b6238a9eec21d08cd4f6e4988796a7b315542bf80eca7af161c2f153d580d222ac934922f102a003c14b53d38126152447c53d1812a041c07653cf890213d426650ab80b602ca835d06b03f24f3a835d3d120d6080485553d183fe07ec101906ea79f) (q (ReplayFast.packedGroup 6 0xe0c20695d0a0b3063c7865055a0aa010c2749059151e01ccae495cb0c86197c33186612b9a07dc830904d1d8a1ea4ae795d1070a4682ae8c0270036171c0b255cf81f2573a830c07320c1573e0da9354ab9b01cc821818f218941860c79060ab970394ae480d309ae1602ae4d05509ce4164039913d031e4172ae3c39912354d569aa8076ab471fe403b558185da029a831c7d90cc94156039905120b244cc0c79054a0b3414403995a320a21374271818f20b1414626b80e501a600ac00d9051095616acac084e109c6571c831558180da135c015801b095616ac07280d32b023c44ae3c5c70b015716037806d03ee080478c55bb832607b2828c0732b864144add905ca0a3063c82847f38fe61e62ae1c4d72b6e5672ae0c40d0365414626b802b0036414425555bf91aa21ec1c0505180da01cc2d58f0b209a138c82855b18452193aad4c54b00c608042db895d2b4303ec18688f924aa1fe40028076aabf097493d524f8626493a886d5a5221925064a09292a2531dd4832c86b23c940a6015801b0ed212ba547d02920ca01b454791290caa063c7cb5129a0ca40a454791292abe063c2e384d900da3e3c26b95aeaabf4194547806d2b5129be0d5836f07fd292e5258a6f093a2a92894ca8f225144e63c5955e951f40a48328a8f09ba139c24a807322721954ad8513980e6063cad04a8fa052419403991390caa063c547913d09c64522547c07309c22a3aadec18f03164322ad8c18f227d44e626b85c72b5e063c89c55af8056006c2555029a0ca40a4ad883e500da56bc0c795b99f32136c7c755af89ae56baad8c3e509ae01cc0c795af2b4544a6832807300da56c2814d065225201cc036818f205144a683284d7031e44a2ad9c92f10ea4792832c07300da419478795b32b724172addc07300da3c3cadcc4eb20c156ce039906520be1954ace506589ae039406995b309c2138c83190650caa1602adbc02b0036171c255425f84c2097c3f455b58f261fa449655b380da3c4cada86552b6556d603684d7221e56ceac08f1095f31bb457c55b1831e3e427d5c4db1f553ec67e284db1f6156be2d585d6ab5b063c1634b078d8a1b1c58348b1916224daad5c9930452290aad4c18f1f292d260478b48ab4f22d442a55a586324b7235ec87507011ae635e87590d71568ead184e909ba4502ad1d13309c644eaad0d13d2b3f137489b559d89ae443aa89c011098944a607280d300e6160489e4f5b8e6e0b22386c07300da3d6c38690299f222a3e27591408e1b3d6c039806f0e1a2a3c847470d9eb61c340c784eb00e640a483050ef8f9a502a814c4d707ca15b42b48f5b0e1a175c2cd819301a601cc00d803f023a2a3c8699357205243bc0da80b2a21717d40d950ef80e201cc885803f0296208c3ff92b703ca43bc15c9128a6af06f49ab4a8f8e1a135c1f285690bae1da427580e501c218e431f86012b1e18043b487a1151e1e6449b88f7081a25dc32482292a2628aa84cc40b01613fce7f9909903763fea7f9c1bd036e3fcaacdc7992b331fcc8dd558f8f9a1ea299ec82502d93f063b787ae8e1b15a47ad806d00e63edc4ac80711ee601bc79485670ada039407080630056063c0c98f0f1eaa04740f98fc10c7218fc2ec87ab267a4944409881b072e0e6445a888b1f3a1efc7dd870d0e1e1b3c33795550b16142c28e8fb2a67b01c4039806d1ee60c6c18c8fbb0f7e3e727e0c06d00e601bc79481f3023a01c47b980e501c2495418d831306323eec7c18f9d0f7e18f42ec83f9267a3d127d2c2572a953d6e27084df0ace15b40368f991f8201b426f807109c23decabd856501ca038431f87cd031e064c78a8f5b023a07ccab3958f1f4a1efc39c558f80c60e6418c92512b1e12e44b155678f12559aacbd1c10f314bb6976850aab2b063c2d6559388f2142aa55c1f929553cd64e089f104f22c42783c87506f53bd677a8f091dde06e47834ef5ab263bd40dd8f34ab2706f40db8ef2ab231f6ca895357814a4d5c0a5558f92ba4952ac6d4fd1f21562ea398078ab1301cc0368f9109be3e62ac0c07300da3c5426f8f0ea777005c00393baaaf701cc037806d1e62137c7944f5b80e601b47ad84df1ea90f961f683e50fa656021f2c3e501ca038c07083ed237e55cc22785d514d6562c51284210c7e44baabcc21d032d55a631c9165881a55a21f2c3e90fae0f943cd87852af63f04ac491652af1562e2ea89fea2cb01c48b290feab13175452f5587808601e425388990ff556162c2920aab0701ccac184e109ce4152ac1c07300da3c3c26c8f0ca9fb13842739132a2cb1a648a643d58f0e0f54a7e4fc180e601b47e0916509d63edaac0c3e500da1e6cabd95791f83138426f8fc0aaff4adc3fc829311f14d361ae934ca77b11c49de557b81ca0384abd557d88424412abdc7830c7d554e14e882b02e1443e07280d30b010f961f685cd0baa55cc4f783e52aa628621f2d55913de55cc07080e50c7e1754071957907ca113c89795772af61dfc25c910eaaf729ac2108a24aaef28fc2108b2093df1e1490343e581c25564072863f2af217342ea87d729fa1d743b687852aee443cabd84b915ee2aa4323840711e6119c46682410316483c4c783e5028a27baabdc7d70b9a17545278a570c8e101c4798467119a09040c5920f12e20f940a289cea21f) (ReplayFast.packedGroup 6 0x256471d811d0caa171c52581f300e201b47b88f891f5a0c3407f85b70a96495271dc11d09ae034c038806d003638ec7a68f4f061a3cd488786551eb208042a585b724aa52dca524f3581ca034c7c5495b83e603fc92a49599df6135c07280d300da16044ac85c71fd6256c24d8e429df7023c046809100da2c1c77983f31df52c1e069801b296d2a3e78a8a8e92c73c5438681e507062a3c03687351f6201c403986b907da01b408e807100c60d2c15c83e1160e3dec7d78f670d4211c4026825712c61facaa14b0780da136c5838f351ebd3c5680695c31e2a079427184dd0e1a064c8674f15a01a079427184dd0706135c07280d30b0203e401f811d0056006c32186550b8e3c5425581f3023a4164414884b045e06f48124f1581f23c5496590598ca6457a78ad0291e2940360f284e309c2137426b900d22b940ae2cd85d6a04f0f5c50d4ffb87ae2842386c70d00da3fecac48f949e2b0394069801b0b0252dc3ec8f150f514036015801b09591c360f284e309c2135c07280d322921c348064ffba01a135c7fd4653840213be2db816e83cb13bc039865303ca135c07280d3228213ac386913c9ff70394069870d8cc61602329c19303c9125e24b84e709d2458a24bd15709d6456217ec4e91da90796277838300e6194c86281e52182125c38682fd21aa01cc74884d701ca034c27590d11f173fac2c0470d81a6006c05a449780e601bc83b811d00e242dc01f84d700c600ac00d8ffb011a03c43868f8b1012029415c90b1256e095c3fd87e3103e125c0a590cd0b3612aa7c5c0731ff603c47c5470d80e63fec078806f20ee01c485b803f1fe61c348658eff83fe5692386c07307f242fc38682e9057242c2386c07100e642dc12e831301e24b3416741e5870601cc037865320ee047403890b709de079418687f910be20949d790cb0e1a3bfc7fd8ff307f251bc85f4eff870613bc32980730e1a06d403890b703ca2004437830d01f6034c00d92c101611c36039806f20ee047403890b703ca1fec40f803f09ae052c2cd95af219a13a486a46538ca61c3427784eb1dfe0e0c07c803f20b2409a386c6430e19409e039806f2121194e77f865309de0e0c039913d00de01cc84681f3023a03e401f84d700ee4d543fd8643103e052c2cd83ed0bad3bfe32984ef070603e4069807300e201bc00d81b5037a06dc77f9109211a409c85681f301620b8c815926d05ee43b488f92b704ae0c4c96a502b80de01cc84680712212449c83181e525ba1fe48a8885f07f251b488f4eff870606d427784eb037a01cc77f902aa0c701cc1868319062644941fc9112a0b307cc9aa48d78ee6235c2dd50558ff240864189374a01b0e0c09e900780de01b40cb4f1183e603e49aa465380e601bc78881f303e207d4836908707e23c440f9806f00e607dc8478e790ca65672788c4d701ca034c78885809f1700fc96d4f1189de0e0c07c803f1f163c427f5c65f2b953e2e96d884a9e23190c277838301f201cc038806f045e06f478890071fe63fac7c583f107e640849d0900c9f1703840da802700e60e0c7888ff3036617fc0de80731cb6572a788c1b51dff034c00d80b289df01cc036838301a6006c7228f9109de064c7aa8f8b20aa3ed432f8f1101e63bfca5b95ca9e23197c321806d00e6391478895caa0ab190c036807300de3ca40f9811d02de20a4425882f11de391407080d3004e04041178f11036a06f40db8eff1e8a06cc9db85d90f52195c7db85410c493e2e036807300de3ca41c18f9109de064c7aa81f3023a05bc414884b09ae443c7da81010e1a08bc0da81bd1f163bfa386c6450e193e2e036807300de3ca40f9811d02de20b443780d3003602c417190551f163e0a82ac06d00e601bc79481f3023a05bc413926300e23dcc189946c9f17034c00d80b105c601c4039806d1ee60bdc7c5830d01fe0cea828c1bd01e602927abc14b1ea7208441a4f158056006c30284aa9e2301b4039806f1e5207cc08e80711ee63c44117884b109220a441993af1f3a0fc498c8f449e2301cc03681bd1dfe034c00d81b521313c360de935c89df13bc036807309ae00ac00d85c70956292c7d345b9808a03cc9ab44ef89ae0394069858100da01cc7c883ed00da01cc7da8f9100de3ca40c98f551e1a19142dc8afd09de125454744ef80e201cc0368f7300de3ca47c880e301c213bc3628af707ae0f9cab3844f14220e647ce4f0d80e601b41c1813d09ae03940708fb707ca1c3431f86390bae2bf42c786010ee616b424a84ef0d8a559c57b44ef8f2622c42774f098d320c3407f93d5098a004400b954a870703941c180d309ae160482a905100e601b47848f911f1e13647ca4f09a0a24154ac14a8f80e601b45478fa71f6a13947dc4a8f9f563ebc26c8fbe87074154828807300da0e0c5478f091eaa06247874f0980da3c2478681891ea53c260368f110cc6063c7844f1189b201b478881891ead2a3e1c1905520a201cc0368f911f1e3d4426c86631f290e0e82a905100e601b41c195b91f210e0e82a9051151e01cc03690592b923c547878383043a183483195cb8cc21ea2ae4c65f2b07063c788506180de01b479384d91e593eae26f8faa9497135c5254f15a0a2415478a4f1180da560c788505980da063c71b4f159e2a01b426d90589e2b01b40c78f148707)))) (q (q (ReplayFast.packedGroup 6 0x33dab1cd4dd0f2e1bbc4978d830b0a58aab1bc6ef1b4d58d625091baac670dbca325631ac4a58be63e86f318a158b624485590a3958ae466859f0b3a0514b148ba309422dd2b14c6ed2c4f1bbc5b856258dde1bb462651c78816180c0d585f7238e165c24782d70a3a467c057815503d54dc60d99370ac470dbc22183fcac431dbc3bb8e24ac3f079452b521986ba4862b0ec09d27c551060a29440ac37478490755e9925e23848b655d7abae1e5a70ec34b0e793486074844e97532ea46908e0d1c66387411495e90c22192447988f111c245eca8396198e8a1ecab0bc6492c2b185c6ee54bd9be652f470456138ede4f6ab08c7cb2949583e0f28a64944b0794512560d8452582e210948e94c70794531541791c2505ab04c6fb1c0551fe3b3947ea54b4a943cb56078dda381ab02c34b060d580e3bd84210f61580611a80ecabff04540f455fd91ce57ee4a587aeabf34ba439f55b58cde1dc4ada46bf8f121afaafbc76f27bf4f7caea532d86ba4cb48f255e988361084aa48cdaaa9f108c5a049118eee1bec36c89111216106caa749118b0e19bc3bb86d9121a244448788e706b657a49eb55f5841e04c40d955f38f2e52264978875119a5222af8d4d90b3d476e8b691db241d57be90c8798abdb4fa4a5955eb885e5522af4c1992a89579e11481c4abcb05141c055e38dda3202af0c4430781577e3c286b4abbb1d9c3b295450f0e113aaedc23b07d6119a6dbc6110c2e36daaecc6ed1a3d575e35e892eabab161ca8355d38b3a16ec26c8646aba31884ab755cf8f064e52ae6c58727ae476c2ce55cb8c22486aae4c6211bcd571620d8940ab8718444a055bf82062042adcc45b252a1e52ac0c5852b0156de8ec88f0ab6708a4a5e55af8f9a1f143a887a8a44b1614912559da446168aac4c34d060d51163b394448db319bc37d86d8ab07127c8dd5581828a48963b99224aa2f545c907557bab6645d2aa7c9490f6155068e7837caa7f081c076552d869e3ec2a95d1cf23c9547e34c900ca1db1bec33790ed0db1273e0f289ceaa230cac39e54b7828a52da4b8c1e512e152deadf85a2949f079452754b3845206fa6a6c6ed1a9952b639a86b6a94f13e435c54a58f061f12a4ec20704a531de63a86ed18ed5226902859ea90303f4a9f53218a9254b2920c1fb248104a609493209e1b03cc786501581fa553a800d015200151be03494a6a8db03f4a4453c784024f1a9d8c54d27614a7618c929c825f158409745bf8ee616fa837c56520dd418e04a9062a8bb011cac04fab89c63eaaa25c1fd2a5551262a694aca6a303dc9a853ed864652729ddc20d29654aae09292aa8bcb16242f253298fb24ca29c3c0f7270d4ede18a82ce927b040449e493b81fe24ea499c545126524a618b8928924f01ac4934925807a2492893c601224d3e2e29e8f8a9df7084c77d53b58426258a9d9c417289141460229050a7431f6ca26535d882e512a9abc32f29014d5621091f6a64708649915347821652da490c067124124560788914a367101c8d951098fa2442299ac15728b94b763e69510a597084c9d951cb80ae4d1a36ec6dd2395477e3e591dea32b02cc02d9194a303460496580b4a5ab016414652cd8a3e14742c784830b594b2e010802305c203ac28e52c18d421f82936c1ab238f17dc3b18402a32b008c02b942d0a41460606b80d905c200dc28e515f8ac6456619580eca2af157c9e75127835640a2892c36f077d444e1f491bea21f1e14a845109887654ba876d3ed0f2d43569dd8298a19f1e341e190cd8ec21aea865c0fb0fc143063b183c2a17f48dc03c50b7807e4a8a858c36908120ffa84cc10b016d424e17293168fc34eec3f0433d918a0c4440a857504464cd419e508b8ac608643df863ca10f0974a8f50778f9e1f1283ac05d02c916fe2c285be9c631df43b987791c6141be2708496a0db100c17a91b6a0cf310469d814516c9418e03681052329418612b83190529416608293b4a053163c2fb50258cf200e2806c76f23021eba7f4c481269d3ec63ed873e9f1711cc292850a9f13113c20384029ecf09ac8e34f1b809e139434584a69df7156c2f9863c9cef181c20c941c960f098c155495985b60bfa386c24108261f4423345b58cd21b04ada43838d4255020f2c38312b207942da84d709c6138403780e501a6160484945b580da256403783832b3a55ec79643f183ea25021c1c95903ca0e0c26b8f670b6a13741f88feb00de40a473b43f18caa198c037870d160e07c40fa81f720de0fc48444b0780de41e40fe820320ce0fc483a470d89c6198c037907b09ba135c38680d300de006ca5b95b71fd11c3607c803f0c8606f49aa45b59ece01bc03689591c723fac5838efb1de201bc03689591ece198c32a8f2f2b8a3c64321838301e606f4798806d12b201bc0388f1d03ca1a642a585b51e36095c7d2927b1e420c6c39a8f328b6b01b44ac806f00e23c740f286990a961c3403182b91e423c24186954b0b6a16bc067925306c609843a7884d04de08c4229839e9ecf135c0f289592b6e01bc83084dd09c2422a7a7c1c901653cd62c3859c8fef1fdc3d74f0d808a3c3278ac7f10f3138ee42788c90ae52a3e32a85d90c71256600d84d712b200ac2564a4b8e221ae24b1c5f30365256678a870d0706079426b80e501a6258c54785810326) (q (ReplayFast.packedGroup 6 0x1d9428e867901ca036401c91952d020c1c19a92a4859b0dbc20582cd07fa591c20d894d250e43b63778d82859b141c16686ef0ede43b46d1569784525412b40c6010b1e0184af4c05d0b59506e30888e3128e504c488d21b0332506a486c90d122259b2aeec76706de1e1c3b247f18fe21e52ae8c36f080947f613c842126992446b34890da3fa243448887cd2ba22fbaaeac5851bc5573e25095cca3fb243448887cd0a3e47f41a594d2a0b757a43c94911921a573c48850538942127c6984c51ad623812488d05b17de57744884c0f84865432488d05b12222434b598c0e9827141cafb4c0f8a0e304c8298c0f2c7231443b795d50c22239c470894b11e630863d796810c8d303e60786f51c09304eb4b8c212d6a304c37a95f7183d5ad637a8c0ead67243470ec51f0aa2157470e56b18de6364ab4bc79f1c0a38acb4b95f71c295abe24f859ca0b7416c48695cea0b7416ca6956418aa2147a82dd05b2bbb2434aee563786964ca2aefc061095d57763ec95d18a3e0d2c8fe53df86ba248c90b505b921a5ab428396512cae1dbc9ef8bb78dda2ea63778d8e922324444868ba9176e416cae7d5cf0a3d416eb329638a0a738ac610c6f518412ea648681b50816148401a851f01d603a42a8855d2a5a4dc4488802302ca06cc2418491091e00dc28395df2c5e0514b208ba90fb247f419a96552bba58dc1fa96af2ba2128482d90570f5a414aae8cca519f6364cae88d86ad5f381468d8def2ba2334a5d4c60b28762ea2b20c911036a58bc3c896412c79577e71586f31b652446a69890d0a42124401a851f0aba154407480eb2c4a06d48d88507081654b49b882cd0dda5994b2895df2d5a1bbc6c789111b455ab637686ef1b515aae3a887530d6959ce3ed96730a3d4dc60d9937108015aa62db8fe0a9b7536c2d156a78c2e1ebab52c1af089217dc3ad87c4a7f308749fc56a386ba1dfc3f456a186ae1d02b4fc41b242959ee37c967aa54f4a9c3a052a9a5521d02ae9c8f711ba234c3bc95d2ad3b1de430b9355128a251c4a588cd11b623dcae9569bacea0bbc22a55d38b0a185cae9569986de1e341e155f18b0a57c48f256979c522e8cb4ac40d28755a4e90c9174ad230d5c076565f881a06acb2f568f8fa65a22b46c3d122495a2e3b18404a5eb0d5c97a56898f0e5a1e1ec879aad0b1e0c3e05683acee2ff2b40c5652cff1be439c567d8aca1be439f40b980b202e2b3dc3350e7959e637886ef167159de13c967586ba0dea936c603081a49b2a92c48f2a4959c63779670ace70d548fe56718de22fc2b37c7d30e7159ae35c82ad0e7951162039444acc71e6c159873aacbf17dc3aa87a8acbb0cd42b28740921b243460bd4d317df305c37a86f317dd305e60b86f71b4958e660f86f71b61573e3e99630a9a71bbc37686f117d5314670a8c138dea304a5dbcbb70dee31428e3c05901652436205809b238e2434b3196390fa650ec2f6840108060dbca69965f2b9e147401592e901da5974181565facc6597c22754d381aa03a428e80230166534aad7c35d2b5d58e6b1c966b2cdb35e43798dd0acd758e4b34564790f62254205822908b2116c1ad83352c8e0deab34c6ef0dda35d2b33c6c12a1d59960a295f3a9ba57cab31c0d701d60d0428e83032cc3008c059565f8fb60d3cb27565d82161d0222cc843112a08a420591ad07fa066420d93e308b2027419a8302acb7595cb2cce150de63672b2bc6ef0dda3662b2ad6431c51594eb1f8ba2ac8b591468d56518dde1bb46d3564f85fe0c0c3a082892c9b042c05956498dde1bb467b564784ea0bfab1bc2d705aa0dbcaa484432bb958c62a8855d0e7157ae0a294dd2bad56be13a837aaa33416418353e984521e5c4978937107a23dc9f185350c9d4a263ec85ff281547f62a8855d0e7d244e2cb81b10bed243648996491219244e20591fd2b5e0d3c3ed8913221e5462489c90d0816471c8fe834f2b5e58c437686f30fb636cc5ba8db1028a1dbc9448949194924368fe9631069e1f6c8e3890d1ba22e8c0a293e919a6479443c88d3241e37ba486d64d081647f4ad79631069e1f6c16b82d5238e141c48994450bda57ac88786ef16e236a46508da3028a1dec4864913881647f4ad79631069e0b5c16a91c70dde244a9f4c40b251310bc94449138fb6369c5b88da90ede05144898ca112930d749404913885e55242348199043a4fa40df490d859a1bec36c890d1226242c8e7884312921ec420d8469043a06fc8f281992bd63282ad7c7db086a56bc3e285ed2c4f1d748d955198e821cec2a89304a3fb471c20591fd2a3258c4b1386ed2c82591ab13d6312c4e58dc6e85627ac4e59363778d74aa331f343b38783294a50ec3e083f50bd65462b25c4450f161f1263ecc4d0dde31f22d0d2050b4147f68fe94bb2c931bb4b23c6f31af152ee6ba86ef1ba147f6b1891c7081658e4a1d85ff23fa1bb4b1f94bb2c8b1bcc67d54bb8dda1bcca5d562b86961d02a5dcd871b3a52ec6d951fda3fa346c6f78e2b1c2a2e8ca5dc5850452185cb1594baa3fb58ecb1481450dde36646c18da90452185c8fe5639ac62471cb1c96418dda58fc0a296412c871bcc6d85641a9ba1e5c4978875240a58aab1fc6f316e958e6b1891c72c6f58fcb13d637028a589ab1bd6392c6d58fe714963d9bde56045d1563b8dde) (ReplayFast.packedGroup 6 0x1e3c3b257839102251aaddc6092b75580611f9600af03180c2fa577f8b2e17dabbec7711be95dee2109724aef316242f1536b88624daabbbc607234d5dd620c80ad069a0c0abb9d45f03cd5dc60d585faaedf035c06a844eaedb09d4160576b8c0e103498e576989265adabb3c48109a15d962bc857f14fd5d8e3038769283d5d862069726aebf5b1c3c9575d87ba48c2badc323089d18be96e87f50c5e111c9ec462fa5ba1c643fa862f0e7a111cb484387ae5a0e1abacc42108a95d5e2c385851a0d5d3e250974e9877311424e8c3aaeab1de4b9b87aea91b1de43108589291a1ebaba9c0d90c815d46206844903460ffaba7c49f1a655d3622387210f85500630687cf0c0e50043e0574b8dea2ee2ba4c5870b1236fab79ccc32de6335aba3d6f31a1d5d163798be6ae871bcc6244bb18dea2ec2ba0c6f317e55cfe3ed91cd08d9533620d94cca04b19dc81246818eea1a0233cc67900715cf60d583feae77161cb9cc62112215cde94685bcae6b161c488c92f125a23848bd89110bbd5cce0808810ae632334610572f87a24a0e3ed9282ac274a1cb098946a62b4c54496545791ea515ab96c285051600e2b95c78d054a19dc26386baae53113c198832d0d71243e1ae877b121d5c9e1f39230ae4b1844a63929123ed5c8e3788d1aae4304f4907571fa52e15bab8ec7cd0e324b7439d93690e715c6e44b88048d030d743f488450d0224b41bd868b0f254f7e3ba93deae330d5c2be873c965f1624597571789425c5a597cb2f0bbd5c5e24f8d2aae2b106cb885713acea31e25d4c36f17524492b88c7790b121884a4687b2ae1f18846c054a58f965294b838638ae1b0d743c0890eae1706640f35453a8a61ecab43c7d30f0a5a1a916c61124595c269aa91e72ce95c1e3e591df0ac65292597cb2f0b795c162ad8638a64b01cc9925703806e1662b78d6f123f1535630481ab29a95c061f191beadff183c32456fda74a1352b7dc0d90c7d45fe8bf8796a7c31dcc9f056f981d21602b7bc5630c714ece1f093b2984323cc4a28c20adeb156c28f56f38c221dbc9ed88e3128e531c90d8199083642c2a0cd41923755bc647188cf1e6930863bc861718415bbe1f49230addb5b64b75c05b03d55ba6301943aadcf0fb43cd543d880650f41ff52b983264ae28e9c43523a55b962ad851cadc7126c8dd56e18e3e15dc39c56df84ca5a12b6ec60d0f891c361f3870c917f22fc46856db8936488c79a51c3a3861e5ab6cc1e703d6041c05a56d7804200dc25556d589365732b69c71f0c715b4602a82c4a98f161ca634caf8eea1dc465756cf86ba1dd41ce56cd83d6062c0f456cb8ab618fa012c097004a5af2b64d6b707f95b1e3b787750ee23362b62c55b2ca95b0e28f95b78ab6157459545e18c8e56dc2f056958c125a52639d6c318e6183c63456c38c2e184463056c188ce0ae423456bf8416079ab5ec3ff08020264b5b56bb812e026420056b981b218e2b5bc37506ee00e2b5ac097012a07aa643c7970eea1dcc64351d388020ffc04c875d23a5589eb139658ad1b10d42335685863e0b828e9c7d1086a474c200832b0f8559c61fe86dd0ec948ce0a59233045d59663e884350f895956241851ca82f183ca0b916ca40b48142ef5639ace258e2b22c35b06f555b6ab687b0abdb10bcb4654d38c423f029f4c6bb0d6e4b362b084cca513185c80650b384ea49ca70ec36f088a0ffa691c36f088a0ff2669c88f08b52fbe1779674975716ec597c8db11c52cae3e5968488ff015c058413f88fe04fc70e490d99a61bcc652466d8332179209fc90d0b8e04fc2e6890c859b1be439d413f921a18043b49591059a58bc48682cd0c021da409f87cd28162fba09fc2cd121a11fcb2a86010b1e17dc89396532cb20b8cb2281990c02163c28382290cda04f496685ad01b2144c2a8949d027e1dbc9f48a89251104fe24a8db31c56172c2568d6d027e5a042b48277216519b6a5995ed29a620fa23fc2cd17dd04fe6918e331c562eac5978b2b1ada08a43638799125e24d449b8939107a23dc44a94b327c6192432791ed08b604fc0a180f70406150418788130fc637dc336858b096e11fa5e7c6f5179d5ace1a182c0ac2b1844b0a42cd921a1734166567388424a1ab18c2b50d710b3616696508cf31e3433c87649bd718843088dea859b0b34b124ba99ece0ff2290c40307fe0ca417042cd859a59cc166851f0a421f34b184521921a171c37682cd175224342909628abb315a432345218a42120c24786090b5a04f428386ef2cae57643b78da8abb31bbc3cb892f10ea23841be96ad1b1e1d34a8355bd827a575a5d4c6ed059a243428f85210aa215742e38ba92b731f3439c4ba98906123c2ae855117521e7c39c54bd845256e25d4c5070b5a52f45d496492cae184411495bca97b576470c82292979591e3108de4aa9f1d841fe5541a3821e5a166c90d0ed21804ac882cca9a71d1caa0528984521dbc3cb892f126e24e441e88f7112a52cc9f186490c9e47b40a185410c3a03dcaa742cd859a534a489c36f08820ff2166d6512c4a24341669649121a1da4944912712261bb4b1496570452582c8cac6ef1941244e48686010ed2502c3e696ac859b5924300876928161f3494496ad2cae1bb43008913224e58a43b7836f0c021da4205858f013608a4166878d2c66))) (q (ReplayFast.packedGroup 6 0x18c2e58a2f241e16148dd81410b7a16ec23883992a3e3de2565c39312c22b2c3b687971272225449b88f7125e238443a875d00e201b44ee8a33141247fcb3a897f04ea600c54c8c13302f11548fcc3350589304e20d840d07fe06640d591f915692b2e3b683930f2e24dc47b81e512c21d643ad80e501c21e343c59817159228cc31f8a510fee1bec8ff86f9159625fc2e5940915321b8c6098ab4b03328cc2108a08b02f1e2c56a58158356604e20683fea4cf153412b9266b02345b4c07c5070dc5603636f851ca62b01cc03893149f8701cc0368fb70d423f0ac05d40b182d60261f3968cb00f05148f2494fa812253a8e4c60323916016093811d0b3d600e0f285cb14a16006a048998afff172c037806d1562483c09e8145032e09044cc578d828a172c54c561f8b0a16eaa8fc92f125a24dc46688f72376192402180f900f21fe43ef8363299719cc3f453158d7249e637c87f6a19f1a84a8f507ba43e0e6498a9178a0c301bc1cc9082a0af185c4fb503780de01b409e8145032e09044c94f3181f208b493c807896074ee47bc4afd863a191c3248543020207d406788f9109a1fe411681b5028a059478993b920ad2be6830864695ef13748ae4af187265e3430b861115692af6528861714d525861f3896094af2cc430b8ace946f282430b8a2094231f6c1a7874093cb05142d149b58c225cd21c9cabd00e201b41c98a5713c90e4e4da8af707263cc45084393936a2bdc1c980e501c201cc038835d0d721be45788b030c7e2bf41cc8a3695e301c44da8af700e61ae4578872315f12bf603889b515ee01cc35c86f92c3e5ffc57e4a3787263fec1f38a372c065e0c8de4ffb80e601c456dd0f9154316dc87f49b595e2587c57e877315b62a845088ffb13ca0d74038806d24e609d413c82c5069626d27fdc07100da295e1f082c7050e295a56dd61f15fa1b045784aa187ae01c403682c90696295e4da86f515e12586038806d06aa0b221c9d61f15fa1dcc3cb892d23aa21f44b081e514ae532c2e58aa10b0a16fc2de86990c1a2bdc7988a1107260f9c1f08a3713ca508c96e8b0287272584a65961f15fa1dcc3cb892d23aa079452b85cb154216fc34c8af71e62284403880730d721be42c285bd0a9618348bd80d300de01b400d8f2305920e4c3ad87891606580c8bf8621146e0c6456d83470fc2502405880f11fcd0e4e03880730d721be48bd86bb0cce1fa41c995670f622c0a798c07300e201bc1eb90ce92c3079452b94cb2c3e2bf43b9806f0f2624b48ea85cb154216142df89611ff642124b0cf3103ca295c2e58aa12c3e2bf43c9892d12c201bc031908507c2064c0c7825f13ca41ec81b93df01f200fc0a0847d2b153cc6037806d1e615ffe8bf8b02a99701c4037907d2c3e2bf43b983d707c22844a6589e4affb18043d454cb86ba532c1d0561f8baa587abfdc7cd2a5d5fe63ed834f0e755fde0598306a7e3102c9f857f5a7e60b6caa75061892a15942824273865609ccaa447eb84ae1fac83055db8fae576ab46c7d12d195d363e6974c871f105c1c7575d881e5d72bb8c6032ee1418e10c906292b3102c4ac545d81ea5172bbfc6032efd5ece20497b2867b21b419e557f80d255fa928c06724a147ce0f891f2a78307d49e052678d42499c1c157f383e65eba9dcc4e7008601e280ad01509c2468c48e8015000a4ee2a55c08f2955334e029920085e70bc41798cd2a3a70d2c14382ca8ccb1f3c2ff8664869b10d4234834d23a55fc635c86b70cee1332a23c415288d5fbeb8e87f4afdb017c25557eb822a49faa01d4030f29501e38f9406afd31194bf3c32529315f9621f843d01d919963158664ad1b101cb4652a9a5521ce2bf1c61123ed56260569588afc3025c04d85fa82eb05d41e157df86861c7439e57dd8eb61d7409d57db86861c5c39e4025881a025c04c80db01ba4dbc01257d98f1a0a949f457d7820a02d2beac19103d95f4e0f1945f032d5f463b0875907815f3e41987faaf9b1abc3b257cb831e063416457c98aa21602be3c78d0d7537aeb5b8deaaf47020c1644deb8c12164cbd180389bc737ac6f18e00aefb082c0f14e319c625df2a32c36728c95f1638b86e4af871034bc451118e221b9286ec0970132100a805c7a103d94006800911120160bb486e57b181365ec2be0c63d1df65efe10c83feaf7b1e8439d57bb8aaa18fabdcc75b27d15ede8cd86b8aeff06a4bbf57b58c7e17e2b7cc0d52df14d460249350af670da41c457b1890600e2bd7c11d02dd123e247851a90ef21dc1bd57698ec61d84bb457ad827e124abd5c75f0bf55d4e06a9752af535b2c2fd57a786621cbabd2c77b28455e062db94aaae93180cbc085f70a3a06a48cf55d5ae9257546e352afacea4abca1141a5834a17dabd1c153081a069c09d818303cd5e563a097950e7553263b794c924055e863c697930ec95e7e01f8078af3b163cbc0579b826a1d921b6c4df09d63e421b5c36b06da00e2bc9c3712f255e6602d92d6af2f035c06c872eaf2b155c2c0579386e600e2bc8c5550b015e3e79885b71f7145fe3b7917e8fef1dbc3fb55a180d25682891c7450b39432687f8f972246420c48d90c8af0f15a43274de38c2e378a6dbcdb72f0d5e365818aeb0c1e2b52bc5c5890c42482abc4c60728390e3e0ab838eaf0f36e43108dc0af0b) (q (ReplayFast.packedGroup 6 0x45ec12f91bb250e11c400c93ae840b418487f404f92c20e4c10285af07ca27c44af88dd0f16583c50d898b0b962aac027821d0c9228bc479404f87ca1db41c9856b0f122c743c5960f14360d742e58aab0b0a12ec25e84d712ca01c40368063139656ac111822b145e21fc46c88f30c8e1a7c2de8169009d1a7e1f2878b143625943b6875d01ca0384038806d00c60e7420d841d081a2b2c47c83ff15ca18e43fc81991ef24ee4b78404f86ba0a4c148869f247e1d3c422804f28692b2e3ae875b0356502420693e6945f21d4466967523761a3458849cb8b0a0d7432488f311ea23ec43a88cd11b62254b3a837d237616f4a58845b08ae013c1cc8f4d124603ec517498b840a16bc1f2960f0b9608142d783e52c1e257c1c9876d00e601b455585850b76236446d88cd11ea2be246ec95f12c208142b585af07ca25941c9876d00c62cc44e5898b1556175c2c284d70b76236446e88db119a252c47a91bb0f661ebc32486470a62108c2128a9d8a8608ac40849cb840a16bc1f2960f0b96257c2d783e5040a25842b580e501c218fc4e58a3f0f1a2c7425e839100e201bc83f8b3113e225941c9806d15562a7420d8423084a0ef40c9818f21764124115814124a12a76a2a944f220a087409e83ab032d28fe59880e301c201c450d844f2af9272e072895f01c218fc2d783e5040a2cc44b0856b13e225941c9876d01c601bc036898b1556272c50d844f084255bcb848fa321125154aba830d13c314fc4a149cb8b0a25943b6806307221e3458e84bb0d421a7c3d79755128a252c466892311ee483cc02835f0c92051ca7a498b840a16bc1f289678b96583a4afc2050b5e0f9456745af840a0e4c2d7895f159d16be4b382050726295c3c589f112c215ac3c48b1d0c1e2b94306876d0eb6262c4e585b70b5e12ec50d835d2c1e135c4b2839300e201bc03680630b96064c0c78aab13c20e8481a90711e3a21fc0a081470456248c517c6732b152786b0784d714362594037806d00c60a444f08f19206605040a3947300f92786a0495aa93970814b0785cb12c208144f8875b15560e4c0c9818f281201ccad58993028a410a4c5c3930c1e2b94306807313165024ad5918d2189262e038806f0b6e41f434c908492cf0e4c4afc78312ab0794411c5d5157915ae1c98a4307ca1e0c5238617146508164b0856b139608141c9876d1466185c523878b13f628943cb892f119a5a4c51791bb0d1a28ea2b5c20507261db42b58797125e21d4466882312aa257c3078a092cea600c54c8f350d1a2b124afc823040a0e4c2b581e515e21e244aa876d0f2e24e444a892f10ea01cc037806d00c62ad45068ae312be186430a967504ea259c11589e1083a23e43fc807f2f1e1b0456f496780e201b48fc845a92ab1e2c57848238726208c3cf86010c061db43cb8939112a24dc47b892f119a2554114845b2cba193a4aac97b12ee253e4bf91bb0942262a411c393040a18343ad894f0452255c1c982050c2e18542b5876d0eb618344a781f7045608a44b3835d25021e5c49788752cea012c41e8823127222540f2807300de01b4031895513321e244c789e1083a23e43fc80792f1e1b044c549e184ea01c4036981692cf0e4c3ad860d12ce185c4f0940912d527863ad878b3001259e3ad8956929f253c1024957a81225fa4a7c76d07261e5c49c889508b624dc47b864f0206018c22b830f040615043ad860d125e20f441185f7033217d40f280e50056204428e8955129e14d49f149558eb61834a04494f8836183444489990c2e25fa411d3e5129d15ae102860d07261d6c2b589c922ea24bc49b8939107a233447b8895104627dc4ee860f13c2255420d940912ce08a4327895703324f8c51f85f501ca00ac444851c947f18044ec89d30a6646ea4abc75d0eb617dc3d383fe92ab50248f6896690470e4c30b89dc8ad71e2c82b89dc840b0e4c4b0876d01ca03840318797126e23dc10283910f1a1e2c31f882312aa28fc523921f0fee0c743818a2b0c8e19242b581f5277d208e1c8876d0f2e24e444a807100de01b4411845708aa087419a90c9075644147d1891b2111208e038806f08360f5c1de420581ca2b2c07082050f1218fc1c9876d0f2e24dc47b981b23fe07943ae875b104627fc510896b0b9628142c2840d281224445064823b03608143c483930eda1e5c49b88f7159624b48bd892f119a0794039806d26aa29ac2e58af9156108161c9876d0f2e24dc47b981b23fe2b2c49691d510fa24bc43a81e50f222a744e789ff14be255c1ae9675250252c4102864d2056208a326c939112a24dc47b822b0c9a47ce081845a840b088c0b5841f23e60812a58c11d0b1a16f2411c04b03ca01cc038806d00c6052c40e88230ffe01e4a8f85bb1ee6162ca58551f897a12ecaab4a9d87261db43cb893711ee2b2c49788cd153a547c2e589d8953b0e4c3b68acb0f2e24dc47b85cb125e2334039806d153a2be45024a9d87261db45658797126e23dc49788cd00e601b457c83930eda2b2cc0d8797126e23dc8ff85cb125e21d4b3a827512722254470875d00e201b44bd9817083610341ff819903564a6c54e581d866a0b02c0dcacb072625843b68a25303628be2e58a2eb03728943cb893711ee24bc466951f80e601b457ccaf92375304e4aa892d23aa24bc466807100da) (ReplayFast.packedGroup 6 0x45e47e18bbb125a45ecb398bf3135226b436097ef17d93f0e5f283e317e202248bc8939112a0f5c5f586c117da1e3415282c9066a115420d912498270904bb04b9b8a7a15c2581c06105192bae152969317750f8e1f683e28d271c6c35b43e387c617345f143e387c6174c5f443e38fa61e6c5f28585079e2ebc3c38bbb06ba1e145f6876d237e2fcc30b85d517a65554ae986932bf50f3e1e78bf10fa60f3c5f88beb07c61e6c3c28bed0d8617545e943cf96060f3c5dd89a9135a2fac3638bd315d62f145cd97ef17e52e6e21085d117d2584c5f24b9986d600e40a7838896b715ec59ec7d90e712bae4d489ad081e0d54bae83dd2506082c59e871915d62fca59ed7190e7a15dc076832d0d7213ec164438d88120e321e7cb3d17e21e1c1e74b3d967a2c0e5818bec967b0f2c1b3876b135226b43c682a507862fac3638bd32e564684b9681350eca19d460b43cf879e481a581c6c117d52bf6a6087b295f3156c28d4af18ed65192575c41b06aa48c4575873d0df245fa575c20b0aee0454076832d24412b9633a86b6930f08ec21c84628793103c1e4446596b6261c5cb846516b52b8e28c85f495ab0f7414391a088cb0d543ed8b9d0ede2b54496917b0e761be43d8841b08ca1bd459e446586aa1f6c20883e708c92b5656a8b3d0dee2dba4c3c355080e261a56fc407080211a410397ea95ab10441a38b97130e2e74b338b990fb61cec38886ed1735261e4c3839307d21f5c232846d04161d0439d83312fd50f261e4938c959310441a787db08d12b1603097b0956b56649014ab18bb6427252bc6a10d2e4502523c30d2195290e16e82d5182d28fe1038097022a495a51bc1dd275528ce0818570945f07340d94a2580ca489a510c103067615c4464887093f700fc08f81b701f20674be7807893ef149478d49e1822201b410c92fc9397026419380ec9317151423c84be92cf047c0f8819c92cb080499f495f8a0604444aec6552f21255e08585510166008c28d49558e261cea4a8c7130dc92376300902891b30cd4bb6487f8fa2216e20988238ed24e9a3a7c41b2db91a7e07d8078897747048bc425f883608163e687c4803308141c980e501c218fc00c84bb13ee45e4496917b250e185c3fb831d139e254449b88f723aa24bc466877300e201b403185cb13b2161490791bb2a82191c2de85bb296207cc080853f102a494493b907b1605081625d801901ca038431f804f0726081412f874f031e064c1eb8a370d3e28823a7c39307ae28dc510931514311a7e93c81e500e201bc03686170fee1a7c83f90bb1ef216bc824469f80e601bc3508fc321a6423c82f85af81f2248401f90be84bf013c00c84bb040a0e4c8bc892d22f6079407280e10c7e097c30b92872ce61fdc37c877307ce2894609957700e601c435c425f809e006425d820503ca29ac0c785cb03262ac41c99179125e21d4b3a88cd241e05144cc81472376161449b88f7125a475447081e50ee645945788aeb0b76550432393e122da11c498c93df0a4e20d4342889f094d08161c99179125a45ec49788cd03ca0394070863f04be16bc10297ff14d516be12f839301ca038431f80710b5e57b451045afa2f224b48bd807300e201bc30b92870fee44fc87f841b0df2433c1de86b91431097e1c99179125a1dcc07280e10c7e01cc038806f00c616bc34f8a3712a628844fd87f7243e420c89f90ff0c9a0c742a684250b66433c12f885a8d3f0e4c8bc892d22f624bc43a877300e201bc036835d040a291cb3a928104ea04f40cb821d303a4a92102c0710c2e081494345af80e201bcab8456b84ea0b1a25ec67527e512ee027801913ba12ec56a8a33240624e444a81e514a225741c980e501c218fc039807100de01b403185cb15325994af98141028e12f42b5861d0c3616bc22b917f08aa08ac1889255102a49a493b80791e3a512479445af80e201bc20d955d303115ae901892d22f601c40379355243e282420d83c70ec6255a25ecad50726480c49b88f712ba018c5788ab50c921fdc90f864d0c8e57dc0fa831d0a864b9a25dc04f003227740f28a5112ba2b541c980e501c218fc0368063004e006c22884bd0b9612ec54c8ab524061fdc90f892f126e233447b8f35092a2bf225ec1e514a20394070863f15e212ee2e58a99097601cc038806f0b061d7c3b186bb097a0f4c1e144bd959228249ef8669158912eeaf9978d12ad006600c84bb159d006607280e10c7e013c1c9807100de00640c785af07ca27c425e9571143512f60c7813d0ad62cc425e944f0d3e0e647fd45af8726255452b401981ca038431f83930b5e079400c882307c900660f2819301c60384039807100de01b40318b3114ae25944f8960f0ef2172c55580190d3e0f9c0f98a4304561d3c813839108425c24ab7844f2aea0c348a989e11f451d3e521807100da28fc7bc9049072200fc03c8141297d1a7e2c2877900e601c4037806d0b7a5d54797907f211e23642a686a101f223349de91ba80333d6482290bb21a641e401f8141003116be07280e10c7e0e4c037806d032e087425d8a5713e212f42b5c967155512f6598877912ca01c403780630b0a192447988f511e2233446d917b2376483c2de85bb250e013481b94b10836290c00c83bd147d12ee1c9895507c900662d987790c2e192447988f1119a))))) (q (q (q (ReplayFast.packedGroup 6 0x254018801d012e3c5c7788f2f1e56176c2a581fd08f2062418b830b1e663c840cf850b116e22e49349247098254c426b84db1e0a3c9c2d584ae833f026c79580951de214a439a8f2c8313026c7958479012e3c5c2a585db012a3bc4045819f0a22142c29681892f1a3c9a0cfc1fd0a9601ac45c88bd248e206ca9880f31e0a062c78c418981363cac04a8ef1006200742968f27095a1724258409f96021a44557806b013602540458031003a026404b89f513de061c2e78a4d20d6062478b8ef11e3e3cbc79585db062a152c23c8ab91e5a027c285852d1e4e13fc256409f862a176c45d88b9117a219c923881b2896067c04f8013276d2ae603580f724d52936bf380df01b618fc04d8099012e17fcb4585fa831327bc0c385cf03fe1a44035809b012a022c04c8097149a3ef47818f491f0e151418a8ab9114a49a4419881526ea03cc0dd8f5903123c4a55cc09b1f7a11e42a28031003a130426b84db1f5a17342574a4d83fe1a4404d8031003a02642a585b7149a3e1418a8ef3098a130c23884d71f5212bca7085c515713bce04d80991f0a0254780854b00d6022c452926924c62054a3480f51ec60ae47c64a4d8d22025404b8927114a20cc77e8a4d1de60494a254efd8132025c79d812520f12936348892724d2152c0ff806b0116025c18a8f5d102a03d407b8f3d1e8e0acc39a86b88b9f1a4404d80971f3e3d042e78f251eba3e8a2e7c09b1f3e025477e8031003a3e042e785c5095e19545264f8181be036c31f4a4d9f423eac2948a4c9ebb04947d949f58132025cae88b01166a2abc50f877b013602540458099012e4efc52284211dfa3e7c7a08f810a8a5cdc4fa835d1eba09d443b934d2e124abc079830b2f013d76b9b8099012a3d7485d975586960c02b9bc09721615aee20893eaa8630a9435d8761077d4c3e04c8097261d4efe04c80971eff101c2004b0195b22c048df8b29013602647bf8f930e321b5c7cd52f38132025c204943096030fb458050798132025c79d8f1f1f0e3ece49392f328952c06bc78ad98f1219d49df4aaf8136026404b8fb31f063d1456c9737162a3e44baa87a726ca5aec59486d716023eec3df907915d25384bb08aaeaeab5d543c487192f895d56baa97d72fc25f9e06f80db0c815f5e06e80db0132025c3ad875f0ec65f1435d97e70f7e5f5abf3c09701321012bebc3a71f115d5604b8f4501365d52be2c0991f06026c7d98fbb0d6a1b5c33a8b28aec32a4cbc697609603026c7d98b1516023edc549978d14ce12747d357378f0a0fb49034ad9ae6e5f141f68ad8af8b2c543618a671f6e2c04bdfd4d12f1f2ca43768b14af1b00c400e8a9309621424a708ae89f6f00c400e857b0b861412580cb35162a037c06d8031003a2c047db863d29c22a4c2588aaf2ec312847d34fb79f6e185c56957558bf241e45744ad9a37e481c06f80dd005e2b643c3872f05563eec34b8f72ae6f2c7c1f68f90ae0f1e84b15438f850e0e3ab78c40b05ee0c8c201821101d95b7616d840b12b20c1408480b2ad43105414382fe9e0f392c7838eeaad1b1e743a04f0789c23b923a5c8fd1e0e1d2c347565d8be6464214cc257053121ae3ba886b2ce9484e909898aacab0d5468056278de63492232c465173d57ee4039050abef484c03e55ed8cd25a8aaccc0fd2771562e2949480aafb093cb9355778ea65f12ab8c13f0be930ee3b4876b1876316aab5c775280537663768dd8aabb01549694d338de634caaabc6f3194d5556390873aaa7b1e742be96a0aa3f1d5c3d290dca9eb0d0c15082c8a9831bcc69354738de637c2a32c7a30eaa037ca24d7e10c7150d63c683c6a2631c4c3e5966f25821cea842d101210a0e6489853e7841a081cb1353e3886a5c1cb0891df080e1f44bf4968ca74f1da420c93a6a77f1c8c35a534580424d129d5c5632fcd4e3604482c4a67f084cbdf53158c0e180c6c645c38962170c25642318c8a08c297ec06501f60c2c067525b88a60c3c92d5057a0ae4ada973c7692ff94b06595936923bd4af63088fc0a38b1dcc30791c4a4f31de4b9b87b2a4af16143bc92870c2e5cda919c11d03e648ca913c5ff0c0e06ca8ebc4730a1a54f4253512580a25f5a888d1bb0b0a475a84ac67522213fde89290951fed488602b92d6a3f318242d651c187964e328a9c711278544ae04c832b2fd544960de8ff6a20b44ac34c90f4a1a70c6414d50cf8dbe0b82865c54d258143260788078a17f154c269509787a20a941614ff9aad654127f8cff1037606dc7fc4ff19fe206f484b503d9fb6410c0dc903c9fef3fdc0db8feea12b06ec84a50bb962a271413c89f4a11f010403c40a3807a028a844c12502dd41fe2ad85f32a6541ee4248833263141e67db85db1f6541c62ad9532a0c307cc798505f8bb206ca82bd2bd0671412634c87e089e713cc7f4504588f2151426050378aa2595281ac01f20693fb6048808f1fd940d601a84ac9143228440750338ab2122426a5029a7aa1304813c0111ff7005c93d4fc38de21c2a575c54f0a86191a1d0c06700d20e823f2c411068e0bfa2c5c8290fca162cbd749ad87ce4a0a1f1c5ff0c5617da1e7c3e317e20f3c5e986c717d526a607d92d100f10f3e1f18bf1079e2ebc04489a9178a0d541f382c9059609d45f586c115d62fb24d4cbeb17ca0f8c5f885d117d2) (ReplayFast.packedGroup 6 0x1c449ac83e5092e3eac257915d09ba3efa257c4e109b23eba24bc7d30e821ce4388935907ca0afc24b914909b244ea24bc4db09be44da1f2c5c507ca1f4c39c8715254e1d045438fb9092e12bc55e9690895f00740188b1f095d2af62e29163150e3ee407e87d30e8207bc10b8219212245548a082b322192a1e2e287d30e820afc8a045c58b8a2a1c546c5cd09512a1e0ca913309ca44f241bc5d30c6d171604f89bf151a3ed42728fa7106e18dc2e284a8906f1f4c4df87410e724a9c38a871107ca52647aa85d9157a20dc7b982ad150e3d842cd85ab0c7e3c3c0f782170426012c7948f45024a06dc7ab819c957b1f4c3a083e50c5a2caa41bc7d3137e1d0439c92a70e2a0f94a4c8f55157a20dc1098b2b86ae465a41bc6cf1e8a2cac36f8f8304ba12a42d5863f1e1e086408f81b7106e3e72595c5fb0eb65b9a546c7d30ece125c54687a9157b169c2544a8d87ca1f4c39c8715254e1d0404f949909d6434424b89bf0d9e1e9c2e984a90b3616ac2d2863f0c6e417410b8219042600fc84691510bf642b408e86df036e447c0a5937310392a1eb4496d705550f962e989bf07ca0e4c0f28abc937f1f4ca68871322622cac39c860d0caa0f9204fc09f137e1b0404c8a87212a1bcc3768a8c937f26fc45cc34b117126fea7389be966b0a941644ab9803a00bc1468ae915712a1e3798a869653025404c936c95d3007401788ba95731064a6b4a459ff24d5245dc34b0519027e04f88bb01be00c40cf867509a922ee45d978e943f037c06d809b012e5ed245dc0df0062027c2ea84cc8b9f0d2c39d409fa5e6027a230c09b013254e21eac75d0ec21ad204fc09f15a60f5445d409f87aa173c1a5809f01ba036c04d809908c2026c04c8097080a1d843748ab88b9f0f5404f8a45143e026c04c8b29081627142e78421166a4e0457445cf87aa2ca404f840b01ba036c04d809908c2271404d801d0132173c99c8ab89653535c1ea80990136027c06e80db012e1004230c44f27022ae204fc09f07aa01d406e8099005e4efc1f38b2908c20b2415594cf212a2ae2594c40724610f56aac83d507da037406d8099012e2ca4227840508021d743d0879a9de3138c24b43d581ba036c04c809707aa54249df875d0f063e22594c7870f361e845854b1f81be036ca7085c50c712c6e2a294f696170dbc86e4b018d323eea574c6f116512b4e04c809715830dbc8d64ab995822ca2557c1950585299e7f9903c9173025404c88b89177271437b8a928b9f025404c9000813f027c45d85ce9173102c18145cf9172173a526c75d219922e63e980dd01b6026404b955907da1e6c3ae88b893eb3f343458fd8932f18fc2ff85fa91775a3c04f85cf962a0264bc79095163e1b0c0448a668313026404b84452ba1027e04f81892f7e1f2cb44409f8312027c06e80db0132025cae892f328b20dbc9b790dd235a1e842e788bb2d122c5245dc01d005e0a340c480db01a2025404b86c32d12265c85d8a671e6e3bdc7db81b904a63d2a2e7c36f21ba1e84b448b1e8313027c55785cf03121a6458589f51176026c04c86e693eb037406f80db0132025c4fa418981ba037c06d8099012e06244fac72f033e1d8445ccf890809062606e802f0556026c7ba809903123df434a86e71635173e06e802f0556026c04c85cf11723dd40c48f7d0d2a4e0458d48b98d3222e22e7c5cf0d322c2c34c94d111771bb458d48b9aab22c7a2e7c02d01b6037401782ab0b9e05e478e45cf81ba00bc155809b1eea151404a8ef9012e3ce404c8f690f5601ac06f80db011604940fc85cf1ef21efc7b78315117218e42ec81a1248e033c07a80f71ed61cd47bb48b98caa19647bb8f4d01ee06e492045cf812e3ce40fc809b1eea11e42a28031003a16dc2ed862711d649a425f84d709b612b47b8419f8136026437441899ed21b5c7be409f81ba036c04c80971602027c0c4875d0f1a3e220c4c8b90b9e062404f8b01155e037406d8099012e067c3b08f892d1e19d404d8ae916522b4c2db8fbd0a122a4a0cfc8b90b9e062404f8b01155e036c00e802f0d76067c1d89729299e4bcc88790bb051a2b4c2db8f64833f026435d809f1602037406d8097033d22e604f8b0101ba036c04d8099012e22ec45c85fc91772c0404f8f8101ba036c04d8099012e17fc2fd88b98eb61d7c3b186bb033f0a947c4418996021a4455780df01b6026c04a8031003a06240cf8ef11e56173c2ec94e10c7e22e47938fb7095d22e623c854509b614b497684c08b9f2c04bf3419f813e2c040cf43a9837208ba0cfc0df01b6026c016809702f218fc32083b50bfe5eacbe34189813e026c04c809703123cec7c28f1f1f0e176c2e741898312027c06d802d033e05e404d83a91f25067e04f85cf01b600b40cf850902f21e341d483b52f8e19d49038b288b9f036c01681790136025c3c683a9076a5f1c3af85fd240e2ba20cfcaaf08f2151404f869101b600b40cf85cf0a1622dc93488570982136c0bc8391076a421c7b845cf88f2151434880db005a025c0bc85cf10ba22b426084db1e86176c7d6419f955e11e42a2809f0d22036c0168097033e22e426b84c1115648bc2e78178917300c400e84ac8b9f0e441da90871e72176c7bc419f88f21514018801d0a1622dc93484c109ae12bca7085cd15d106263488aaf0136)) (q (ReplayFast.packedGroup 6 0xc3c18e8fd31fca045c2ab92e4a1ab138c34c90d4a26705b40f981931f9544c60899308a23f14f4239850ca21b0ad47c18fd2a1bb0adc7ea50d189ae13a426784811fb127de23989f69e9b027c34c86971fb64c9c7f2429d864e3f4404883211fa60cbc7f28067061203ac07381030a86206c409888b10661c2c38786d70f561eb47ee8fe10c8217642f98fc928ea0682009c1ff00ce0e647a6881524ea215c009829c9e9b003400795528677040c184832d06523f3c7e88f4d1f9a493c8d7833aa19b024412e954a90570a744159528a17707cc0fa8fc39f8e0ed47eb494381221ac47ed806b01de036406a80d701a2250c7778111021a41b47ef8fcb1fa614fc18582e51f86497a4a1c6b11fb63f8c077804109c601e43fc8801128621bc7e9908f86160cea4a1c1171fbe250c29f85431fb61ac47f2494382263f2c08b8fdf01de036406a88251146010434880911c9a423c7ed84e128da24647c980150ffe21344a180c9062a0c5c7eb8fe50d521abc85d8fc70b6e05b47f083910f7e4c8c31f8451217b190c11950bb876a05e4099979a928701944a188f91f8e07c40fa8fc91fae0ed4a2f508f822e3f7c06c80411fc613ac7c9869104ea200444e8fe309d61b249e789f4876f48d403c43b1822e3f7c85e80ef021e3bbc08b8fdf02263f2c85d8fcf0122036406b8e4d211e3f6c86682ab12860c547eb83b1076e5bf2847c1131f96043c77781f30122019408b8fdf01de036406a84e1202a16dc8478fe10ff2200c93b88f91192417418b8fd71fca1efc970863ea19b00dc06c84d4a17b14f429f8fdd20663f6a85dc09103e60c4c9c789432b4a0e442a085431faa3f5c7f08fe5215b117c99142cf86160b941674fad8b6e3e820bfc20103ee3f1c7e5817f1f5a3bba848c5412315265e10c87bf0dbe265c320508d9faa0abc7e650799e963f32455c8a91156468c917816f00260a5a836c06d021e03b2835c1f5061e23e282ec091062a20520c0c1811fa940f6060853f0a7a15042a18fdb1fba3f847f2809b20664eac7a28fd2a0730c341898fd325de3f42800c5570f7e195431f4ff9a59251aa7fbc0711c9a4adc03b8fcd0076098c021803925923f627f9cfd5075a3f1a7e1c1f31f753ef626f8fe29f7706147e34fb789823ebe34c8fe29f5b3e047e98103008201e43fc88a31e763f942b1855d1fc23f744c585b71f53060c7e34fa380824f327d0c1791f8d3e7e9b396a893c3152c4f08fe09f3b004c14a4f9381fa01e27c6c30f1fad3e1e15f8fd49f0b040c2ba4f8388de3f8a7c0c4e11ef30644777433b85ca0cea7bbd6fd1fb53dd61d38fd48e130fd43d583ef20da1b3c39387091fc93dc6048955e9e9b3dac7a64f6f832a3f527b5c103063613848654f69a06e3f624f0c5450a7e3f747ef809b13c13d9634b8f591ec702440478fd11ebb0fe47e44f59861a01a493d928f24be095412e88ed05c63f4438583ef07f21b3c1fa85209eab15640398697061a51dc7e8924f10ba222c38586cf2c593d367778f4b857a3f5248bcfdf0d220c347a4809f00ea0cd4726807b0a7e150c2a08fdb1fca3f840398f451f9604649b38fd72b8e3f1c10b89169e93000c00793a29e8b08342af80731fc6027c38e93c91e8a03b27a3c0930a7a01ea7a2cfe31fbe043477784eb0d623f3c348820d1c9a3d147eb89171f8e455c1cc8fd921a648d49e249178d22245c1c890d324861fe403f4f458abe3d0e3df93ba9e8301fc777491782f2547409993a8920f1eac31f48719e723f1a237c311020611bc19d86950a7e21c448b8fc290e30c44081846f06761a5426f89070dea1b22237c69509be0c44081853f10da21a4438926911662324a3084c327621c3c2ba846f08f2185c3678fdd2dca3f8279dcfd30622040c27090cb1f9e3cec79ec2af1fa93cee7e98fe309c20c4429f81031f9a010403c87f9100622cc46493b10dde28ca79cc1871fa93cde2a695151fc93cce35084710a9a1312797c7cd01da501c91493949e5b0d5c3a0811105952ea63c587cd088a10243e1871317513cae32290bc9e531bd4ba04f2786965a82792cff720713c862f18e089e3f45d466b4b1f88162c7a78ec6f317e10c0601080b30601069630181a49e3303f49978b9a9e2f11c4a304f13830e3902787c0f1253d3c1e02b81649e0b017c0b24b9b8a4a2e6a773cae906093ab60fc91a3248e21340b7939103393a9e75386970d323b9a753cead0d2a3a9a781c18f1c8105ce0b9813a9e034a5c2b84efd9e0e137c2758e449df30c5ca3c4ef7835e42c2779c78515cb1c445724d27802a12fa58fd1ad04220ff255ec2db06052a1e13a8958943f161c8fd85dc8b8b18f450f80ec87cb0f944df86550aaa5be431f43e58ba60f943e987390e221c5437c860d137e4eec31f82190b9a26fc3e98a8d2d1217143bb87af128a233455e8d391a8e2a1c8dd4abd8eee1ebc4a288cd157a2c7c56495db081e104c5958d3b1a92419c9074b2b8dea1bcc5e94b1f99c6337c673963519c12af63bb87af129623dc4a291ff1579171669e85c51a5e12846b04abd8eee1ebc4a3894b255a23343bb8abd1a5a34ec6a4853123752af633494c12c4e161446689230b3a0d6c2508d2716c2323c9ae970d18712a3669a86f31acd2a1eb8b8d588b8b356c6a58d6b1a7a125e2c297310b390f9654687d30e72) (q (ReplayFast.packedGroup 6 0x46c2ed944b107222f4288850f08f24e44a484fb79f9e0c6c7f2855d1fba15847ed84790ac63f8401390391fbe0c4c7e883191fae033408d83f91f92512c41a92691f7a3eda81cc31b1fca05bc2ab9038a69b1f0498bc7590dc54ab69638f84a12307dc8484f9f8d2e0c6c14b885d1192222c7cf4fa1806605bc7d08691255a0a7c7e752ada55a0ce412a802f02de0c6c98b809101263f447ee831f04ca15647e6906d1dde0a5c92187f9256d4c5e18d85430672095493d52ad805e00a410081f303fe3f847e58fd70abe4fb2415c31b0b6e1a8441551518a8615342a48fdf1fb63f7404d891e88571eac7e581f3072203bc0688fd302de01d408c8fd5074e3f5c8a884530856221c93b82af25594c1e18a8fd0a5df07fc03383390ff2003447c8319061e4a7c7e752ed8d221ac448c8fdaa5c30104957c2ad1f994a762a1831d102949fe49e8fe0a4d70c9493f523581224c1a277d22f210d05be7dd816f09de3f7c10ac4eb1fc505be2778fdf067205bc2a08fe1042a4abc777421589de3f7c0b7853d1fba08547ed909389fa466a0b7c16f1f773dbc777416f82de3f2c2778fdf06724abc7f08f8780fe3d2e401892b919224f2267c8c90add05be2778fdf0672133c0b78fcf03de0644103820b1dde3f247eb808f063201ea19cc0fd02020ce2267c691042a3f6c2678eef09fa08547ed80e909a5133e34882151fb607bc0748f871e96133c25984811fba3f64049892a9f0f05bc7e7831905263f5c935938e9e971a4410a8fdb03de13d47ec8043144a024c4fa492b8086289210ac4ef1fbe24ac7e382091f9604041078fc9011e07bc0b78fcf00d208547eb8319042e3f847a58eef09c242427a5c92b1f752abe26c9362925713bc7ef853f02de3f3c0f7892b1f96040455785b71fc208641098fd71f9251d418c8399011e4942557c4ef1fbe24ac7e581010a7e2abc7eb82111f9252ac0b78fcf061a3f4c2778fdf12563f2c29f8101202a3d2a557c4ef1fbe24ac7e5853f020205bc7e783191f5e004a495c4ef1fbe14fc0b78fcf0322081c106820b1dde3f247f08fd701fa16dc49544ef955e3f4c2778f4b9f0e3bba557c16f09de3bbc7a58335155d13be2778fe2a053010c92544ef82de3f3c27780f91f960824103820b1f8e3f247eb839925c24a7441691a3000e48bc3ff92ef0d22434a277d09302de3f3c0f792351fb61a64271902906323f5c277926ba46e01fa91ad32f1fba024c0b78fcf255e3f8484981ef01d248d47f292ed256249aa976c16f1f9e01a40f787f929520c3439a8fd2a12703049578fe10a96424c7ed52af82de3f3c0f7821704323f1c867d5a51fad424e2a3934c9ef31b7c9bb852293eb40cc7ee461f89f212ca1d8c4eb26d905be94f816f075b03fc07d83399ef23f2a0b7d3b703de039c7ea82b7055e3bbc7e6806527464bb44008fe110de05bc7eb830f29523f7419c8fc704123f2c2299093262e4ec47e882e31fca09ac86743399faa0adc0b78fd7061e3bbc9d1880110de4bb47f0927700ca0eb41578fcd276e20c441289f5255e3f947e582070c3e51d419c865305ca3f6c8c18fd082df4edc41283ad03de085410884ef1f8e51d47ed89f502de3f941d893568c3f07bc104820704164b847e38fc928ea3f5c20e816f011e068430f881489df07bc10a821104323f1ca3a84ef1fc14ede3fc93a3264d4ec6188833ea7473f8c94f80e901f64f1403f8fd909c64e469e78fda875b3cf41d652ef80ee01f407e84e909c63f7c7ec863b1fb50eb67e683ad253d4b86104820725c10eb686e8eef00820e4407d80770ff220949c78fd5075a3f1c95f92eea71f085410892e1a5c23f1a9b9cf751fad4dbe27580fd26db150451252ed84320834976535d8c0a16b29adc54d0a8615247ed8fdf269b3f74997c4f9233545562db84c293eb455410589f51f954c9e86e8eeea2ab43748aa808f25df3f2410392eda55e3f2a8aaceef1fae0c749578fcb040e08347e48fe10a9e4bb40208fcd055a455407d8fd2a5db08347f0854f063a019c0f7924b01f64a7e9538fd293eb437410c8fe10a9e08447e4808f03de03a477780f9253e27d47f152e1a48a3f2282bceef1fae114c18780f91e7a3f34020905705c60b947e8826b230645bc1708fdb0d221b7c9e68fdca55f3bbc07c8fd7254e3f4c49d886d1e7a49dc956d2b71f994a9e1598fd4a2ab023c0f7915525654a7ebc0929f1fb527d607480e71dde02fc18b831d06223f447eb8fd304d6085410882191f8e3f24a3a8fe1055a3f340208077257e1fe44008391104a227415586530d223f6c9e78fd913ea13a4364529f811e4acc021926ba79e3f6291ac06506361a5c914d27b1eab23e400395a29e9b01cc04f80ed28ee0c2419683231fa23f3c7e9825d1e9a0a5c42e888b26b61b5c7aa8fdc9f3f0c6c29d855f0aa615643878fe11fbe3f7427580fd1e8e18742ba494381fa28921d8c26b1fa2098c7e6802f00520ec435889431f3e3f6a1d8c26b1fa2098c7e68037005e00a48d78fdb0b6e3f842b193670f7e08641d893bb200204628fdc6b1235f158426a5197862e3f941858fd312860ec28aec4e3019a02fc1848071013e11e48ae869122de0aac5838fd100663f3418580411fa601e43fc88a3097e462c7e385b707624d9c7f0518b842a05e28aec0bf279a4556020908ca2a3) (ReplayFast.packedGroup 6 0xaf409d8f391f8e07e4047807b1fb604d426a8fe51faa0adc7f18eef0d2a4b1226ac08f1e723f1c0fc813500ce066415e813b019e468c08d8033065e0aac1c8816c827701ec7ed8f391f8e009c016803302de14ec2a6854b0a7e3f947f08fdf065e5fac97f82ab01da0dcc088813b1dde165c2159752867f1efcba942bd83323ce403d82bd067e3f7c0cc84d5065a1a7c79c8fc703f2023c03d8fdb00ce04d408d8027005a05bc2ab8fe301da4c0408887f9104a23e42a593070f7e3f8219fc2a5254e3f4c0cc84d5065a1a7c3488f391f8e07e4047807b1fb6019c09a853f0d664a3c40d8fe510de22b47f184df22aa0cfc7f0845126451a7e03d8f39114e0af226ac4d51fc5143e79c8fc7011e07e408d813524a113560cc807b1fb63ce47e38027005a05bc15e832f114e135429d853f01da3f7ca459301022e04447e587f91fa62094922839120ad135679c807b03320af419788a70d223ce47e381f9011e01ec7ed81351faa0adc9628eee857b5f741ea86b50ebe04ea03dcf391f8e019c7c68e4d09aa01ec7e782bd1f9207e409a808f0d3e4a3c476881310661ac47f28691023600d400f8027005a05bcb5b83130b2e0684387870b26e61b3c8d887ab0c82143a34fc4d500f63f3c1518027005a05bc077833901da154c7ef42bd826e04e4189407b857a3bbc26a86910d3e3ce47e38035073201ec7eb80bd040207e47f08fc90abe0fe47e8924f24861fe4999407b806a00b479c8fc70d3e0e647eb813509aa1a447c682bd1dde1a9c1c8816f1faa3d647e9845f123e3f7c19c844f00ce3dc47e883f91f92023c93d807b251e095c26b88ed1f9a1c242664f5989aa3d642b08135075a3e3434882bd1dde3dc47e88f391f8e1a7c1cc8fd7006a0fe47e484cd011e3fea7acc135075a3e3426a86911ee23f4479c8fc70d3e0e647eb8fe51eb2023c7ae46a786460ca47e98fd1075a3dc215ec69f1e723f1c86e8fbb02de13547c68f391f8e06447e581f3219a3d9c7ef83390d2239347ea82bf057a3f4c7e68fe31f4a3d940478fe51f921ab435391dca19b1a4419182a306523f4c7e78fd1075a433286ecfd707323eee86e8fce9f1b3eec7c680c10a7600d4999c07f09ae13327c6c0750a761a7c1c88f391f8e009c3fc924326da3f7c2a18541207a3f947f08f8d1f9e0e649998fd71faa42b408c536d806a14ec9cd533389aa1a4434f8f391f8e009c0b78399249e3f5ca3b8fd091173ce47e38027005a05bc9b481171fae4b941cc8fce89ab00d444584d4a5ef010c78c95211fb941b61fc8fd09e9b04d48b78fd101222892445c5531fbe0ce479c8fc700ce14ec2af8fe1040204d42ac8fdd012623e43fc803509a213d427e8fd927723bba34fc69f0abe3f8479c8fc70a7608042a98fdf0672046c09a85591fba024c928469f806a133444591a30ffe13f4777869f1f9e3d347e984f526da3f627c6c5431f1a3f927a6c02d02de4bda34fc4fd1dde222c8d187ff105a48bc26b81350d3e3d347e980c120d93d3626b81351e9a01e234fc69f1e9b001c14a488b89ae3ce47e3803502de39349998fd7274602f4065820103e607e47f08fcb1f9204dc09c938f1f9e135444593a92916241e7f28f4d1fc5222e09a803502de393426a869127520a6c7f2885d1192222c2ba870f0c86241a9c7c32d271d4e8e79c8fc7023605b2999cf391f8e046c0ff816ca0db3ce47e38067026a00d4836832106460c7c7e78fd71fa207fc0489333102a0ce49cd8fdea0db3ce47e381350236009c016816f01da247c83680ef02263f7c7778fcb03e605b492891a300061ffc10a8078a71f00b4013816f01da3ce47e380351c9a08040f981f91fc23f2c7e493cb026e0c4c26a5377a54e3f3a999c8572666421a9b9c55f0ab23f842ed8fdca6db4f147f15357906a215c12e933187320a5283cc3ad0d423e9483c4ffb89ae01ea7dbcf8121963bba169c5230d9e0b4a453c027005a05bc077833901da155c7ef48a59ff61312359c54d221a3bbc27088a70d571a547f143138d561acc3b24135861204d44528fe500660c4c7db871105554c1e0b786531fc218fc32c8655254e0462980cfdf02223bbc271807e9f6f0c4c9538fd3061e4dca7d1cfdb05560ab434896311f9a3bbc7d18fe29f1b00d48fd48a5914a0c4a7b3c027005a04449804135862604d47f288a586224a7a287cfe1076b512c7ee427384e605c209ac3130612046c019850f0aae15842b1855d1fbe3f6c7f08fdd114a0aac1c88fbd026a3f1c2db896504e746944c5413580660c4c18488a505563934098813507760ed47eb8273260d229628785611fb615747ee84790ac63f842ab8fdf0626033408d8035003e009c0168e4d0d223f8c26f84c1114a20ccb5b944b0d5204e47e4450f805a0c24013816f01da0c4c01a801f00663934b5b850f0d520aac3978357088a3e347e946a98d525f32287c035005a009c00f96b706260c2408d803302de04d42cb81391f8e148c7e48fdd0a1e1a443588fdb132e3ecc9988fe0932f55147b384048a1f0aac39784452a925742189c309004e00b4019816f1f9e0c341898fd31fa23edc28792e905c1143e7e783131fa20c647eb83f91f6e0c6c7f2816f0a1e3f8441cc7bf132e165c320450f9f9e0c4c7e8831b1fca1b7c7ee86cf06323f5c1fc8fc91f6e009c81c8fdf019a)))) (q (q (ReplayFast.packedGroup 6 0x3ce47e38067065a3f5c0ff881b117a131447c884701d605bc1698fcb08a607fc85e8638898b04ec7e4807b1fb617642f989331fb90b4e00483271fa2024409a83211fa60eb479c8fc700ce0cb47eb81ff103622f41978fe501d60adc7f0813b1f9201ec7ed865909aa46447ee85d91265002616982b71fc20af409d8fc9027204dc79c8fc7026a046c0198e4d00123bbc0c88fcb03e613147f286a9076a0aac1c89250898b01ec8868fda801301ec7ed8f391f8e0b4c15b8fe1057a04ec7e48135023600cc262800903e607fc7e58fd70cb213547ee869f1fca01ec7ed82d3056e3f8415e80331fc63dd42378fa31fa51a7e2b18f4289ab156cb2e44c5856e3f8409d8fc9006a024c7ee845d8ab610b62f9851a8013019c928881b25660e44456800905561a4448c42d3856e3f8415e813b1f9201ec7ed8f391f8e019c09a8027005a05bc7ef93c90aaa3f2c07681f30caa18e42f98fdd012623e43fc93011fc50af6013802d02de03bc19c80ed0aaa3f7a15bc42d1f9e0adc1d6929e856f04ec7e482b707f23f4404882d2856f10b47e7807b1fb6009c016816f056e11740778339075a3f7c7e9926b06423f9435582bc88bb3f5c22e807b1fb6046c79c8fc7056e259441788ad105210b47e782010b6e04ec7e4813700ce04d4019927520ba00447e884c5064e1a441da82ab1fca0f043c587ad15ad117615b807b1fb6046c79c8fc712ca20bc456842d1f9e08042db8135056611747e984bf075a004493a42b7885a3f3c79c8fc7040201ec7ed85b7026a0e449538fd31faa0eb415b82af08ba3bbc7e6804100f2200c7a68a25115a1a44a89445d856e3f8c2718eee885b10b47e584d51fa601ec7ed86a71fca1a8479c8fc7026a3f5422e80f90d3d117610085b7034110b63538fe509aa3f4c03d8fdb1e723f1c08d845d06463f5c1cc842d2622259222ec07b1fb61a9c7f286a11e723f1c10085b702763f2409a802708ba0ce47ef8a3f1fba22ac49346a789aa3f4c79c8fc7040201ec7ed85b7026a046c19288a724aa0ed609d8fc9006a0ed234fc2bf1ddd189e35081a08a1f4c4421344d5875a117679c8fc7040201ec7ed85b702763f2409a803503421a847f282d3076b02440498fd11fba157436f81b10a450b4e79c8fc7026a080403d8fdb0b6e046c92a41a1a7aa409c262413b80f63f6c79c8fc700ce04d404781f902763f3c22e8fd305a60eb434881a11fc216dc2a5881b115a22920d0c45d05a604ec79c81992fba01ec7ed81a10a8a3f7479b86ba834313547f2850f1fae1efc016845d1fa61a7c013816f075a0ed40768f391f8e07e40478067026a046c409883303421764ba9450f88ba3f4c09d8fcf1e723f1c1cc850e88bb13547f2813b1f9e3ce47e381f9011e01ec7ed81350236009c016816f064a229c1da80ed022e3f7c29f8fd52f0249447f08391073242b47eb43b589aa3f9479c8fc703f2023c03d8fdb00ce04d429d855d0ac6155c40d8fdd1fc23f7c45683b485a713547f28f391f8e07e4047807b1fb6019c09a8fd3075a1c2440d88ad05a615742b185571fba3f847ef83b588f216dc7de84be85a73f4c1d68f391f8e07e409a808f00ce1c2440d88ef1026498c09d8fcf0d4e3f541cc8fd707221a7c26a8fe5033200d400f8027005a05bc22e8fe1076a3f44359813b1f9e097403d8fdb1e723f1c2db81f9026a00d43d586270bb2176c1698fdc876b01ec7ed8f391f8e05bc0cc84d51fca3f4c34f86a7072204ec7e783991fae3f5422e8fe10b6e00b401380ed075a07e409a808f00ce1c2440d88ef102620cc08d8035076a1eac31385d90bb63f7436f8522876b5e5c36f83b488bb00b401380ed006a007ca9a932308ba5adc41c84028e133ce47e3813b1f9e1a9c1cc8fd707223f4c34f84d51fca066403d8fdb006a007c013802d02de14ec2a5854501da3f847ee87bf2a6a1b7c359d6b71f111a9e7e9869f02763f3c03d8fdb1e723f1c013802d02de143c7eb86a70a7614fc4f080ed29163bbc48d8fca8d4f3f4c2878fd7075a13547f28f391f8e07e4047807b1fb604d408d816f24ea16dc7f085630f7e400431f86570e81143e34f83ad02763f3c287807b1fb63ce47e38027005a05bc29d853f01da3f7c088948b1dde571c7e5469f875a13547f2813b1f9e3ce47e381f900f63f6c09a811b006a05bc075833106563f5c7e8839926ae143c0d0854b0a8a14fc2ec8fe11fba3f7c29187290caa49f226ac13b1f9e3ce47e381f900f63f6c09a86a10a9a1a7c3598fd3075a13541cc86a71fad1ace34f80eb00f63f6c09d8fcf1e723f1c0fc811b02de0c7c1918fd11fae09741cc882b125213547f08855067220cc7ef8a8f03411a7e03d8fdb02763f3c3508f391f8e046c013802d02de1a7c077833901da3f7c2aa85511fc23ecc7ee469f80f63f6c2a6813b1f9e3ce47e381f9011e019c09a928f245e1a7c7e9907907063d54777469f9e723f1c09d8fcf1faa01ec7ed854d03f204d40478067251e48bc35082b92a863f3226ac07b1fb6153479c8fc703f204d4047813b1f9e1a8492942bd80f63f6c79c8fc70236009c016816f01de0ce40768fdf0aaa15447f093c71fb904ee03d8fdb1e723f1c08d8027005a00cc0b782bd027603bc19c83ad1fbe3f4c19092e524d64bfc15585511fca3f841c88fdd1fc61a549e3413b8332) (q (ReplayFast.packedGroup 6 0x3bbc0388fcf00de0af47e38eff1fad01ee03d8fe5013e3dbc777816f0d660a9c7e786b90d4e4bac0768fd103020c8c048924f1fae215c92187f900fe3dbc77784e91fb2455c9ad946f1fc10a9e359807b1fca027c7b78eef02de4b941538fdb055a3f3415e84c2854f14ec190809f001205bc48f855f0ab2132c2648fdf1fc23f7419c803b233e0a9c7d0433981263dbc7778321013e05bc48f8fdf09d60ce40328e4d1f263c6440192771fb2232449e8fcb0952169418981831f8e0804512929d062e3f5c1fa8fd08d671acc9bb44c39ede3bbc27180410a7600240b793cd00f23f743fc855b11463f8426191551fe63eb2359c07b1fca027c7b78eef02de0c6c35392eb01da3f440c0924f24861fe43598fdb0a9a1aaa359cf6f1dde43447b78eef00f2010c99b8fd88d4f0c6c04f8f6f1dde05bc075853b0d4e1aac7ed891f0abe15647ef8fe11fba13ac7a38f9f03fa080c12e8fc920da3f5a355c4e30fc11a9e7b782bd1ddd01ee04f8f6f1dde05bc03d83251fbe03b419c84eb0ac215747ed869f9fba4b3c45688031ede3d02291c039090212247ec8fdd09df13945cd44c586222052235c3f91fad10f629f84d9265510b60fb82011f523f2a0bfc3351fca158c7f0806b067214ec131826b1f9a3f44185817f246910ae7e983ad0ac215647f28fdd0856098c1358fcd290e3f42215c5591fba157c7f085611fca0eb400482ab084e4c9c1ddc4eb0775109e10082031f850eee0328093062214ecadf8a25292200ec240919e876b455c10a8fd92066010c78c8fdc86773f4c7ba8fd70676025cae8438387ae118a19dd0bb07220eb4004836f084e221c235927724ba3fdc1dd8fc6802f490c4518383002e5182169c565075a245c7f142bd81f23f2c0d0c1931fa9060677780f91f960eb47e983391fbe03bc075832506420c7c7f28fcf1fa21a5c927885d115a06047ed81a108e23f6433182b789fe16020c0ceef01f23f2c0c08fc7075a3f4c1908fcf06463f5c1cc83251fca1a5c18f8fd1249e490c3fc885923460ce47ef80bd02da001403e84d709d23fa47ec41a189c651820b8c16f00e2272c7e8880110de1fe44598065013e03b4972832f065a3f4c7f28fd7075a15249e993b1084a3be2060c1f7295101ee08b926a80273f2c77780c101960334009807100f63f3c7e98fd502e23f5c8568391247105c606080cb00e204eead28fce802704d40b78013064a4bfa09ac09f1fc501ee06080cb02de01c47e7891b2b8e07941c88fd700fe4c8c3ff8451109a08cc321807a80273f2c7778fd3002614ec0b780ed026a3f3c09d817108564f6429d816f0c7d05c6777801320ae3f8a09dcfcb1dde14ec0b780130f7e18fc0b793d8826b004c0b795c71fae4f6403dc7bf0a7618fa009c32f06623f3cae38fd68013393401a807b1fb604ec7e481370272002429d854d0a96151429f8fe51fc23f747ef85f30a461b6c3b287b90caa3bea004c13b1f923ce47e381350236009c016816f056e3f84169801300123f941da856301da05c47ef948b26163f2c4ad8fd282e3004c15b8fe100123f941da82bd05a63ce47e38135023605c47e581f324a905c600982b71fc20af403d8fdb03223e047778171115a200c03f417180f63f6c7c080091fca0adc7f082d30ac604ec7e48035131610b47ee400980260adc7f0802702763f240b88fd326163f7c03d8fdb00123f3c35082bd05a63ce47e38135034207cc7e581911f6d05c603d8fdb00123f3c35082b71fc2004c15e82d31e723f1c09a8027005a06840f98fcb03224f247778f6b1fbd004e16980091f9e01ec7ed8f391f8e04d421e8171098a3f9435080131fae0c8c1948fd31fa20cec9278fdf10ba22b4a578f331fba46247ec417181d60b4c0048fcf056e3f8403d8fdb1e723f1c08d80bd06720eb47ef8fd311160c9418f81711fca3f4441686a109dd131616980091f9e3ce47e3813502360cc41958fd71fa207fc1cc92f8887b0b4c0048fcf056e3f8409d8fc91e723f1c09a811b0be63f74049843d098a3f941988fd703fe4b62262c43d02763f2415b8fe10be63f742ec82d300123f3c03d8fdb1e723f1c09a86a1002652d47eb86d706523f4221ec0eb05a60adc7f08f391f8e046c05e8339075a3f7c7e9888b064a0c7c0b88fe51fa2209c45a84c485a700247e782b71fc201ec7ed816f05a60ce41d682bd1fbe3f4c075865511160c9418f86391fca3f4435090872b4e1312169c07b1fb63ce47e380091f9e0adc7f0813b1f92046c013802d05a607cc0ff816b1f963f5c0c886590d3e3bbc26a8fe51fba1a8423c843d27923f7c48c88a9234644cc7ea443d8cb2035c07593bb232210f40d4949c85a700247e782d31fae01ec7ed8faf00123f3c09d8fc9026a3dc483642d380f63f6c79c8fc700123f3c1cc82d31fca0ed47d781350012494c7e742d385a600247e7807b1fb604d4350925300f63f6c0048fcf0d421be415b8fe102763f2401a8027005a05bc0488093150a3f447ee855b0be6148c07697530dc21afa169c0091f9e0adc7f0813b1f9201ec7ed803502de03ac169809101263f447ee832b0be6148c7f286410dc21a8435f8a8485a700247e78f391f8e019c09a881510ae0b4c7f2832b24563f42169c07b1fb604d4350829a80130adc7f08009064e3f441978fe5012204d41908fd3075a) (ReplayFast.packedGroup 6 0x1fe445192ed0e7900367b78eef011e3f240498fdd001a000c79c8fc703fe005c077800908a64a8c95b81b50ff21ffc9da8885104a21347f0891d0466185c214407b9e723f1c7eb81ff002e03bc0698f6f1dde00241c8807b1f9e03740488093001a3f447ee826b026a3f6456281711f9905fe32c84d482e305b491b92b6826b0374006800307223ce47e381ff002e03bc7b78eef026a3f4c08b8fdf09ce52fc03c413581ba00341c88f391f8e07fc00b813529163f2c287816c826b0e4479c8fc7267a3dbc77787f92b3103761c88f391f8e07fc00b80ef1ede3bbc03288f90ff204d406e95991fb104d600b80ef1ede3bbc0328fdf2916045c7e593c11fa5037679c8fc703fe3dbc777801701de034c06880091c9a3f541d283af01ba3f340208215144903761318ff880f73ce47e38fd703fe005c0778f6f2b4a3bba00bc1711fb6060400b855f085a3f8200bc1711fb6060400b8fc703fe3f5c0bf816f03f23f2404b807304023f849b38906802f04d47ef81711fb6005c06e8fcf061a3dbc777800902de05e41c882730ff2490c14a829b000e1a4481993371fba01ec7ec4273826a3f7c0b88fdb1ede3bbc00b83ad2b3201fc7ec84d704bb12042664181826a3f7c0bf81711fb6005c06e8fcf061a3dbc77783ad03023f6402184e7144a3d24049869113e9060612e8fd1013205fc0b88fdb00e6005c06e8fcf061a3dbc77783ad00ca05bc2408181102a024c7ee855901da0cac7f282730d223d2426b919a84e703747e78a850d2e3f8a0c0c1711fb60604266818102e23f6c2ac8fdd01261344348829e84bb04d47ef817f02e23f6c00b80dd1f9e0c347b78eef075a0194048825d1ee252e440a869110ce49dcacc8fd909020604259953b1fba55447f241819ede3bbc09a8fdf24ee56647ec817109ea3f6a09ac17f02e23f6c039801701ba3f3c1868f6f1dde0eb4032816f0aa606047f1809f01da0cac7e88091026a20547b892770d224f1431d8fd8826b06040b88fdb00e6154c0b78fe3013e03b419881351fad060613981711fb6060434890be830306047ee8fe502e23f6c2a9816f00e609cc154829d28ee3f4436b80dd1f9e05fc00b830d0fcd0aa60c08fdd01260a7c00b80dd1f9e0c341d681811fba024c7b78eef00ca05fc0b88fdb0d2218ec8148fd8853f05fc00b80dd1f9e0c347b78eef075a0194914429d9fae154c0b7820303ea3f847e593590cba1fd431f427382e213e47ed418182e23f6c30f80dd294e05c48cd8fda82ff05c47ed807302de4d6c7f2817f1fc215042a38fdf1fba13e492c871d096505fe9ad8fe51e723f1c0b88fdb002e0eb47b791571fb205fc7ef84f900263d14a4a417f9ede3bbc06581711fb6005c06e8fcf0a7a139c7ee82d3206505c60bf80cb1e7205c20bfc0dd1f9e3ebc7b78eef002e0c341d686ab1fc505c60b88fdf002e03747e7830d1ede3bbc1d68fc71faa05fc34881811fca3f8c355854b1fc2064c009418182fe1a447b78eef002e03747e78fc702e23f7c18683ad02de432c2a6862703ca3dc42db8fd11fc219542aa863f28ee1fd20bfc01701ba3f3c1868f6f1dde0eb4032817f1fca1a842a68a85245105fe7e381711fbe005c06e8fcf061a3dbc777816f1fc6155c34c84e3150a291c930924d1fba3f84009865d02fe3f4492792430ff24f1415b8fd882ff44ac36f802b2dc905c600b80dd1f9e0c347b78eef075a138429f8faf0fc104d60ff887081bb005c19a8f6f1dde04d41978fe502fe3f7c06e8f3b1fb5037606e8135002e05fc7ef83271fa20eb47b78eef1fc613ac0c082a31f9a12cc0b840dd826a0cbc7f2801702fe3f7c2a183271fa202441968fd70612037403883ad1ede3bbc004816f09ae06047e682631f063f6c7f182731fc20ed434882a902f23f1c0ff829c84e73dbc77780650012080c1d888f9007623042914181808201e4400886f211d05fe09a83271fa20cbc7f28017075a3dbc7778fe31e7a3f34430908f0d9e1b5c4368fdd24ee40dc9e28fd882e3098c00b8f6f1dde04d41938fd1065e3f9418480eb01ba01c40048fdd0dae05c49e28fd900c200e424084871fb61bac2718695054635a209ac07102de05fc7ef92591fba04d40c08fda826b05fc7ef807102de154c09a418182fe3f7c038816f03023f842aa8135826a03b20c0c17f1fbe01c47f180171ede3bbc0b7809f01da155c7f28695062210b4930417f80e2005c19a8f6f1dde05bc7f1809f09d603b414f842b1fb611bc7f2817f0ac615741558fe11fba0e442138ff30b6e09cc4c58005115a200c0c0429f9ede3bbc7f18017075a00240b783211fb61ac42af85591fca3f847ee82a5053e05e415e83ba86431a447b78eef09d6005c1d6846f1fca157434f42bd84023f1a153c04300f5005e00b8fd2830313847c94017802e3f8a03dc4e71e31005e9bb8017013e05bc34b86991fca3f6c1929324802f3dbc777807b00de01c40398fc7057a3f3c7ed84e303020a9c50c83991fae3f5415c8fcd04ae010403c87f91146490c00b82971fca033485691551fc10a9e03d8f6f1dde01cc7ed84e300e23f3c15e8391054e3f3415c8fd483033dbc777807b00e63f6c27180711f9e01bc15e8a4d03020e443c683c305723f34153c29900820eda0c0cfd500f6060403980710d72038c0b790ad08be4b7422741819ede))) (q (ReplayFast.packedGroup 6 0x24c3ef416b85361d6c3ae826b0f120a640b1920312722254496887d22f624bc43a840d057a0a7c1ae86090eda1d443488add1bfe564468696032cea508c8de960b2eb203fc37f816b1f490b4e169816305361d6c3ae8789053231ac19cc6210b121034488920285a7058c3ad875d0f120a64135829b05a60c9c1438c0a864f480c3ae840d06431624b9c41638eb61d743c4829904d60a7c14d86911bb60c8463182d302c60a1c6014163a40624e444a892d22f610340b18389157e2aec1718c170d9e0f7468493552c065414bac854f0c460c4407f90e086431d74206829f0eda1e5c497892d10ea0c8420d83fd064e300cb3b8de4864f0b6c6f486ef1b010c8614f835d04d60a6c3b689492d261db443e839f22f6486c100859b036a012c08e934085a7105c9fe42cf8a321b8a135c7890eba1d6c14c82cf04d60a6c3ae9203081a0b4a14cc40d05310b4e6e4973b1bf50b3e6f2826b8eda485c3c4829b053e1bd413588cd059e0b4c6ed8f3509423602169c8cd059e0a6c3ae858524060b4c6058621081a2442169c585053e0a6c3ae8419057a0b4c3108dff0cd64f7c9d98c6a85a7480c49691d50b0a1db43ae921f0b7a0e54491866b122237fa167c7890eba1d6c169963517d21e243ae875b059d0b4e60182cf88320a62135c8e11b722fe420c82cf1b8236dc135841b084234041208ac884d7162420c87590eba47dc4a393b318b2243c3358dcd05b609aa167c75d0eb60a6215ec4bd05b61be41fe82b7883645fa154c2db21290a7e3c68ccb0f1a1bcc64f429daee6065a14cd40905325dc214dc7891c321e243798da085334cfcb65429782b247e214ac2190c7d09ce16d86e884d71ba420185070cd90856206882283431d843ac83be8303150410188f882e30cc4a4d416f825628ba09dc0ff098904d60de925a81bb04741cc87ea8197104c234407b80f6445417490e480f70bb417390de802f1e7c805401384225df2007c1012715003602d97b0800b00140078fcf001a3f5c187929e801b003c7e792a700260e440078fcf1ede3bbc0d08005019a005c0778fd302320c44185800d1fca3f447ed8fe322de457434886af1fba4ef4aa68f6880273ce47e38f6f1dde001400b80ef00263f4c185830f001a3f447eb8fdb1fc6138c03f83f90ff24c0c7e44013801e3f3c0028f391f8e005c0098fd1232e4aba009c0131fae003c7e78f391f8e3dbc777801701de0fe47e492e1257d004e00b81171fbe003c7e78f391f8e3dbc7778005019a032407792e100ee1fe4977933c801f3f5400283191fae0c6c7f2801701a640e47ef830d1fa63dbc77781a11f9603bc0078fcd256e200c4648fe309d6004c856927e802700147f18f6f1dde005c077800f1f9a4adc3fc924306323f5c06680d91c9a0e441d583a3053243543488f76801f001418682b91fa50036002830f1fae0c2c7e883111fca0c347e78f752305001600b80d3000a003481e948a801b00147b78013002e04640068fdd001e4cbc7ed400d9e723f1c7b785490a8e0032009c07b000a032c79c8fc7002e03bc06b8f6f1dde05bc08b91511fbe3f942a080131fc23f3c7ea90ad219d01ee00280cb1e723f1c00b80ef1ede3bbc1c8807b24723f3a03dc39101963ce47e3801701de3dbc7778f3d1f9a004c7ef948b022e3f2c0b8925d067651d4437801700263f7c08b8fd329163f2c49d846a8027003c7ed8f6f1dde15042a18fe11fca1ac41da400f9e723f1c00b8f6f0a7e15342a58fdf291600367f280131fc100261b4838c800b001409d87f910be3ce47e381f91f9200340048fcf1ec6003c7e983f91fa2423412c82ce800b00340048fcf1ec6003c7e98f391f8e005c0778f6f1dde0194925803b000a010c02092511fb23f341c8813480133dbc77780091f9a095c00b80ef001a03743fc9243052a217c03d8fd3059e3f4414b8f391f8e3d8c1fc957f03f23f22004c01701de01ec7e9800908a21ff406ec01701de3dbc77780770276000c06e400980f63f4c0068f391f8e005c7b78eef1ec603740fc820103e63f247f08fcb291604ec3fc924300123f6c7b58fe526460e44915906c8013005c79c8fc703e63f2ca4582011fc207e47e480d901a603447b78eef0012060410a92f71fb1085603084810072095414b8691266d060600b8f391f8e07cc7e5948b04023f847b78eef09ce455c7ec413b802e3ce47e381f31f96522c1008fe101de3dbc77793b900fe3f647c091571fb5037603d8fd31e723f1c00b80ef01b23dbc777806511f2205492595a10ff2215c003807f052e135c25c869109a63f6a03dc00d1ec6003e79c8fc7002e044c7e581f3022e3f7c07780d91ede3bbc03288f924961fe4021807f1fb213849c8400d9e723f1c00b80ef1ede3bbc7eb81ff02764a7c00b80ef1ede3bbc79c8fc71fae07fc09d807b1e723f1c7eb81ff1ede3bbc032801701de003447c87f9001e3f6406e803b00823f3409ac263002e035c06980d11ede3bbc00482ab0d2200e4bd884811fba3f6c9308fe281bb3ce47e38fd703fe3dbc7778065002e03bc006924a801f3dbc777804301b900367eb8f391f8e000c007800d1f9a03743fc924326623cf47e740dd802e03bc7b780771ddd003619a8f6f04ea0b1400b8fd700f600347e5948b022a3dbc77780911fa20044001833501de45bc7f184eb00f2) (q (ReplayFast.packedGroup 6 0x17cb754fbf85b6508420087570ec20dbc10c87a90f6e4fca7dec58f22ed3eee1fd876495ef1dcc3ba8a0886a70f9c1a944af895e3efc57b91629f6f358c3788bda895f41bc2578fb89f671be41d54c79888a0ec25cfc52912292e165c68b850c422e7a639c0972a7d31ae6398c7918d53ebe3ed873a9f5b381c3088e169bbf27940a28dde9f5302340498ff4891f17bc2ad848e9f47025c8c28f8d0a453e8670b8df11ba6513c716470f8a860c44387433d8a860cf27cfc40b07f935a63b98d68814f14f4294856f252e029a7cec5930b593e267c486389f1b1d942cbc5971f193e4e121860707113e362ca80389f1319043e787c29f07150c2ba4f8184e615749f94f77866a2a1a7bac083049a04627b8c57f0e7d3dbe4b397cf1e893dae17c938c9ed319f416c86e49ecf102c55e4f65882a53ea193c32708093d8e2ae980c89df040c2774f5d8132457a7acc08f25853d566978d77093e368a65bc0fb25a24f12648cc91199a12e465b4c7998f218846314f4fac8e38627a6c6110c1e353a7a4d17522fa580a52bd14f14ae4402375c0df0a2e17e42fd93670ebe1baa7a3c7c327561f127a2c03f01f201da7a1c54b1e7b137479e4f4181220c2c40a4f3da6c6010cafb49558f9a255279dc75d0ec21ada78ecf1d1b4e3ce637b8c189e3b1bd478e4f378dea1bcc1e74f338eee18443d94d958de6365278cd4d929c53c5e5a586f316993c163e288f71df318348ff4eef8dde31323f9c6c70fe65aba726c55d0a3538ceb0c85de9c63115c94a92929c5700d4011816499cb33943638d0e9c431bb4b174e1f85060a2401c4e11a3723c120dfc1bf107e20ec8e791d9240934fe3768d3e9c1f1bb46d94e0d96f259946be4dff98ea2d1c1148c329bfb1be42e74df7aa5620fa18ac319062a43c26efd4d906fd3736b328ba69b8304cc8c54db98b1218842dd4d8dac0e38326b4c7750ede32fa6aecd8b0de637ca6abc6ed1ab905766f18e1082a305440ae8038875307c41d44871822a21c24fdc1f113f5354610c90009a8b0c649984d298ef25a9a257c4df095d342604892fc80ff03ec03f4a338a8628ca682c4132b112f3e3af8bce96372c6c3fa4d018a8a564a517c4f9145d334e292911e8a931f6c2a44aaf8a7e2aba1d8c7cd07610e3e1f0838e84d309a45814c0d81b65192605c03d2191259e0db8966939701c44e5498787a6261a012c03100492bc63c88af098071804a0644d5838e1352600c08d1fd92fe608590aa867b03fc19e4bdf80da334a5ebc55b2f8116d63b885b4979f1654bdc4b5f82b256ea58dd5672e3904a600f8128804b00740124af18ede38c255dc7cd2dc12a3e31a96a4948f120424585ac945f154c4114a199a8a355c30b8d5093eb1b8c374856122b1278608390aa92cb041c7a7429b8be60a6a4a4c05d24010ea607983a8926707e4844423b8476118a42bc82910ae3e749d740a385ce028a494c05b124f120c256491f86561b7c9f7491d89b63c5a48dc75b2181206610187ad10312466ac6913c922f05840a99024920f180cc0548ef8c2e55d2433c60110cd22f630b967328a247fa455c7630eb659642f891b2869b1f44203834c90575fe44158a10914f180cb2f48a58e324422319c6332729228604280ad0231222e20c943a910f08a452248858b0e538c2ef813d2e1521c62ab817090db1da41e64867827e5032430c4110fb64faa42ec32d22de0ff242cc6ed179d0fc60fb83f090ab34140a28b5e90731c8c9e1482d881a5ba2415c55708224a0c918811502e1208e33192a0903b0a3c19a82c2865b0cb4155480b8422113a3fec6ed17bd1fb6892819686a7092c1a947eb8a7e15c23f3c049094a228405247438cce1d0ca7786e4885b01ac21640cba39a1f6c06547e1a4e21ba23dcc50109510d4e1a9846c8e1314fc80a46d783e608ba35fc2190f7e1afc36b81ab0dff158c32046d7881a07a235fc6030c0e422a2e7c7d30b9d1ace360877124e51abe9d284cc8d57041c05b46a7a2461e5a34fc3df2f6519e62a8851a8cdb151ca41463b83d2015c0f341eb80ba01640f5462781262c6a311c36715e219e230fc6f30dde38aa2a4c41125cd148e09581b28a1f015cb2644d58256081c0d944c580ae02ca261c4c3098a17346da44c58dde130c2e68e3289875ab43008e0f1b66181470f85cb1ada37dc2b491c50d8e38aa25ec6f70de63032243c6e90aba54ca23ecde31c4111be69486f717ad11ae31681a488cf1a542dd442d9e2e15343f6442b809203cc0dc880b033910a631b82190fe9109e16d9754882f489c98e43cd8fb2510a1ddc6f30dda364a1dbce092c1238121dac2892c090ec638987c2875f1644bec43ad8f9a0d0caaa43abacea479cb0143a582ee0dbcaf043a38e2e4d821cfc40f28550e2e1b383cd02b60e2a1c6cddd0dea30021c4c41903cd0cee15286b88673105414391c0864f57041fe42d38136156ca4b407b80f6406480182e520210af66ef86171bf90a7e3d384668537084cb82416b87c2474a0b1c75b0eba0a6c0b1816b06721e2414c86f71b1905ae0b1875b0eba1e2414c829b05a605ac1938c0a84d70c84901416b853e0d740b1875d081a09ac2cd829b036a1db4901892f125a21d4470887d23aa0e840b585890c424f7c2de921f0b7605a420d847d06f60df41ff825b0096052c0cc881d0bca) (ReplayFast.packedGroup 6 0xa6c37141e58cf62be2072c01924da502416b859681c311c4252401992c20062069c60d0aca470a05ecf511f2e19147ca40738b0a2112038c601285901be20d8f3280db10345374027824a009a027c53f097d00a62ec851a804f17640ce401b83ce4d1c0f1401980360f5c00d81e50032009c1f68a64804f006c00c802703ca00644ff81e514b600a437a89a30696013c3768a62809f2a1c435402983ca28ac039807100da1b0452f95670d7229ac37c83ab04ea09e4162834b1345009e1f089ce8033006c1f0802700de00a415c83ed04ea4ca400c95670b962a9455589d915521b0443540278b96009c1a5804e804f00a4013404f80e201b416240298036064c00d83e1005201bc2e8804f0032063c07080bd0eea1e5c4978875119a305c038834b271a09d4b3a89e913ba58d44e940bd8052174400d83e1009e0064069818f01c22c9437880bd138103863e680e501c21c4cab487c0817b0d2c4aa8b250dda2c42031c0bd00f100a60378a2b01a600a403185d104be0e4a031c06f0eea00a41298a2b00c6105c4c7402984a601bc3bf856b0052018e51581e500c617448ba8393125e24dc49c82292a8220f447b889508ae116c9f2864f083e10742a095be805315ac00d83e101a600a22b5c25312ed105e03980710d72559c37c8f491331094e2e8839300de094c51585d504be45d4496917b082e25fc4c796732ace266220bca2b22ea24e444a893711ee08a437791ff2a0a523c306841b082e559c4448b18882f01cc0388b2d14962c8212fc993163a2b3cab388bd1661094e2e8839300de006c3bf83e107da094c4c9802993e205140144253945645d449788cd0c86013c00c87cd04a608a44a74253aa821d3ca4740e388362222069c3ed003501be2e88953003628ac031839300de28242ea85cb031e286c50291790ee61614069892f125a24dc46691d511ee46ec02680e3149e16ec2de91ff0c8e52c4111847102da209c417881f0fc622b40a4835f299610f2071c3930c1e2834071916512d5038e00d966507c22722069ca090036483c469893722f20fb450d406f8326006a013c9af0dea2a9200dc0271456034c129839300362a643b99179126e23dc037897b045223648ff406f953245e4497887500de01b40718197027a055c4ec801923ca44e450240e3843a062c07197b313b1038e54c917912722254038806d06f2116c02783350ad62814bb696928037172c00d40d3804e006c07185cb1555009e00d85d101c6034c12f89f112e2038c1c98a2b01a6097c4f8802700de01b48c695ab032e115c567813d2a2d009e3b5807100de106c1de8a1b08422cc4bd98409216204f40ab819913262b3c01383932c3652ca013c0e1004e105a069c0d30726094e2e8801a81a728ac12f806f00da034c10e8229032e094c09e922481a701bc03880d3077a106c321825f145621dc99a955b0eda2364aa04877a80a2772069c64304be034c43b89dd15ee293c46c897182ae5eca46cca2b00e601c4037806d231a41cc86290b51ea256a4952487781a628ac12f821d0452094e037806d13ba25fc0ab819681a701bc03691790b0a24bc466859f027a55e42c29179125e23342cf91bb009a04f449b88f70c86097c07080d300de01b4527864f12e256643fd881f032e094c0da93870292047408f8fe7039241a212fc01b01c628ac037806d06f2236409e85d10726013c0cb821d0032294430688770ad62bdc3cb8939112a097c22b456b80e201bc03683bd0786106c1ad856a90ef006c2e88379003244e451580e3003623642e8806d00de04f41c98197043a294430683790032013c0388a1b06ba081420d856b8ad621da528c07100de01b432488f311f621d444a845708b6106c19a83bd149e286cbb69674949f2bdcaa04a3b83ee08ba4b8c07300de01b479185b71f21236600d80e32be600a2015c65922c900a61bc8acf0ba2006490788d510f644e48f28a1a8037038c00d90070052057c527960f200e04f40f2922514a100a600d9007027a038cb0789cf005257cc52740299456006c071960f0b8e0e4c80381e500e601bc0ac897114a208a425d90730b6e431200dc06f00e2006c1de841b043a28ac071802a8037006c527821d01c6583c0f28a2b13fe07948ba88d9125e273c46697b32e42294200dc21d00361254071960f03ca28ec4ff85c722ea0e4c5288029126e163c47b96ff14a528ee00d849500e201bc48d85c7005303840698a3a803728ac071801b005208740378071077a106c015d60f03ca50145284029ac1e401c0148a4f0b8e16ac0ac8393218608a44b84029827a00a4af989ce80530794aad878b14a22ad4535401b83ca038cb0789ff0eea28ac07080d30056006c0148797125a24dc8bd88f71f9608740c58fcd0b8e0e4c1298a512ce65bfc7e48a6b14a6163c25d860d11125d227e6c0e32c1e07944ff87750f2e24bc4668a4f237629427e5c0e32c1e07944ff87750f2e24bc43a9007027a47944e78fcb02be293a7e5d007027a038cb0781e513fe1dd4ace48d98eea1e5c497887500e201b41ae837b11b24a927e4c0e32c1e07944ff8a2b00de01b420d9579291d28ee14b825281c755cc2ea80e301c246fc2278a2b237e01cc03881e513fe29ac21087d314761e6c3c2910514bd28ee038806f210928ae51d86f314553f1e16f84029f87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c0ba8725034210e421b8355166a020c04080ed1e461a4a0d0c1a10f2240aa392c3d7054a1e3404f92f128620ef479d856102ee1c7407686a79e5e020c59a44c987ae0a943c68175013e3fb20d0c1a11fcd11961528b35058e0cd413a8ff683435cac152878d013e0f5c044817529ea2cd4163834b06ae09d454c872b0992106c392833507ae0a9423286a7185a30c40d08c368d4f0cd422a888f1122233449886870d4d11967fb859b054a57ccaf5885516ae068423247258f1a0dbc20683a5182e1c9452f44c987ae0a943c6809f28620ef42648fe89fcf5cac152878d013e0f5c04481751fce1a4426b86c91212200c4819243054a027c1eb808929ea2cd4163833506ae09d4395901b204a320463a81a118c9409604483d72e56135c152878d0d220e447fb841b21a64bc47b6935f1551406e68a8d0b0342347a395c72b25ba1fd4808c21901d93fb63b5836707163c8c7f650038b121e3480186210ec2404280cd3f922c940568bc892f119a405255ac687156906862c286170f1a068280ac68723750686808876103420f0c20d816724ad40463b7878d2f8e1adc25a86f90b764a347e0424d849a05c2805c6210ee645ec8ea8fc10d2a36e2803c67b0dc5188e3c682a507ae05d43b5838b0c45400e3108589077e0f0c20d816724f105d61b98174a00311140364ffb8836584a7fcc7692d0246727fbd17308a93fd6b918bcc9fe70dbc03698131c0606649f08dec82534684145833908121dac1b7809f0f1a0a941e18129070e3c8c9d297c68e571324395833a9fdb5f1c9d297d89fd305dc076438b85160e2a7f3ca99058d3f9630b87f69fc708a47f0c61709753f7e6e78c7b2cca2e827eec40b2fe93f660f38d672ce635227cec1992e21358e1ae90b29a8f04f48fc47fd87ce1ff25f0d1e52c5d2f7637c8275075500ae015912697b31c44a134b65943218443108d46966f1bb46b649c18dda325240fc605234d1ff63ee94f28e4b1c94a9b855927850f1e1b782170426265c1e341e7aab2079a129c713076222243ae875904a60ffa0f3c1e7080e3f7212fc3e71055079e0f38d651fba1bd42058be083cf3e743e681e7042a3f7420589c10dea1ff459b85c717b2097c40f8bdc84bf08a438987cd0d821dc4b3394bd126e24e419a88f7112a1cfc8f685650836097a4e0cfdd08161f340f3821516ca2f6c3788d630b8e356411489c10c1a3f627eec1e710da3f745958a0512f53f760f3886d1a5a1bdc3778bdb140a358a7edc60d09753f666ac84bb1a9127fe3e689fe9faf1c4c39c4fd5881221b246fc8df0bc53f4e16d84588f931e2439187c89fa3091411b91911eba06ac7bf4fcf9f9e3f44294852520353f4689a853320393f3e80f91450a5a44da7e6c30b21e10ebe3af83ae9f970844b5f4fc987d23d427dfc4072af93ede12880ec8c5f4b74318862e816f042405b41e783ce589c69d4fa38dda33aa7cecce70de6337a0f3d55903cd006600c8f9c9ebb00647ae4c73803231ca7c8c0191f453e3600c8f8c8b2f00642cb4949803225227a3c0191e8d387e00c8e1e82a300640a846eb80321baa4fac01913e93d4600c93e2922f006448b4871803221c2415c01910553cbe00c92f48fc300643f042d380320b4a791c0192049188e00c86228197006406543a380320e8a6f5c01924b1003600c800c958b00645624171803205c26a0c0191e5d34ce00c96f09a630064bd045c5803217125ccc01925812cc600c912a965b0064b644b2580325f92590c0192fd528fe00c8a3e963b00645cc4b198032501a588c01927552b7e00c8ade95f30064b004af780325da2571c0191bd52b3e00c936a8c5f0064317436b80320daa555c0192ec92aa600c9792954b0064b9f4a9980325cb2543c0192d6d29fe00c96bc94df0064a854a6b80324baa532c0192931298e00c947694bf006453f4a5b80324fb2529c01925d1294600c93d0949f00649e44a4b80324d9a515c01926d1286e00c930a941b006497f40ed803203b201cc0190071164e00c8592941334cc6b249ff8e260b6c4ff4a058e261f349f982db0ec21d649c091ad05361f020f3c1e70bad22163e6878b088a592c03696d30f85079e2e9888503cd27fe0f287c0910b1f344bd8b2b0e260f8c16d93f303ca1d643e041e783ce26bc69686f713e22f6a0f3c0191aca29742068607048635244ff8c412be645e409e892f22ca079cbc488cd11c2354c0d18751280222124ffc7cd0c9527c61b483e1288d27a625f93f293bb5bfc47a89d98ee64f6a4e9c5850efa19a442249cf92f625aa4e4c7130f9a22243e0875b0eb217dc1fc895093831c4c3e688890f82106c3c5948f192525ee379897a935f35946a49067244925ae4b58d2c8c971dac90643e38e2618ac1c9864b11121d6c4a883f907c5268e34686872bdd26667db87fd8dea1ff24c9c41b0c1a22224c7c0190f9a4e5c9ec95f892ff04240f441e5a70207944a8497b8dda34c24b0c95512c21ce24bbc0190e261f3439c895529a24d3437193690eb20ec24b5c6ef1ac5258600c878b2a5e4da43e0495380665c0a4a7c40b1f7d236616d954f04e521de6a0974f1ac9207e3fa83ef21291b6e00c859715c600e2325c5ff0c561d7c3ac85f50db60e4a2b5c40d285112fe00c9270882f053c1c343938c56519a1c3c019070d097e325888884a7) (ReplayFast.packedGroup 6 0x22546a995f3027a119a47ac42511e21b1469d8791135e0ce446bc8d717b523c609484251ac2373c6f69179125e2334b718da291af1bdc696474f9a321b14673442582521b043638d3d202a352a050c425014217043c587cd088a592c1e388848b7b1bbc6d14425814216f421285c10c9b595c70a44258b7a02842e0874f014216f421285c10f161f3446b864d1bdd235e3c587cd0c9a43b22e0c7cd013e1702326d179126e24e447b8895084510967f685bd014204a468c86c503ce1094326474fac522e8a326d63b1a35170638989608b7b028436381e7084a1b04094858d8de61bb46d544258f161f3404f8713076230f439c4423a3fe1d3c8f6416d8aaa1ce2050cb6702da2dfc36280a11ab105b65b3816d16fe1b146b380a18b9602820e2c34b12b105b605085bd02da2dfc3628b67038a185c3b8839122f2584c7f2892d0c9a106c21184250e061a548ea900b00da235c2e08ae10b1a49422dec0a102da2dfc5b383910d8a071430b877122f2584c7f2892d126e193421184250e061a548ea88f711ae17048ff858d131a49420e2c5cb1a9105b60508b7f0d8a2d9c7f685cb19cd02865b380a11bca2dfc3628d591fda345470c8771013e0f5c04494f506de05b4206917904d624b449c8dfb22f62254036841b08861ec422a8bcf2cf505b65b380a11b9237945cb958118ea0ce40b3cc11017b1bdc6cc40a196ce2dfc3b886c51fda0e441eb80bd1ace347c6ea8df301121614050933519021e5caf9892d127204f40a391d5112a119c31b8e090c1e4f8432685bd257e3e5a050cb671be63fb468f83d7174e08a4ac08c812f660ce44ec813d107e02840e240bd96ce2dfc6ad80bd1b76059c8bc9613125a106c8058c6682cf185c6038b7c817b0dbc1eb8b7f0ee21b145b3816d266a02f46208c650112059c20d981300da06649f08c6c817b10341b783d70ee257cc3cb813d028e24dc49c88f7112a119c31b96151fd2487c3fb91c32e6a354c570821d0446108c38185651286022405e4467a03201b20b6c3d716fe1dc45b38fed072233a46cd861708ce2d1c6ff91ff28aa23cc47a88f1084a233446d917b02d9366e5b38c65067235546024ce9acca33a45c34d5b86de0f5c3b886c51fda339c6818d0b0112119c619966516ba059c20d981300da06649f08d0e88cf161430b87712f6604f44ec920f128e232c69491d508cd059e30b858524f2513ca29813d02ce55e26aac6f71b0533a630b8585204a3f92633c06d1b852dfe5b381291c4e384c7f68ded0c2e34648bc9613126e106c47b8ff323fe2e825b3cb670d8204a45bf8df5202a319a2fec5970bf92dfe0948b670d822dfc67486c11bce45e449788cd2c6a366a674c5cb1b952dfe5b38b7f0b961b040948b89081a0dbc36091792c262ad420d806d064237125c4c6f31b092dfe5b38ce90b961b040948b890c2e2ad45bf8c07845212ea5c4c6c102522e246de9665180d33a67f681290d821bcc67c4c678b96375a603cc6706721bd46034b6782521b043638d6b06de04a436086c71ab63fb46749203126e23dc81387a11a96185cb0991ff08362d9cb9e83211aa9409e901893711ee04a436086c71ab63fb46748d4b0c2e47fc5b38215202a34f2812c69511ad406e16d841b1f3d400e2ff87a89ff3027c7fbca530e813fd628181969fdb101c217972e9fd358543244fe78d8a389a7d1cf4f1bf50ede7a783b699cb027cbfc86f90e3a45fc076841b047a2b22671c75f0be902865d38c1b014236a263bc0d52df530fe3888738987b11342258bce986f1da42c7876498631da42c98d30985b03e49de4bcf8aee15f407648a18c3e2cd20b6c16d1a5116ee57c80ed14a622820b6d20f0b0a46eca5885bb0b7a05b48d2891c9703187c6d44b359c1a314a554cdb71f81293616b82fe90b3110422180ec90ab345495e8d0e8e4b28ac39c46a78c7e084c2fd46938af203b2316cce10d8e340a264c76f0c22470a232c79f0e750de62bf8740856f0184b684129949a1a4c0948aa9056e2cd42bc8b3c856f29341bc8aa90992068415b872486f31a4c554846510b2293442a837902520a941eb900319ca17fc5e7862d0d722cd48cd855f0be918b638d872507ae1e341528ae5013e17fc5e795710c5a1a9c5254b578d8e2cda59ac2a50f1a5fc2232c2a507ae1c9420d8465030a5a62554ca4d0d2617440944a998dda2e02349c3d106aa2cd484b8053054a1e3404f81750e4a261c0418f23086e1a4c0764a4d854a1e3404f871925ba1fd4226844b0d6e1ae433b855f099a5c640764a47987e1b1c63a43c3987a1b1c63241a198861b1c640412983420f0c3c682a515ca04a463b43c383420f0c3c682a515ca04a4b1786ed18c90ade37c82b687870f0c0d08a470f1a0a9457281291c41291e6408129879604a242ccd0b0d8e338a1e1c2a5240624b48ea917b0ede584c694861708361be479d83c30d711cae6a186c71ba90f0e25a943502ce17020d0c78d054a2b941e1872b03421b1c7d141a187ae0a943c6817503422b9404f8d030ed20ebc7fa834b058658cc70f485599da1b1c68f472b87ae1e341528ae501122cd41a588591fe910e62c78ff8878710e4392841b07ae1e443c682a515ca027c23285d7031a061404083c31e76293455486f9148e45fc26144398e4a106c1eb808908c90686152878d013e)) (q (ReplayFast.packedGroup 6 0x17f60508905013e1fdc306813f114206bc2fe48a1814235a43cb892d22f6058c554868717b50a0610d8019182e102c04f834b084a0b540769637011205ac39e8465114209d4050809f0502241641586871701228633b84c70d6a0f543ad933f09fe5eb2140c2750816147470f8905035a106c90f8c6b1b6e09f6b4995eb1e2d086e00c8c1704be102c348809f0696109416a80ed2c6e02240b584d729f20b14183828f0166016c011803b0a3a09f437c86b10a0a061c0c987310436228212dc61f0d1236a210dc0a11ad21e5c496887d22f624bc41e840b060e0274171917f0fee106c306821b033206bc3058aa918d6502c12d95d716123a2c71e90b71d3109f634880a11ad21e5c497892d22f621f44508c1708160d2c23289050e7a0b1414780192c6e0b8c26b825b04fa0a02482c1af158617e43b1933e850343ac8718f5f062226a213ec4d701421a1c3648163120624244518803123a01f427c8f6084b7028434486c9120a2144140827d06be096c491858315862b54bab8d0295ab46f4563cf172cca32b2561c1af0bf51636360858c9383008414197f6835b102c01a801f165a29fc16a81ad01d920ae41589c0948f1f3404f8a5316321cea4e5d63d1ba121c605087750ee232bc5a796651851159e3b88566857b0af430895c890ab161ca72480b8142202a40cc0a119ae1b0466c480b999a1b0466546a986aa0b2c1648b07065e3eba316c09f0d721cf41518bce8b83153c40c45bd86d210248d08593101646da2c9c369081246849f783fc8acf1dcc3ba8cba803300644e744258b820bfa20fc14529b5006636286c7003216f21e1c49b1ea90b5e0838302803300644e74173a2ea24e444a893711ee1dd48f68229083a107c952864f0ada159c92f40198c5a1da460b801902bf18140a8c7d92815006660b8019050e0064316815f0011006621286c7182e34ec31680a11ad21e5c497892d126e21d48bd88f7003209d40b995d7027a054437c81a11f82058c3068866834359d466b4163a2fe3f0442a8421158d0546141809f0512164c1a587690142119439e85650b5a13cc1ea86b902a24b2415782b1006a5be40bc8197043a21c4327816282e702846138c330342291cb3983c282a30d2c2328283013e0a242c98151095a16b200cc6c7182e34ec05084251ad21e5c496887d22f6102c1a5862d013e0bfc18382d505ae006438d81730046164456187410f3e272c35480ad01da068c95c46a98df21da482c80b3058a31dc14786a910ce0d6c5c08fc110aa46f4563d6151995272e16a809f05960b0c63390591396056457c81a307112b0e398810b2f2905ce3b4809f259a05445618593150e00e40b986a901da020c1624ac380b602ac028858109873bc47d58fa709ca3ed200cc34b08160bfc16b8307014234ec6b484650e7a159408580190cee164426182cb158e0a5c9a4979112524ae435a979d15852b1e5fc95948987042c2b284c3052e05649a497911252064435a979d07122b0e0b18199238658546f993e11c11130e5fc818d0b59006604f934f02a20f542618ae317f20062261c40b015e016cb7c85ad1f7a50f21b6c36d1f2a138c89e445f8216471a212cc17084a2844bfc871b0fb618b469d876928164a84564845f098505ce0d68172956b028404f8b1b0e76335c37c8aa58ede1ec24e0cc5f2d2632ca415cd690f2e24bc46691bb197e2dfcb49858518d11cae0a294de8c5b34ec316466b88162c7c17f83030eae39dc8e3462d814235a460b866b0c5a359c6a48c930e56339c67287968e57027cbfc8a11084a1be438e845f1fca2b246ac823d164118b63358c170142097c4158cad0e5636ec316834b08423d24b0986f929263722415caa5182e19ac12f882b05c602846b4834b0f2e24bc4968937119a45ec4e095d32dc633dc7a493550df21cec3ec8e1515e62bbc5ab49c19a162b0c5638d2d1bdd20ae0508cb922f224bc46696e3194119ae3638c17014219ac4e0882b0e5634dc670834b08423d24b0986f9292634e2415c6c7166e2ad43638d4c8cd71b1c60b8c971a7e1b1c4158d4f1ada2b542c2866b27be310a64bc6c7014220ac64b4d3dadc6313269dc09f163534b67a4935516af1c045ab4ce5925a24e48bd88951e921be4bac8fd9066a524c6ac4b57a2ea24e444a8f490a9e582cbac81f724dd20ae901893711ee1b1c04f97f9142220ac38d856508be2b2410e81150c9e33946ab4aa596ae2e0212fc09f04bd0f7e20783df08662b3c1258aa499d32f3c3a04c63aa320b1262ccc63241e3162633c34901060b2a61ec05900ba07b2390caf903d9112e22587212ff5306e04483d70595301e170831f2a210ef68d7873882ef05dc22183bc97670dec62386f717652f6e5bf85870b0a31843a685870b0a377c5c14b7fa44616725b3d2030fee24bca178db6935f26bc62949d98f22175a4d7c6ef2c5d21c6b7c92108b83471c181445f8fb6106c22f82cd22fd10969d0809f02535fe4508887110c1028605084250b8204a4b1b8c16889b1e2c22686310f8904a621285c10252079c36386c50b7b16f471149618c0a507a212c4250b8e028247acc1b0dee36a2478cb710dee2cfa3a7cbfb0dee35d2325cbcd0dee33da212c0a10ba202843ec842511e21b146b38d3b1a9223d4303864b0d8a04a47f6874f188245e449689392016) (q (ReplayFast.packedGroup 6 0x9d460b86ef23ca04f41ae8775165259a4b2b8d830b0a03943f48d8f0daa45b20b9c5c70a2659242e586270dda1bc4b3c8999137a30444dd81728c4f172c289964905c6189a316d3e502e5189e37786ed139e595cb148a7d150205ca289d6490026144c60b458d824e04ea289c513092a171c3ba8795125a45ec37686ef0b1a595a311c3e11ec9143e28783068bfb00dc1a58e1f081629322dfcd030b771bcc67745938dda46522c6d6731b5114862c287750a41162e3e6873e8ad7079c6a145218cde56d425c86a5072e16fa289c6ed21d912563e693a686031814a0541ad86d20c02016c02d03590f1e22183c6890f1f647b8448582063e0a226c7791b71028e07880a284630404118443181f21c2220bc6030ad50f7e20588d8876f079c6b343b58f9e11321d9c08f1f510eb61d98dc0824f049c2c5439f890e1b9206ec06901b90e3e9df8ade871701ac3134387824a3ab21b5c0951a650d9e2719048868f03fc835400f83ee003a118c1f70461057e3b4815e82eb126cb718f351bb9056e4f8817507c20d9c20792f302b60d54bae9283068e00dc1b497b307be10c4290871b09aa119439e85970a26293c2fa436787c24bcc1b483012f664ecc1b385bd06860a8cbe543678cee008c01a803706d21dac3c493a506d505d61e591a125e610241e59209050a0d9c3c682a502ea0e2c99a876b0c463c8c7c8852086ff11242238a5e86d710241b491a1236e4bcc3b587891f1a1ad40d9872d0892164a1a3c3e106d60d1a072c60322ca15ac10e80af0c921834072435380ea0b1a14ec41307ce090414e43518482104cbe98197016a517c1a9879f2db10d1e58e8033070d0cce0d5943c85f70beca2d430187c2102420b97b282b70a2c0ad839e856f161434041c183320702140c411068e1ff212fccad184e096eb328b4c843728ac3e0416388a646a200cc2110f6d004e00c85cb182e058c1c78012834358547d14013982e058c00c809f0026035c06a80d90afa16ea009cc1702c605ac00c963706961064050809f002628443a0873d0f9a1be40d0825b04ea097c05096c704361e5a12fc41901ca06ac2b19323260a100210dc92d22f6086c12f962f2bc63d2461986c11869097e496917b2432086e050881910164af466286c11985068660b834b00261cf438d97df0e821f343cf8163013e03b40d186f90832006410d962f0342578c8bf841b0501086e04f80ed0346106412f821a8503106420082f92d99097e05082751ad2027c57c95bd0711086e00c81a1a57253e20b7c7750ee23342009cc170032058c009857702de180c1a5816b2c6e027c07281a1148e18fa0d0c21904bd05be00c8c172c6e004c05085670f2e24bc43a816308320d2c12d82750aee159404f821b148e05bc20d81a12386487cb89880a834302842b38797125e21d4635858d034245fcb0a83b682df10641a5857701da0b5418181ad08020ff40bc816f03a607243ab87a90e620ccc1578ff4843702842b38797125e233443a8019182e058c20c834b04b609d42b2963703460a043e6975108920d6c3ae84010f8a086c306919303c6470c09e837f18b10a060b181a301ce02842b38797125e233443a8019182e10641a5825b04ea15dc2b296370e5e119412f820b1f9607a409e821b163e0d6c1bf8c6b2386316212fc1a308320284200821b046a07a212dd38d22de0bfa009c0190aee305c0b180130696027c076871d05460b543168f3b271a131c8d681a71c3d004e0508c171a7635a400c816302d60d2c20c81a304be106c10c820b027e0a0413a825b163e0be400981e9027a119437c917f2bae26ba12dc09f0ec61d8454384c704b50a0612f81630836068c00c8503182e0d2c00c80a1271a0a3c69d8d6905961e5c497892d119a45ec43e82810df21cc48bf89af2d9e2ad46598cbf2c6a32a2140cc1702c60d2c20c84652571097e0b181a30032305c2bb816b0832604c53f87630eae1d743b084c70d6a1cc4483851f04b713fc249416b883202bc1da4163982e27c40b580d9182e00642be80d51ff21f341a8932901ae1cf43978a11268618fc050825f010e1be4227879f027e0a040b1827505f2046415b849504b620aa15bc73d0a0a064c26391fb0591096e25884850bea22820b1c16b01b2305c00c857d01aa3fe43e683512652035c39e872f268618fc050825f010e1e7c9c681630d62141424a825b10550a067cf84010ec60ddc88541639ad24ca439e86f914224e3435885050f2e12542588485125a17d48bd8b671552058c2c383ba84bf02ac1da421ba2de3daa0b5cc170032086c2bb8a11157603ac050834b2c6e5c1c3a0873d138202243cf86f90e36158c2b0855d055605ac282938d092a0adc258848504ea17d4450882a8437305c04f821b148e097c59293e71591097e0508c17013e086c58d82810696105412f8f268503305c1a5801904361f343a08565075a027c58d963701420a0413a938d22de0c04155428190e21e5c49b88f701421634326864f1bfe5a4c563425fa2de0a1c631421b8032305cb1b825f0696028404f808902d6102c4e0842505aa03b410d872f05561cf49c6856504ea0a2405096c70bfa0a0440c96930b1a3202140c58d0c9a3f7c8e186fb0c2e37ba10dc09f182e0d2c205842505aa03b44e080192c6e02240b5825f043609d414482810df2) (ReplayFast.packedGroup 6 0x26a40a78919070a04f449a8af108124cd405c828b050a0a8415682b1059e1ff43ec87310e2a1be497980a10316046442c83a31dee1b223fec14f25e612fc0d693350ed61ea43a08819292a12a42cb85bd0c15165e2cb87fc90334bcc99a85d1179e182c2218ef6859f0a2c14280a1059e20624d4c3cb2f652666156873a8d9325c480681a10dea1b224b8cf2911e91f8601c85190fc10b3e3588099097e0b3c01c493588120f2c5d444478dea2ce2204c79107ba1dac36a80e50e261f3439c84091fd6111a48cc3cb23411c1ea7087068f1f17748b585678b0e36ea1e5c5671faa0f741e580e50f22111a2b3c3dd079603943c886d5088e4bcc1f1862f121a002409e85670f1e1e5a223c4090daa1dac3e687a907c25ecc2d486d50812094c22492f3088e1c4c3e68739179e175a486c2b912a9242646c88d2920b1bcc37a8be892070cd443849018dea1bcc5f648d9aca2590a469d6511c5112f625e8d8e8a5714ac78648719e521bcc37a882b2eb22eea415c6f30dea2f1240cc7950f1f24bc46689010e9d1c1e25f8c368dab0f8415146c9834218b691686f317d117ee37a8bfe889f0ff422783fd0422100a075c0eb055516f63b584091fd51196a4a90bf0e710a8e20482a287871fdc23286c507850a8e4b882a2898f06ac30185950a3217ea246c0eb1a4111f689297d4862735ac6b786c1076d0af615e848c85470a8c2e8831288cb1b143638dce868713c4458879286270a8c23283690ed64bcc0d693a509161224bd989f107ba063423e83130592454c1a185bc88fb174c3c7446585465ecc8f189f10ed606347f584a9095d0a8e97981ad006e5ecc8f189f106d20f743b582a3240e17543e9875b0eb21e140c684a910ba0b241a183570b7a1ea430586d50a3218b2151d2f3035a0da43b588710546122c23e42a390e2022497981ad006e27c41b483dd0ed60a8c42e878f0592549496483430a0a16f439a900685475ecc0c588710112135c1ee91e323424bcc0d68035006e27c41b488190d2219dc41586b92cd61ad415682a30aca2f3c27f875b0eda11942de933f09261b6c36785072f6604f478e874f11b2240446988cd126e23cc3c98f37098e1b243238aeb1206068445987069203538c907838c91b31d3cbd9813d11b2240479b84c7120a37cca0b8e08920b3d24ba34901a1ae459c7e2916122d2152c61648d98e9e5ecc09e914f1e6e5bcc26344af895e22823a7c74f11af1bcc37a8be291432cac46b4871a3c6175a415c7110e3a16f23fec51909251fde3fb87fd1ba5206614594a29017539ca7547fd8936127c6d347f7893a127c6bd47e99b16326c2108cf08f6f4a64704472f86aa4ca2263ce191b9237ec0d08a1e89675ea42fb42bd857a382c3078df4891b0af470d447d898e1234bc2415d9bc611f40ae860f1bf111b6840912d073243f21eec35507b9103eb16909509650f761ee840f0fb611b40c597b2800b299c77a84dd1fe2001439781b920751cbe82084dd20851cb624f94188e371824254412982524e82368c6d11ed91c264a18a2501e2407a378c6f10d2e1a648a146f1a1f21a5488146838d063dcc34a8f7c8dab1ce4be486e28da343e427090fc8d631b94373809b097d1a96358949484a3094458c4129a99e04a2341c69716011a068979083073243fa316d49509250bd617a96de8c4f2d9450c8f4d1abd164e01f803d0009130e07c8232895f130c25745218abe0972121c2430a4213ac2728f8e8a433e64273913a8a2737c470386211c590db61b68512856f246415b959f1f29144e7cc914909c24502197c13d23e10adea7e84d91f1d090e8a48f9509d244da102c1e7188505263c5820481cb03940a4890c82af0cbc3e141498b26039660b89f101ca05240ab877500261e5449788752c5e594cc03966c82af171c0a480e52c5e1dd428980130f2a24bc43a82e304861bcc0ab8ba3300e3742121c77500261e54496887d06ba0e8449c8895126e23dc497883d16ea36746c3822923da52f4324864f083a18b430a8a2082af03940a485130eea004c3ca893711ee1bcc5d18e1504525e1c2e589ce8293039412181490eea004c3ca892f10ea055c7c981ab1b2623346d285c71af23cd42e8905284871dd40098795125e0524072887502ae3e4c46684190de621b42e881ab2cda273c1e28e0482af04f40ab8be08293189c3ba80130f2a24bc46681b501ca14845458da51b0e2a242c291bb0946126434182b70292090c49145218eea144c0098795125e233431380e50d021bcc6f791bb126e23dc496917b0a421f3429891c50c8e314430688a68d0337a4b1a8e148c4f0394b3687750a26004c3ca892d22f6039424a85211b3a36ccb398d868a431bcc30f8def2ce63852289c0e519f603943798d1a86cb026404a8ee70605039660b89f101c9090e1b283632675052646687750b0a483c49183650291070646e8b41038105ce2c496a281cb05cc07285132c49039607281730eea004c3ca892f119a090c3768c6518b6174469e8c4084871bbc07287752c92004c3ca892f10ea479409e85d10dda090c0b9892d23aa45ec49a890111c259a460b89cf1b062a0c7c985850a4206649ef8da30da21b5458d91652c063c82072d62501ca05cc289d6692cca58a2072c6ed1dde1bb40b9877500261e5449b88f7125e238443a892d10d6)))) (q (q (ReplayFast.packedGroup 6 0x1bcc34681ad1206111c415890504523f845f24423884645e2346c5c70c530024379868d0c52388437696651af11a36379842f0d1a2cd41b7844527e2240a314c6ed16e908ee1b784272dba50849f889590476007c10881b3244e3e04314851719c5240e4dd897090e3079c69a468d8de610bc050876f25261bd44978875119a0dbc346887091df4fc4b4f89588d1b23bc0e2874f0b4305141c0868d0b4123be0e2846890e302f45a98b3927e225643e4c41b066a1fc22fec60d08361f22217c6f30bfa10ba42bcc4f1636314a2fec0bd0bf91c766259613188d17f607286f5038a0f3a2d8cc9f190a2d2c1148fe1193510be05e842f0de6002434986f50b62215c2fe80bd0e3a1dd43ca80e51272225449b88f70dea071448280e3167117f62fe8e0c90af02f407281c5178916c605e8009085e1bcc349871d0eea1e5449788752cea24e444a892d10fa45ec832835d0dea1a14491885708424d54b0197a52eb255ac18885b101fe4994bf94857817a03940e2882a8e3b02f437a80e5038a2eea349c0e51856308c6258b430eea08a43ca956b126e24e421088f7112a038c62945fd817a03940d68a4c8b6b2d2c0a28c98885f02f4072842f013e1b0436386f30b1a10ec3938b1b1a6910ee6d7843b1a5d163636386c101ca1f64004858d0e4e425481f8cdf191e30e416d833523fa0f3a2c6c00919f2313c6518d2f2c6e2d6c1e786f904f20eaa21dc71316b510be05e80e5038a1bcc217843b26ca2c6c526443b817a002407286f50f7a11a47948bed06ba0f8c2da8be70b122f92217c0e50fb200243d59293127222542178903207d10be9498939112a24b443e917b0ede1eac41588710dea1ef4234842126aa21ac4d589a717da0d74b0197a520ca55ac2a7827b04ee10bc2da4437895244ea217c1f30b190f461a28012879300245ec8c4e87070f9c094424f8dee2f0205ec0bd07ce0d54a7c8382847b127cacd40bd817a02841e4835507a210bc127843b0b8e10dc578879313fe1d3c49788cd047910de1aa824f086e10ec20d898701423ca41aa88830df25054243880b0d2510be1aa909687a30f443ee842f2d7511a637a86f3175d08f61f086f7241e31340a28b70817b1f741aa823d06aa02f42fe94cf08222844bfc857f0af21c74076843308d117f605e85fd0e22305a234c7dd277e254c23445fd86aa1f7439d40bd850202f42fe843506aa1f749df82512ac51c863ee97bd0e7a10d43e3865d08d117f605e85fd0caa50522fec43510c908f604f801312aa1d04994873b0afe15e437c87110e2e03b411e85fd06271e4418986c71fcd17f68bf841b2ac50e6601785fc86330e6418c435187ce0d42375c5631fa1049e03381268cd7035433546dbad6a1c82316c0092339170618e85c0885b136c21640dd809603722fcc101212110ae2fc86da86d71de4477435981b21baa18cc31910ad092e0f8842a847704241b540bd817a25c41f386f906aa220c20d93bf0476118c12583a3182d02f67df8359083602f44b88941123218b425e861118210a8e1f380890d5102f6b638793126e23dc497887507ce3efc1ac841b06aa1f6c004897105461cfc4a088830aca02f44d6858b145526b62a78009120a1bcc3de864f0c3a2ebc59c8bed1356269c8f28227037a1c1492f9012817b1bd405e88ef07c1246637a84bd0c2202f211dc3e70475162e30087692b210d6620389ac868b1f444bb89550e260d141ac87391bd610fc3e188890eba286c8d941ad85b65b7448c81ad003e008c03888610ec2162ca10486184e63e0428d43d387a610bc430481f8ed2207a31fd33f0c7d29fe95e967d099129f620d86f91fb9299e1fa8aaa949b1bd45f949ff93fe2faa523c57b187d28ae5fd8bb5167e601c5e04a21976a1bdc6264a1fa7ba50ca2fcc097013617e250cc4bd0dea5d124ffc6f30e9e1bdc5da9665167d27c62068d2293831b247ae49bb8f1631e24d7c41b066a3c52053c0f7014d26a631485171805263e37c980e884724e444a893711ee367467d842316e911f60c6847c87071f6c7969794849f093c1c14953847a3eda49ac14529ba52243c94251847a09421cfc2db073d2466b6e805b084d21de10980ec903308a466f47fd8fba400a3dec6f30dea2eea394cbc10dee3282393c71116b51b5605695fe84db254c13646c981aa5ae2311cda71c0e142471445978f7a1efc4c7428785b60a1c4ff458b963e06ca28ac1eb2db1143e394872701d90bee02c82fa882b1c4c7d8432981ae0d04194842487c31bd46aa43cb9c2e2e941148d1c854702dc84c873e81c747fc114860d01c6115a004c3e100120a8cb80800980120f841e5440995f25f4a151d68f05450f2e1b494471e390e163fb887686731e2c1da93971e5e03b42bf8f74859f165c01c415785560cb40ab428b8cf21ce2143c75912a10a16389858a82b71b94373867b0a3502e610987c480130f7405c833901ca0a1c0ad8369001250840e68426834b18d40d2415b81720f7419c80e50daa1054143815b0e261f341a5850f0e7d06b6b6e8057084d056e31180b9879602e40ad871108c22c6c15181778f1a0a9457240b98172305a0a7c3a30dc902e61e591e31232102414583cb0f2226a40a780b925e606b40bb82850e2a0e8c79797a2850b12fc0bb86b10dc60b7428a80ed1e5e5c6424385d68173) (q (ReplayFast.packedGroup 6 0x15ec6038c3f040d005e129805d00b208e460b8a430196175400b4207877a1412065c0990fb6081c0f183f90346032c5e787150e71081e3ed8237048a215a00bc25300ba016420b8023182e0a2c521840d00a6018411c80991e3a0b743cf801703d6090c1038bcf0a0a105c32d9153236a2f3c10e8af9047e064c0c1871513ea2bc439e97d1055a0cd415e84091f9e4a9467b42bd95e20af47e792a50d023212204d6671272225422d882a85bb305c521825300ba016411c809905ba290c60b8239013208fc57c823506af15dc393428b8f9a0a2c4bb42dd802e078c0d18bcf19d20d5c393424387f20fbc28a423984ca090c30387d9081a094c011805d00b230f420b824704720b749f7968525150b763ec8099283a0a2c1d193f684870b7412186090bad059e48281668487099460b800925aa0b6420b825300a6008c16e8b031486103404c8c3d03d6081c20482430e2254ec257424384ca094c02980090e7a0ae4581824311411026004867916421b8c3af872f0bad0a2e36f828a85bb1024b47825300b201740298023182e0b7420b867922a62c1c1f682c9240e1cd498b4409ad1e094c02c805d00a61f4c1328099180e1d04bed873905721c54204425384ca0024146421b8e261f34a68897712aa12f408b855104a62a0c4a8875904360ec2541ca6b0c6a1124444425392ee12f42a88955022e0024389867902b600dc0118a6b051a112405e840d04a529fea10876104e51f961a7841106061f9422f952c949b0f9ca264a4780b24d1c22f87cd2ac128ae497892d11c245ec1e440f581ea3d021b3c0fb061a0d9a50dc53d0a4a24fa3f5c4d90fd527fe081925f05c644924eec825114616dc2a58d270ca5275e02180792b3203e485c49af9b5232842108cf68f6f06843db49adaa4a146a4d3c0d726f1264e8268f0b09ba412a4c7c73517310dce1b991d0930f00cc00f828c92a743e42a590fe9233028444143018c220c0216bc2d70849240e9f889088673112c19c4857979e1c9a397c28d160657a2393c3a30e711c7616d93f108b2106c4a692868d671064b7446ab83ce33b2349c36f06963d9c9f8942105b602b4221814f0cf6069c25f8e1f015e109a346c60902c23f0c8fc42cf80e205840a984bf059d19361b793f08c5316143be88448b6b1ddc25c8617222116c62b4941889671804259429f8f3e0a7a2c6c36f088a4fc2259c58f09650b6602e828c83530b64215414d803e06a40a696d8897b1f347eb44bb834e100a215c6032efe10aa223c10301f63e5221dcc1300dd10be16d844e882b1fe403e43c9a57a263ca8343018c2e2e0a037c009017a09d4379806f06020f2420a809f0d825a4c65185b1163632a220ac0bd04ea21ac05e82750dea039464f8b4b190a2eec21786b32cce0d6c7e9893880df0c043798415060201bc211c7751ac602f2037c3c906021bcc05e8c9f16961bb46528bd904ea328c3b886ed194a5994939966719321ef41ad892d0a9245ec64e828727e201bc65443c98de602f41e484470d8e1b04009858d084610ea223c3c906021bcc20ac0bd0d82004c13a969317b2328a1e4c6f307920c0405e827510d603943de8415085f0aa46514415817a09d4b33892f10ea102c1c0886d0b690f261e483010de602f413a86ed10d632921e4cbd906021bcc05e827510d602f413a8ca30f7a599c40f892f0b6a1af2180c6f31846275c1e48c2b06021054360885708421c7220ac3010de60f2434943018792039437983010d821b1c627872718710c0637983c901ca02f42118c230eea1e5449788fd017a09d4627866908d21a3cb1b87d91872127c6228c3b06010f26379841500261b041e444158de61bd43768baf2c5e0aa4379842f017a09d461187750f2a24bc37a8baf11fa1bb4b17892d22f6313c334868f069e111c629841508be3d9a223c2a3069e1f6c6258c39093e29fc6228549189110be37980bd04ea1bb4b1783c90d82599c3348469103e311449788fd0d1e127c3978c3888471f6481f8a4722a61c4415697b685e30b6c212423b8a0e541a05ec0bd084608ec67b8b71085e3664114844701420bc46d48d830976546c306841b02910bc622380a1017a108c11d8cf716e210bc6cc82290ede52f41b7862917d60bbc17883d71ffe1aac85744478476108c05e8cf716e210bc6cc8ca12c1a36a407282291b0612ec4c9948e885f002411d842316e231346c195810b8e35d211dc009085e1bdc3778423017a08ec22384bd0d1a37bc30f8ba30c9a11141148fdb02911a361b780a1120625644d793f0897b346c5e68a051a3d111e05e842301420dbc22392931272225425e88ef17461a3432644bd884623c46088fe31809111e6858d1b179a34549f886172b8908ee377823b084631f46f78c1717465604205886d1ba108ee21786f70476171c48c442f801210bc05e80e50dee108c4a98987035a23c46088c05088e08a44ee84bb097a183430089c8930f171c4a9c6f7017a24640e280e49233108c4ff442f817a10bc072468d80260dbc3144447982225c4b068bc0885f108c21786f7035a2f32217c009017a108c5ae8c332cca340a211c42f06de1a3437980a1017a1bb42238c171b3a33ec5ba86291b661f343c584231b0d18a6114840b0ede4a4c71894bd125e106c19a883d2a8a0c1c0cc961c888f18a437a842f017a) (ReplayFast.packedGroup 6 0xa6168810d216a043c87983bf200a023440e90fd023243e429f806b000603bc06c80550a0217c429490fb090641c422e84ab0bb242742d581f1208e259c01492472206033c49e8fcc8be30b4408783bf200a046487c8003103a17c43e687408be3043485a881d21fa14fc4b180ef18ee190c2b788c3100e41442f7c18d208d0b461df9005103a43f408c90f90a7e3db41688003077e401440e90fd0a5243ec29990f72d8a034406c80d7023243e42b890b514ca0a149dd4571a00a3db401e881d21fa14fc4b180ef0f1a202442588b7118a121487b85710ade0ea42948575a13a41fc87d4571903a43f432186c90bb214d4247c0ef01aa41440528d011485121629f85330ae10efe4b18105020e3db485a92bb103a43f4001811921f2041c85a810921e614fc4b180ef01b21fe44008803116621bc46485750c86440449d90f5052a1eac3df91030de21c3a153c41b08a60d1c2318a26823304640b4c9f520090466001915721ee258c40e90fd01de14cc08c90f30226043c85a8f6d15724ad488181692066092e5cd90fa82d343dc40e90fd0a664404001896301de035475193a90d5a123c87d853d0ade190c63b86c9237e1c8c3df85d90be2004c1df909d1b125474653824b02d241f208cc00322ae43dc40e90fd0a66027475180d9066a121427e8f6d02320b4432c9191054e150c87d9103206617bc9d44485a6b21abc356873c85a3258c40e90fd01de51ec60540038006029e40e90fd21fe191485a810d02260b22001d0ff000643e44fa9005014e42d408680f5010e43ea07ac10d1eda00f4242881d21fa15044b19481022643cc0868f6d103a43f42a0896301b214cc49e90f721e2120c28e86cf01ea2a2443140f585ce0c2c03582d128c6095486c8ac5151203d40fe8201213a04c483e40a7811a01ac40e90fd12c617e4242881d21fa150455a8f6d021e43cc187830b21ea43c405388c3116a201c54190fb08f214a43368aa89507207487e80ef01ae1b7c49e945d21b24fbc17183f9150602a249ec5331ec6120c87b4485a2061214879810f1eda044c85a8963103a43f449e8ab9918a1e364b18a88890b0234035881d21fa258c18884850bf2231485a9277021a1e324fac109020a0b22001d0ff000627d487d8489157640140848ab8957743fc00189f521f6122455a8f6d021e2ae687983110616440c7b190f0956b207487e854112c6029c4628a89a4ee302a541c1b9213927d640e90fd0a82258c4fa88c5118649dc45a8a8321e60424087878d20092a0e4b1881d21fa0c3c18590f521e22a0c8028ab521ee302c5448f6c956b3e2c2ed8aa987f24272544c0d9090213dc2664a8392c6041403f8f6c93eb258c40e90fd01de15bc294900502123e148794003903a43f487f8541001640140828107014e3db485a881d21fa258c0778065118a230493b800f000601e2053c963103a43f407785748017207487e90ff0a82258c07780d9011a002c83e8067040223e44fa400b903a43f487f854112c603bc06c80d701a2002c85a810d22623db4879803d255a01e2043cf6d007a207487e854112c6562a005c08d103a43f487f854112c6035c5418897001e0194000800b1eda043c879808721f614a4053850d05c60bb417386cf21b24fbc878408780ca3db4043919a9507258c40e90fd01de03644fac8c10ade14cc4fa4a43a08e04ac87d4963903a43f406c8963220213944fad3cf21ed258e40e90fd21f2245e26f910090af07cc415c18520f904ae0da81b9213a04ac4b1481d8222045c16447b783ee07d487f8d5121e91e366058f6c8e6739a43d4469583560b6c34a47278012316a183c0a1128106a620c830705fe02bc0d446bf94c63d747c446b58b0e051499646a9907e21048e7889305de0e0234ac94f24d919de8458bd70dcd19d621a834f08222844bfc8557159e5e9c0858abc8b87170c6d6462783621f822e1c6f31c49169600b90948b2703e491d454d8efe1ddc66e401d8f4e026400e809b29ae4ce228ac0092c5d00a60dd811f011e01ac2a68311019e491c014819c895f11cc296866d2e36029220bc0e91cee16021d3c3a722dd10264aa801287d302449bd43d5a0c61afa1dec4b5077a0ad415d86f121d24404933914e877b3e6c34a8f98875f176431b439d84ea2072177c2ef08b50db62c4862127310d9e3c2879a86771dec1ce978323ed0b7646688750b410af6a608d4885170fa40944253adde06443544245838a2f742e742438836193211fc59300f108de2a58366840f14945cd8473282105ae080857482c301ac04985451029032e065801305523cda065c0cb03421e3406581a10ed20a9410386b7046e08fc0b591f902c258cc3b48d3082d7081c06581a10b22090c0b58c308487032c0d083af054a081cbe386090ed2090c399824509fa0b12122c283182d08fe11b85a5047d090e20c8c16847f1da406581a1040e0a94be3816b090234c211bc0cb001208da103c0090196081c11bcab91652305a103c75f0c12245c2d686770196068458d816b095a170c27a833b0df21bb43798d9d1b0e3f946d9416b82d6305a0d0c43b01c9032e2e58675033e2c6c8a98711212a18243b482db081a5f0c8cd86b507aa1d6c14b829908fa24a48c4907116be0db4313914c80a71edc0d08df2802f094c0298061004608e413280170fb2))) (q (ReplayFast.packedGroup 6 0x172c9a4979121f243fc0c69503057a16dc064c17d20f902a687c84fb1ed9029e9098c0a810f0c549b7408394b60b22023c0f71e020292014c533101222dc462891528ba28cc17182e721b2440c8788265123e0cac17090fb0d9e447a013c18320f900362a1854122062c4487f400b8a661f9a000c00102d1000e7a592ba8003003487f8003216a207487e86450a82258c077808d025615bc46188c1118e201c426800b046202940008047007a003c86c8f6d057643cc19b80a88017009c8238003216a002c06a81b5037200a2013c81d21fa003487f8003216a19142a0896301de01140de817921ee009cb8f80a4804f002c40e90fd01b214a40414003801a43fc06c80d501ae2944089900521e6000c8238027106a021c2fc909d03fa06ec08f819a810f009c40480d501ae03645289005021a3db4005881d21fa4eb45cf90f7010754cc87d402781aa035c06c8a51200a04343c68f6c8007002c00690ff09aa42740fe800301aa035c06c8a51200a02340868f6d007a044c879881d21fa003487f854112c61c24187830b077e43d2005c5d90016009c84e8083200a06e40dd90b5208e0434089808700ba0b02043c0030bb2002c013909d010640140dd9047025a003446e81648107003400185d9004e237484e800b036a041c85a81b7208e04b41b48f06804f207487e800d21fe150400183f721ea0fec10190f1004e40140828109020e3db487990b51a121914229884d0985009e00183f721ea0fec878800d21fe080c40e90fd0a8203bc01390f3021e3db4032878d20b9009e00183fb21e202441fb90f5062a003487f8203103a43f407780271eda043485a86450106114c1194027903a43f400690ff0a82258c01e89428017002c00680a68017046485a810d004e401400690ff03020324005808721f203d487d418181de207487e8963001a43fc2a08027200a046485a810d1eda044c87982a702f243dc0018625030241f41d690f5061e0b42153ca8911d5060600690ff01b216dc9e790f882f314ccb8f93508233003487f81f7103a43f432280ef045e020e00690ff103a43f44b1892b109d009e40e90fd001a43fc2a0800312c603bc0828109020e3db487990b500ca191401383ad21ea118c229830f0462211c15381810ba228e2013c81d21fa003487f8107216a191408280ef20fa1b5c42592770be100360018963103a43f4077862d216a09c400690f7004e3db44eb80430ff21fec3ff8831100e2134041909d02324d44798822f200a190c08486c921e61764229819d21ea04940bc4119823205a2041c00d21ee258c40e862d004e3db44eb87f9112e020c00190fd01aa04dc0d993b50cd9046600690f712c6207431680271eda275c3fc8897010642d400190fd01aa06e408c909d21f604dc0d980858bb23e2a013c62d216a04148028027037a17ba013c00d21ee207487e8105200a14cc08790f3000618b485a827112c64d44402880f106223245199103010a0eb41fb833f20fa009c84e4085821e020c3168963010a0dc2041c00d21ee18b485a8963103a43f40da8083213a0fd4087810521e64014024853326a2203c4648a3322060f5487a846308a60c3c5148cdf169214fc27e90f887eb020c84e81b5001a43dc001862d216a09c44b1881d21fa03bc7b689d700864e1c3fc87ff1e624014418884d021208bc879864308a61b2487a85d9075a0674092907c810706d400690f7103a43f40418f6d270e05a2041c1b5001a43dc31690b512c6207487e80ef021e041487990050a664d442fc880d101e21bc4648a3322060f5487a84532625003600680831ed90dc687990b521ea118c5a8427183ea07cc87a8179875a41f208cc1bd023104ce4fd909c801b18b485a813320fa07cc03a80650006207487e80ef22ae43e429f8571021243cc24792771e8243c413881790126023c87d909d026e00320bcc00300ea18b485a915721f215c408490f300ca04cc83e81f3103a43f429f80ef091e49dc7a090f102f20fd487a417980ea18b485a915721f215c408490f3103a43f429f8065068e1fe42f8413380ea019431690b50006258c40e90fd01de03541d6813302f243d41b8817d208e00fc8ab807921f21fe429f85710212003487990fb01260d1a316c6ad21ee034406c80d714ca43cc06a8a51200a04347b680030eba1d8c4b1881d21fa3a8c60587f910be18b429490fb09061174b72909d0d9e1abc49281bb208e04b402f8039129209c486c946321e11abe00180d105da43640308a868c5b258c60587fb100e000c3ae87631d463c3ca2e82e321b2018431646ad81a2036406b8a6521e603545289005021a3db4001875d0ec6258c40e90fd1d4614cc356909d270e3c3c0dd82e305da411c86c805d0c591ab606a80d701b22944802881d21fa14cc0688a6521e604347b685f9122a201444b86590d920a6c336c5d90cd917e600187610eba1d8c75182e70bf119b67c590fa8bf33eec87845f19eda123e4b192ba877f0fd48784165836a00240b242d19eda00f4046896301de2892095c81d0a6a43f208cc12b208d00a6291909c8007000c40e90fd01de046487c806b0a7e0efc80282d1021a42d401490f70a6601242f890f522021fac46288c324d222d4403843d091e1bc42ec833e8be3043485a810f21e602344b1881d21fa03bc18781f51021) (q (ReplayFast.packedGroup 6 0x3d14823401b843a003c823909d023e06dc0f8801b1eda00fc07c80f11096212493b883300f20674083950281e3087400d8f6d01f2003c823803f213a07c40db8551000208bc321858109ae01e493b8112803742742a8800f0002140c2c0865f01e24014028801b0165044e0079047106a4c62086c325066243cc08290f4820f17648c4410581fe4bea07ac64301ea198c85a40f5811a152c035800f208e00040fb80f3037a48ec1178309109637ac414820f20fa16dcbd740f1801e411c3218663216a41ec1d440efa0fa047432940e18b6e20aa02bc0570902038402a84f70955038687e8057090213d48cd90fb01c23db407e800f208e00fc321918f25b62312070c5290956016c802405f801e411c10b820d042641f485a909d036e1b5a02bd0f70c8643f402b865921fe150402f80c983223db202fc4e72b3203f49c14057a1ee190c87e90b500ae3db401e90fb0ba2466a02bc4fd233620ac87b90fd21f6149429e81010c86003c82381f31e1a401482c81b51c761b5a01ed599258e286a014c21121e9003e064805f001e041487b400f801e06347b680e1200a00f4078864300ae43f4331865f0caa42d487f81f701de43ec2a384730a5a03d484e810d098600a408388b6805343ec0148ea30a1614342ec8523042243d422990f30e6a54041f98736821b212c083d27726f903d60dc84ae81df032402f919a80af017c064818d1eda015c29e810c81c3000401484c4819306347b690f900be032487e86d10a7e015c87b85ab00ae43dc07e8029001e190c00090ab2fda40142418c0b21f6200c29484ce8193017c0078029019243dc2d585bd1c2103260078663216a195487f818d1eda03e487c84dd008601e43fc89dd0191017e2e8800e80af00a4007864301ea5664963893e80533a8c0078029200a000402b8e77016900a600781b50c86017c87b818d1eda038485a80ef21fa00a426b86d1020b12042d597ec805303c460580290ffe43fc4268a3a81df03bc84e81cf001e3a8c7f540a3a1e2028c87940ef81c242d40c68f6d00be43dc04e800f0c0e190c0cc83a903d2212c3d092771052302c26b80ef001e16ac32a97ed21fe05f4240907d21f2049432940efaa1a455c36840e1831a06d400781c7213a03840bd907c81c3198c81090fd1eda03c440287f9290a302c87d84d723361b42054d103062243ca02fc05f01e2041202fc00f02fa41f40c681b50c863db49c390fd0cc642d436b884b009349dc9589100802f302c0789384801f003c0708ea3002e42d40ec81d7031a3d6a00bd101001e02a480280e1036a017c87b80ef09ae012487c8471031a3db460589250ff20b8c451946122061cd487982ed05ce436400b90f0809340140798049036a135c27d8f6d18161fec4038537014902a6070800f00be43dc0778ea3239648840ea81df039a0b8c85a87a90e6e42740f891010e6243cc047910301fe0c4465b842d0151038607780e101123db2070c07501c200cc00f8353001222ec16440e181c20d4c0049074819b155404f8067000203e40f992b10ff220c447c830901da084c9ba909c810b01f47b6405f801e13fc07740298202302c3fd87ff100e2134a4283a90ae9003e87e80ef09ae00040c5818d02fa42d47b6907d00ca017c87c84f521ee4404acc809f0ff2200493b889710de021487f805d213a023c00790f3005224ec80290f500ae0cf45259102810b566440188c90ffe213408086450a821b5c49f81b501e901762af829b042643ec0428638801f56643fd88990ff2209404f804321f207cc032810100023a8c0478125126649143c080cd001e23e487f85430a7a440c87d8a4b025e122487a8395020e1f8c12a803900ba055486c80f51e35041e23a8477263d0336acc87f9104a491440188c90086000418480cd020e43d40b5864521fe157c80841078002107418a9061036a06e480282f708fd017e0c590b502fa41f40f9818d1eda019487e810101de135c29f84310b6e43fc083805f2202027c089909d011e04b44048815027643cc0b29005007a06e429a80a48277000409d830f2206292c87a4165831a0bec163412da5c63db2089d1011eda019407784d70536084c87d92e3021f027c29f8001118a058418480ed0ac6440c95a83e9062214a487890f329424012083c18d096a141407740f5800214cc262900481df03d40c68f6d01de43dc0878113020e04ae2749100822703bc87b8001098a4014299811321f9041e087810707ba34ac40c8b60820f043c000818d01de0384715817d20fa041c9a790f92a060af42db979121fd041e0878001031a3db407790f721fa041c26290f721fa566440188c901f2401424290f92336092a087c18d1eda043c07790f7036a04ac87e812d270e4012095c10f031a3db407c812b025b077c0f0943a825703bc87b818d1eda010c0da8001200a044c052880924ee302c08cd3492a05044e000852d2df2269c6f590fa821f03842eb40ef831a3db4070818b216a05f483e85d701de43e408790fd086216dc87f966f07ca1f4c8df856306ce4aa2087c0012f2243fc88085b709c60af207ac18b216903be070805f25a503862e580ef21fa03d407790fd0b5643dc083859b031a3db402195990ff6226407084a521f211cc086d19b21f5041e2738105831a3db207ac5ab0a6243da077c0010b56) (ReplayFast.packedGroup 6 0x43f202bc8b51f1617640f38636801b015c2e8800c80af135c00190fb001643e423c854500d6003c823800109fe140487e8f6d2202040401f8079013e04b43fc8835114613043788a4b21ea07d482e90f11eba006e10980f6801b000c87d800b21f215140358093001e411c00090f7001a15542818f6d220203e49de92b1013e1bc43fc87b711f20c240768213042e427483e81b70199003600590f7000643ec87e85250202135c87c91010a0a003484e82130fd623144619269116a10f47c586f10bb25bda006c09f000643ec87e85250202003c823804d08f2151403580930002047c0db8017200a006c27792b5001a43cc88190d9064a292c4fb868b21ea226c8eb92410fbe1b3c878825505ee0b8200dc525009a11e4462889f0d0e129a006c00321f613bc15d90f28017087400190fb001e411c000915721ee003487e800b09fa3db401e95990c861fe4418889700ba03da005c001001e00348ab855f099a122c005935d00ad002e2af84cd09164d64001800b003646fc35386368017157c266848b00460004007800d22ae175c03891f9235618e4059819704264014792800a80371e7c1b3400d8abe195427c85808007003c823800d216a000c80281bd0036005a041c06700bf019483e8027830a3db2001c00d216a04bc87b801b21fa040401385590ab643e487f808309b207dc322822f036a41640018f6c804f021400d90fd001a42d40079047004e017c87c865b233654842ec84fd213a27ec7b6405f810a3a8c02f8f6d20b2449420c81330cae19443d4413380be3db489282e320b206d4028801b21fa14fc0358085001a42d4080800f208e0a6c84e8389011e047c0f886030c72147c10c90f5248243c436f94a1220643cc18e881680bf006c87e812f21ee021400690b5001e411cacc87f91062017c321829b01ef4c6484e405f803643f409790f72b321ffc426853f00d6021400690b50202026c00790470002017c076830901ee42742f9845d0c82147c01184910a1e4fcc05a40f7811e07c40db8592810b003485a801b21fa040409790f721fe07dc3228083045e06d482c8f6d09ce3e1a041c12f21ee212c93b95991eda020c84990f8810704bc87b884b24ee56647b6926921fe03845574027825e43dc26b84d9233643e200dc00d216a4cbc00d400d801e411c09790f7009a00047518085200a00342a88a2f104643e426b85032202009c07380f72206020c48e40f78aa2026c39883a3146e598428e4083abee3db2013c00d0aa2208c26b8a2f21f204bc87b809b001e411c00082d3147e4c2487f8953213a41f42db811f0266194a006c12f21ee026c00090fd03223db403280fd2b321fe441880a3004e43e42ac8489001a03b41698c7303de082c87f909d21ea15047ac831d062a3de4881400d813643f40c8802721f215640c1907d025e43dc7b6959924ee039c87e8f6d01fa0194000808321ea07fc164800d14d641748784027804e14fc051812f21ee06447b695990ff2209493b80fd00ca000432990ff0cb20a6c169909d0612023c0fc88148147003c823811d004d021609780850322026c0514085825e43dc0079047030641f408e817f21fe021499790f912a6194c2db882f115a4d8c26d9100810b060c83e817f21fe08040079047023a019c046812f21ee013400090fd01ee05a42a090f90ab2466c63984d709fa0c24924808482d3136429f81658ca616dc099c82f115a4d8a097c00f208e04cc802816921f204bc87e801701ee06f40dd90b5213a06447b686d1047e1fe40c1907d13ba05fc87f412f82d2154427f812e8267120c02d89290b9612c2052c11f036e3d5c98c4047801e411c104820f026642d2022c5810c0a12a2005c00b032242d40c2907d03e643f4007904722ae43fc0b4864521f614a4786400ba1fa43dc005801589ca4402005d0fd21ee4d444028897270e3db4299800f208e011404e800b0b36011c87c84fd00ae466c15e90fb03223e2c6958b610c1e078c02e90fe80174d44404882101ee011400580150295011e29f8046802f005c87e80f7001e411c022816521f213f48cd90fb0a5214f40528805101e225c464857302d606448ab90b50c8a43fa0b5c64309fa466c87d90fd21ee3e2c2ec816b21fe19140bcc191216905ae9ac855f085218e20b2d0fd001e411c022853f02ca43dc023c53309b2011a0b2d0fd0a7e003c823804502ca43ec2948917008d059600b850100aa249a00bd0fd001e411c0228f6d02ca14d400b416989ea466a0b2d0fd1eda13ac880412f8036208c85a40a3801e411c84e81bb1eda047c87b938721fa4cbca818c0b0ff21fec41888070336003c82381bb000207f40fd90ff21ea156c5378a5b0145049683e80f503e6003c823810721ee14b478686430a060412083d07d09e643e44af8aa0820b00049a4979115b503d600790472fe6209c403852f20a100a6bf9907c803743e42a880011d46006c0148f6d0a06257c2c090ff01ea401402880b51cee4162014c01b21f215440079047000201d407c80f10ff21ffc451884d005206d40de90050166255c5fc9099004617cca81851d21fe277483e820f28be37ac16d840b122500a6000810721ee440448e91030e6a1edc08690f31bd6041401441138c86195411781f721fd041e2a88001090613fc22e858121fe190c51d40f1801e))))) (q (q (q (ReplayFast.packedGroup 6 0x411c01390f7009a00c400684d70a0613e47b690f901f201e493b8160801b00c401390f7001607dc00190fb001e411c006801b200a03cc29690510a562024402860f10520304bf9805e803700c4013800b03ee000c87d800f208e012487c805d02c2006c41480292a05006e018800f208e009c87b804d001607dc00190fb00ba05849349277010500360068031000643ec01390f708e6003c823804d0016151c0fb806b200a012487c805d02c2006c9349277116a142c24d808380f2262c04c8f6c80930004751804880d711cc29690512e36142a024d34f0046011e9a480b3268e5e2200dc031000643ec005854703ee024c035805d102500360079047004e43dc026800b000643ec006909d023e06dc2ed80470295003601390f7001607dc00190fb001e411c751800d0c8614ac802801b01f203fc7b690f300923faa00dc00d003641f40c2865f0c8600c40079047004e43dc026800321f6002c2a381f70c1a024c7b680650b2620540da92772bea01e42fa95030b2a4d3a00dc00d0cbe19843218031001e411c01390f7009a000c87d800b0a8e07dc04980011d460474919801b24aa06d480285b721f24d3c011940b016100a60c280e10051017601390f7000643ec0058547001e411c07c8f6d030a41f4880811d09b60592006d6f9001901261a581d110a50036018802721ee000c87d800b0a8e07dc049808500ba020c054800d1eda01940248814801b003482c9004815303fc11282272caa43ca041c085004e01745bd808301fe08ac879835516a9020e013805d01062d8c018800321f643dc0079047009a002c2a381f70126000440a88210296047483e818502310036018802721ee000c87d800b0a8e07dc049800f208e03cc29680830019017687b800321f6003c823800100e206cc00f811b01660172042c0270016000c00780a9010a01c48fc875f042a53b40c287cd0e621f4c48d86e301ca0572054c031001e411c01390f7009a000c87d800b0a8e07dc0498f6d01f24aca042c0270016000c87d80850aae154c0549005030a0492054d0f921ee000c87d8547001e411c0c2912520fa173c08e816522021ae41e1408580021602023cf5312cd00c60238f6d010a140c000809921f24d3c1848553006203b405f909d042243d4187831d015243ca05fc0471eda002c0428503030a41f405f800321f6003c82381b70bb6259c41888470226041204cc0e10015011e05f800f208e009c87b804d000643ec0058547008e135c03c87f909f2026487c4047804e43dc095802700ea0c2400790f70016087400080c721f2154c9a7803101da011c0cb40c7801e411c02680bf00f21fe400190fb0a8e12d404cd3bd13ba41f404c90f30e6a1bc48804047800643ec1078ab1008d021605f802721ee02147b680c702560af2063c00f208e009c87b804d000643ec005854709ae01e43fc88a326c613e487c40a98e6a440a042c08510550266000830f06160c4487a90f12206026498d4085818e000c87d802721ee11cc0079047009a002c0fb8093023a5fcc9a580851eda03d480280a9019e43cc18590f105860be411c8852819f014415d90d904b2033a054c00f208e047400190fb0a8e135c27d816521f102168d187ff01e1009e083907d001e411c005810d2fe620a4425808501ee02fc36b8643004e135c00190fb000203d480297990b020d2c2ab80a881ef002c083907d021a003c823811d000643ec2a381f7012649544ad80f301ed04362db810c820f009c0c28f6d2202138c0864027810a043c84e8097020e083c013800321f6002c2a381f7001e411c0008065007e03e403c87f90ffe228c44b80c1109a0c2411780ed0aae154c88190f908f2262c822860f0dfa1442083c00b001e411c83e81071eda00fc07c80790ff22774086410789fe041c15e410f8016000c87d800f208e047c2ed89fb12ce3db441a8829030a41f4329810d89e643e207bd00521e60d2cbcc4085801e411c0da81bd17f2401202ed005003714b42dc400dabf6204a005d0ff001643e4006801b122e43f202ac93b068e21a200dc08521fd003687f800d00022574007904721fe01547b6803f01f201e43fc883124ee017400590f9002e401402d810d20fa07cc00d80f6821b43fc02e8017200a016c04a800d057a002c87c800321f6151423c800f208e01547b6803f01f201e43fc88a309821df493b806b01260004751821701ee07c413881f5213a43d4098945f14960ee488192c90d3600e412a87df0242048c98694b081ef025400190fb0a8a01ac049800111f20c2409d80ed21e6158c88183e9019f5284878405580ba00040428017200a0154066c1b5215501560428017200a43f4080800d00ba215c02a8075000643ec00590f908f21514035821d0126033484e8213019e158c88180f721e60ef4880904524d2043a07bc31113fd033e04a810100ea000c87d84790a8a01ac049800101da0c2440d80cf115a2134260810d077a27fc87940cd800201540078199215602d438d8388802f003c82381bd002d0216000800d12b90176000805d0aaa0034042858080bb000c87d800d21ee021402e88c321fa04045cd4085a1ee000c87d800b21f2151400790470c86195487e81010a4a00f42b78f6d1186231c403884d20a2401482c81b5030a1b5c83e405d800643ec00080572f22) (q (ReplayFast.packedGroup 6 0x7460d0843b00de005c20c87991272225449781d12bde21ac1ad8c9b04d632720e8cd69034210ec13a868512b223bc19a835b0fe25d6449187e90b0a32620e7cbf317d22eecb398be4838f06642838a7e809b106400b8cf30c2201343b0973483530684037843b240624bc496893711c245ec47b81a9194628045018017193a4af4a6384c928663ccc38281fb153906a60d08f490df23da4901892d22f64d5430e860d126e23dc57584212fc624e444a806f291e015cbac821d066a0c440d48a7914ee497a0d4c4190c0606a461e842a83771b1c11e4121a52624dc47b86172bb224b48ea928912820c7422681212f1606e625b9320833f10342c784c703560a643468a86825704ac038419da7ca25a20cdc2d71499062e1a782d72741060606b80d519d105fe3ed93a682f71b9472686e882f30d2c2124061803e0184b4091f90365053e5c28617029d05c656783fe81d71344269803701d505ae3798d7c82d3296c7a341658f16102c70e84451a46592c10989c10f85053e3078b9482971f2c09dc3412aa904ce3e9962a826302843ca412f81421e62096c7730f2624dc47b94252512185c1f887050e065ccc323412b881a18242c794d5281206ac24196e5129e5bb2092cf1923c9038638880e082431dcc82d411f893616c208dc19f029d00ce0198398823318c42cb411389ae0f0a087c2490dd5033e1f580ce820f5a0425640f781424a4a078c8a114ba03c4673896b069e25647b380f70eae1d8413993f30e2e284407ec45f0216105c6f540f7855219d49f840f181fa324c1db8421020e359407880f71ab103c60f3845101ca043464983b702a2002c13a80f10ec20da49f98fb3188103c60868e77081603c419493f0821b0b6c3ab957701e1041e07e8c93076e00246208245139d03f6b47836f1aca273c80d80fc820b37f4b0140fd81420edc20588830df20f4c67380fd1ab20414bc4875327e6273a082c40b076e220c37c876f0f2a24e444a8455066a121c17889ce81fb0edc07bd613057903d6114940281e719bc31440f1881610ba077cc4b0de631d2070c7850fa6598c77940cf8fae5312060c935004d02fe2ff947e810b17fc3e78a8f017e030433294e9010903361eb8eca8193392c063cee509ba3b72060c0bf018e030205fc00907c618ac2ff80bf0725031ea74871f0499030600483e30c5617fc83b80bf8eb655c2059c50f13d102c63e8956481532b3c42c80e4814f126c15e40a38b6e3cf204cc35d0c51021e24d94b6810b15fc58c40838dfe4b7c39f40798866558a035c6f114ad018e3d2876480bf002409f405d8356180c8778e1d15961f343ab834b0c66229cc0a837f26461b5439f405b86aa48c423193432f7a10fc19887bb0222350202bc22b23e6193a027c5db19a6191a026c58714550126114951b0f32106c7828936807f11141b78326807b05145cb4031806e008c14640279b921bcc6b9401b979e3fda00bc6030d29003e7f6843a801b1084ab6400b8c0e02f2001c7710a99000600b84d7001e411c00d8f6d007e003400590b5000643ec049800109f213d487e910121ee03f4acc803d0a4a027c23995870ff2200c3458897119243646698f8b09de4ad436785d921e6440c17a91b50ac205c487f90f50c26021a00bc01721fa00340058a2f2169005e00190fb002e43dc00d8f6d09ce566401e87f90ff6190c44b805703ce3e2c7a690fe802f003424084cd259a5d9c00590b50146060c006855f21fe13cc87e853b0d2241f400b801b1eda03f4881800321f6024c8789501062e549c476870a802f00342af90ff20fa080400d8f6d01fa440c032800321f6024c00b87f924ee20c494e90f507f2512c84e401780363db407e800f28e2411a006c00b216a060c00d800c802b158c3df97a6801b41f487c800321f6003c8238f6d007e003400a8027131500567b6801721f100367b6800d20fa43e42db90ff002e003c823803f000643ec87c8545002a43f407e947c802b002c85a8659041a43e400190fb0002464cbdd85d92202340404f88b7163249a43789044801b003c823907d023a000c87d90f90a8a002c85a8ea3001a43f400a90f70a5a401404a801b2a06059487f820d0aaa197452791912f76291cb594029809a4d8c013c8a9115a468c40180632f5d006e0058178802b41f400690fd21f2002c85a8015200a032400190fb001642d427f8663020a029c00bc4e32201005683e800d21fa002c85a8ea317f207740ed81911eb5003600190fb001642d42948525200a43dc02d89e112ca06d484e800d01fa0322006c565001e411c00590b503223db4368803f20aa01e2005c00f208e000400581f7001a43f400b81010c8a401400a90f7215606d4117884b1052006c87c802701dd006e0068017200a005487b805b003612042564027801a43e401381850da1009e00190fb08f249dc934800d21fa04040079047009e0264bcf8f6c802b003400b9005001643f4322800321f6151c0fb8525007a3db400a81010ade231c426822f036a416200dc00b001a43f4322800321f6009c87c801b21ee00f427e8f6c804f135c013801b21ed009e00190fb08f2002c00690fd0c8a04042a38525007a15bc7b688c5013249a4027401b89ae003400b9005001643f4322810103ee0004280812d10960334117400d801607dc00190fb001e) (ReplayFast.packedGroup 6 0x24c56e802714b25b5453d4139811e04e45828add2e222afa09cc08f02722a7c5599711153504e6047809302724f5cae688e311b6058c5118ad714da183c3c0961f09b2505a0b1c08f2e225c945054139941e2bb455b969d14a9033e4d986f714f1031602c80bb011e024c06290a701260234a2f81632039031602c882d017610343b380cf0272008c062945f07f607440b1c1cd03921fb2062c0bb182e1034047808d018a100209cc767081a20b406780bb182e04e420086df0cf259ba09cc3fb02f5033e3b283ff2a4a04e42cc405983b61d9c1b7878700b2024c04680cf037610340b141bb811e024c0dd81db0ece0dbc3c38059aa4a5a5441680bb182e016437085992bb9076e02c80bb182e023c049808d003e069c1ed90a7018b3fbc36f92d72cdd016605d882d00120f641b7840d080627c43c38767012602340489117201254945eb81c92236016486d8679018a2bcc4db827901dd0166048808d2012016496b80c5160a2b743108abe83a702ec0e5c9a10dee28b20ddc3d9214d058e0e9943a82970f6c88d40c59e56446205dc6b30176556441b40bb91160314049808d017640bc048900f05b60ecc1fc96112046072c08f814b02c63ff2062d1f50d66031416d81e0818b47d435980bb1802068c0ed81bb018a0786b7a813e83770fdc0dd95b70919076e046809107b640220ddc7670a3e26b47b387870f065d6a062c08b1ece0b6c7ee8c010aba03120b1c093011a1eb48188557205a191453d86ef15f5052e05d808d01260ecc048900f07f2408c0d186b30832022c31e902f2876294c08f81cb202e3ff42298a350c2228e2067c3d9203903160d18a528177031405d80ce8187508416d83770802112405940bb8f961e0c3d580ad08320b8c3b380bb0186022c0478093012201740a582872d8628dc84f909b05ee42846a0844902c642a2067c0c50832023c04987d3274e5ba408f80cf150229ec5168a7928261844473894b0dda4d545458a0306de5082067c6ef0de62c345798a3d28420dbc067411f952a1bcc58b410f84321712062c7d30189033e0478a15154e5dec57040c583a610643b387a880230044053c5d3034900460478093011a043c0ed80a715ce033c55693d711d2210c0088009086a27cc584870d1329004608781db014e2ccc56881db021e029c08f8093011e2b9c0678aad27ae238447988e91086238c46d88cf0b0e114405d8011018a030c046948d0ef2476c8dd85e12dfe1134597813d09b21a7c4f98b09045a212c93488290982248434d890e823f043c0ed80a715ce183c56840cf821e076c0538ae7011e024c04680cf166621fc4ca811f11be1624568411f843a043c0ed80a7019e602459940cf821e076c0538ae7011e024ca09861111ce252c0678b271fda28743bd97e30f5e106c37c8fdd0375033e3778a90814f002404583eb014e3d442e68a9f0baa295455b8aed023e29e2053c5cd0baa0fac3eb808f0126077c0678a9b014e5732067c08b07d61f5c2e681dd1ea2101c47088f3011e033c5598a1f2e21033e307858901160fac2ea85cd03ba23a47a884071086238c46d808f011a2c244f78a85241625cc5369715019d077e0ee88e311b6277c4e889db0c1e56141b38a8483bb023c04993d722da2a6a0edc10f15fe2b740458fc9160a2afc04780930bca238c46785d50b9a2964013958315e5043e047808d021e06943b387d70012076c07785d50b9a2afc52c80272392261453d8b0923c25b8a0edc0090fae1d9c0ed9445239207744cd89790baa260408f897283bb180c300897c83b7101c3eb92e703b6077453886f3154d0776047808d028a2c2441f88cf0b46483c2ea80a7814e29d20edc9f913b627542ea89df023e27420eac8bf0a7107460468091201105c60d586030826022c0478093011a02443ed9591114e1d5c73f8e871c9e156c0b88f630212042c7d841bb93861bdc54841a595221bcc589410fa2261f440048407086a22ac56881bb132a06acbb88acb2812069420087c31eba043c36f834c837727cc047808d25ce510455641a18de61bd403781a90c121da40d08be9081a0744306912717ce18440dd41d180de1bd421d81a1177606a41e787750f2a24b4206917b178a18243b493550377563c5f941a180de06a43048769039e068421d918703760a5c81a9345003300644948ac5084d006616d83df14fe006437341bb8ebe163c2c888608353073c0d480270de634ac0dd8d8083531bcc0ea81d1039e068437a81db10e22f4c15481a883b707540dd86f517ca127c3f987490d8e1e6449788fd0d1e09d40e281a083b32ebc00b8c4883ab073c0d086f50de6349464c86c703b209d443581d483b307145f141d1839e10ec37a85bb034201bc21d86f3178a337c3f98587002e33ca0e7c43b039e172c0ec86f5190e24bc0ed81dd178a07445e341dd91c20684037843b0de6005c0e38cf283b7172c0ec81cf087633d40e88026838f4f840e3916c83b310ec0e781d78de633c20e7c5cb03421bd40e786c10de60f3c0eb82a91b09075e37a83cf0d82068480a82a91aed07560048c4483a31dcc9119634839f1bcc00481cf0f3224bc46686f503aa2eec5f18baf03a22f920eaca050341073e3cc892f119a073c6548d7d18a6362c0e8c35d134646ea0e7c7990dea24b48bd81cf03a203bc6119673188d))) (q (ReplayFast.packedGroup 6 0x6c1a28fed0876058e6c786ef1c0904fe00497428037006c237811f01ca04c63898b5b0435047e4dd8c168037079c08f840b1a460b540c4836f088a1f34bfd81490e3e4cfc00d411f850e0392062c0c51c1103de13a80bc819f171c0d040c58de6365a05dc0bb05d20bb475740bb9d2e0b9c74c40a989123d8c20740938d221c4400986ca81233dec7dc86a11f89023e2aa8876811b0b6c31394208117186c381900c80b31dbc110861d2a8100460088059125e04bc0628059125e45d40084059801202ec0458091002201642c680f7011a04c202cc091011e09d405d808b0022016422880bd002e02a43cb408f8126023c062c1d11405023e43a8093002259d4047806f13d5023e05d88e1011d02a647080110e8a1dd405440938176022c43a80910022163407b813122e227e2046c77315ad022e004808d0116267437a89ea811b022c04688e1107a024402c8451002200240af80ef033a005c4ef81c713c5023e048805908a2023c049801713be5de44f1408b811602ee05d86f50de626aa05dc9bd0dee2a02045c09110ea023402c8011081624b48bd8451011602ec00b92e7017a09d4b40837b06b650849f881b108361c1c4f487b50df22a9408f40bb80b200440468939112a21d404880bb04ea23bc05e876306b61d841be839f1a8d02ee0488875011a004420588e106f61d3405d86f314ea29e40e3886d14f502ee04780930bc62b82046c0bb14e202ec0628093011e23849eb883d01220164228808d14f200244ea8b09002e25e2062ca810dea26aa05dc6f301761bdc4de40bb817600244f540bb954e024c04788e127ae20f4048805908a202345848ae1002e2632048c09101761bcc54540bb8dda02460628b0c80b3058c008800f00b200440489203162d02460088091142a1dd402c816307a21e52048c01100b203dc050816301222c5a054c08f0126178c5074091914a543c542405982c624bc05d80090b1620f402c87db0022022c0478093011a02444f58aa71612263430181ab2b22393c45381710eae3a1c73f855b098e60548c080a905f23412062c6ef150102ee4978009017609d443a8fed002210ec50a967513d502ee4708011001e1f6c008808f01262b849eb8aa710b602f2053c5e7027d016600780118022016405d81ca80b302ec02c80a700122672053c0cf0176016405389b727ca20fc8e781a5018a267cc0385cd136101660538009034a01640bd80ef033a1f4caac883d13f230844ef417b814e05ec37a8af282f70694b4781bb019e4f944208893107e473c11482ef2ce9052e37a80f0818b5a3c0d240bf8c1e45b42c4877d09722eaa05dc1a50b9a02ec05381a50f9602fc3b380590c16502a05dc0bb014e02fc062814b004e17340d2414b95ba06940478093011a4f5c47488431612070c19780ee818b016405d898500b206943ea80bf13061d9c0478093281618144bc897d2b9e263205dc0bf034a016400880910c8603144b7899b1306102c30880bb12da0dbc0bd899105b64fc433b814a82f7004402c896f017e260c05d896d011e024ca0988e51216069404886d92d0e2a12062c011017e023c049808d018a2bb4524822911be162456b40c58012023c04980c527ca20ec8ec9413017e29e43798ae0818b02fc0d28011011e024c04689cd146a504c474884302f502fe06280bf039a02fc0d28059002200240428969139a072407740bf834a0044047808d03a6076c05f87cb03ba102c9738a31161205146fb41dd83a607740d280bf03934f941148843108223ec4498457083607220eec1a5017e02140ed81d3011e02340ef887910822c240ee41df810a601c0eec5cd004d02fe0ed81d3018a06940088a4903ba02fc58241dda7ca20fc8e798070b9a2aca0edc1a50fa603140ed840b002229240e980bf160a4f94973883f1566233c0a2920f15ad02fe20580bf0349076e0d28767010a1f2c0ed8a1308160754a0541db834a1f2c3b381db0c02502a0edc1d3034a1f2c3b380110816502c0ea89fd140e4f940a2883f119e483c50541d3818a069402c899b0f96102c97381d283ab38742f4964a83a70164062899b010a26140d28093011a25f44bc89810baa25ccb71849b0ad207520e6c00913f1072677c9610818b03140088163945a1bcc51e40c582c603140d280cf27ca20ec8bd81c90ece1f4ca0582a9150a1ddc0e6876106de4fcc37c960303a31bcc50a41cd85b607320e4c76705b61f4ca0582a9150a1ddc0e48761039b50849f885ed083653bc37341c9a7e609cc37c85eb2c06577450140cf80b2033a0bdcb090b9a28c20b1c1a5081602fc53d86f315e504e600480ee819f26343798978818b031420581a500b2033c4c887d3287617fc57d93e5107a308456640cf8dde1bb454040c5802229043778a2c80b3069400893ff07da016205dc421017501662e680588177023c049941325225f8a02cc059105a074c20680bb018a1d743c18785233204e40b180cf039104e62ea8138819f106c21083fd07fe2c1456b916f28be183c34040c580b2074c05d840d0ece033c20d80c50ebe1d84b3891df02f607264cf81bb8dea28520bdc421138e1bd458b4163941e108457640cf80b2002441681d30176175409c87cb02c6033c047809303ba077c47188e9239e22540bd86f713625b544d2417b93565a6c5014163811e) (q (ReplayFast.packedGroup 6 0x102c3ec836f05520b6c32685c31226588c20d8777155659fc3d840c381e203060d097c300dd012601f95591ba500fe00480c302f604bc4978875119a030401f804902e21684b1741718dda0302024c05d0182030c376963e807f0304061805d1532016c01f80c30b7e009c009801b00910306061801300ba00240b88b7d0182316a0b8c00900ba030c0b79629007e0174061801b2cca05c20b7c9cb2c5d034e0778dff2a81030e4dd805d007e002403780c301de009cb328b968187017403780c302de006c3e687130f82034c39c41738452546c2fe95968183016c01f801b0182599402485be82e3016c004801301de2d1c61980498f9a0122061c0c30e46118458d40c380ba02f40048c170e322c6c1b28ae92f7902ce0f5828c81370dd47e3409585b6103404a83051ece0d2414480b314fe026c06140b385b6103404a830505123d9c1a48097016502562068095015a02bc06180b3834e068c059405d80ba05ec00d80998e265344110405d9376305c01f805b0f9a106402e816480c75d44442403f807e006c031811f08960ed400d9397001210641b280ed015a0ce2031d3970c0e1f3c042817b0e260ec43e0815b0c620fe435f8247090e10344bf403f8132018c01f806f01af0024510403f817a02641da87cf010a006c01f4063817a02643e780850036035c1da803f888a1f0c1b7801b0012261c018803f0366166436e80631c39035e06b80bd04ea09f208cc06f04b5035e04c874e817f25dc00940998132062404c844b00364e5c1da87cf14a60de407640998f9e021400d817b07624e5ca6887130f8218c408c81e501ae298a00dc14102e2024400d809900121e2c3a8976b00de288204cc0090f06006c63f8209003705040b880990f16006c05f80e3ad261ca205fc78b0132006cb4987bc803705043ac87130dc6254404c80e301221e2c3c4876d0ea209d4005958f0a0e02143cb892f119a238405f801b272618341f78888817f1e5c49682790de61ef4342890117ca05cc5f3409982821c4c0488b5b0f060244042878902821d6438986e320661e2c4a8916f017e57542e180e303ce0e1425484b9220e46ec8ad869d11965a8caab8cd5013237c20a0c78b028205ee02d80e482831e0c48440e38f06038c6e9814102e237620a0c7830f12038c2e18091010a371c3c58cb11b7e002462e8dd30cd205cc439968281c702443e780090f161db43a88797125e21d40a08cad18b6038cb3a414181221f3c3c5806f0c0e1d448c3874e81c709d43a7800b230e02f2048c09100b6038c3b68797125e21d43c58141035232b4b3a82751b76238401380e50eb202f438986e30a0e45b45658dc282830244071878b03521c9a071c78b012206a40a0817b0f16016c072876d001203bc6368c330f2e24dc49c88f7112a2b2c0718b4682f702443c581a902821db4b328797125e21d4466801b159605d605e95af1699006e6c78175003505062c3878b00b603943b68797125e2334470859f02821d64004817b18ca1c4cc08417b8b0e05143c587590e261b8c28385e30bba45b43068cb9255622241ae94cc8283176402d80e5050e059a048c783121202443ac875d0e2625443718517045a5c644aa8a6b0c6a272444487a706fd02fe3c194731b11024611387830f12170c3c5876d2baa02446df8cbd06ba02fc42286691be102fe6c484a11be102463c195d50f1602446588ccf1992329c30780bf0b3a232c8ec916d10aa141c4bb8cda817f128466a40918f0602446ca876d0f061e242e182272baa08c4048866906ba183c9cc85070f0625dc48440918f06374c3d5809102f6135c11640918462089c1ae87832baa1e242e1878b0eda1d643078b0f045e08cc33986710e262544371916f0a0e40cc05f91db03ce051c0a0808903ba105404842339b4e183c1ae970d108a515c9cc422f8c4608bc9cc4231844e1e0caea87890b861db40138d9f046219a470b423186ba21142508e16845f19a43378e28845b1e0c2eb42278f06002463f820980121e0cba58783001231fc71081718eb24fd2092cb9d024a3802058c26d02ad016e609805b14220d3cbfc813b0fa210d41c780b102e22cc202dc7d100b6101c21a93bf017a0d54b6082510e41016e1aa822708123fb421d800902de08b4077820919961e4c49788752cea09d41f382cb0322016a116c7d10e823fb421d822702de10243c9893711ee1594327821d0161089e21a87f4820f172c083807081231a0c048414f829e2e141808b8a82db05b4a24820a84431f3439d87c30e4a1f0210dc12f2ebd083e5c48dec841b0c3c0e641e9ac064d542a7842106ba225443d826f08aa115cb3a91bd01fe07dc0f44125828a0492079cc0901e6307a105c16d0f9a03b458c873b06461f0a0b6c7cd0e3e05b49ca4209a9e226e2008c01126fd04b6008812c80ab004402a41fd80224d2a0fdc011247507e600885c081bb004406e41f180224aca093c011024d07be008923e83d300447d241e38022552a0f0c0111021077e00887e283bb00443ef41db802223e20e9c011102907460089252839b004492f41cba14a428c26e8f3e836f06dc1c341c9891a0a520e1c5850c2e2bf20ddc49f0b6a32d20d8c72b300d069637a8bc882f7031400d817b137e06766ca8e0682f7031400d81e70baa36320b8d3e7016104ee3e6813a8037) (ReplayFast.packedGroup 6 0xa204ec0230f3a1cea03ed51f263501de03a805100ee3b2404e8e8d00fa15f40118eb700ca1e7427c873b1d963b1404f854b26360154760407d80ea1da403e409d830601de7648e7300ea014404e85b71d8a13e42798076813b014403a809d0ece1da42eb84f909fe3b147a18ec2813b1da42bd807d895201de00e8ec309d23b2a03ace491e2638e4100805100ea135c27c84ff1c8a390c2db854b26c622a48d197af1e0638da03ac7670ed2175c03a87690ece175c2548e43070a00fc2bc801d0aca12d49ce919b00ee454c6b48013068501de050812f116213c203ac7690af6007425480b71c950146011968c808f1bdc0e64045804602ec72a8e5105ca394a020c0231d7e3aac18680fb00ca0f5c0c983e71dfe01dc74a8ed30ff207cc99181db1dda151c8cd8ee88047010400e804500460144023856104ba01d4721873501f101d6023809d057e3b1c0208023008e0afc2b0825d00a202bc00e404780a2008c0208735008e008c02080510e6a011400e84df00fa391a028c0450199008e0228023056a0acc720402380ea01043ce846500ea008c020801d0ece0144753834b0b861b1c60a4051818601143a9805101461b8c72580450082466c722801d0ed212a405a40a3808a004c72540758ea61d4435b80752d55014602280410ece1da402840758ea601048cd86e3008a1d9c3b482b51c96004c028c4a9070a390a022c041008a466c3ce834b08ca454c60b4045808200743b484a9006f01d405b80c68047010400e87530ea21da43b582e3004600c415d95df055a4fa426880c880470b8c0208037008a0144051934f004603c496b8e3481e30104051934f004613cc00e80f109d24b5c72f40f1a5ae3962051c0510082007405197990193032405bc0b505fa391205ac4db09c6390a051ce5f1cb6138c71a4051857e395c02892d6813b0ad402087530ea252b485f4045813a011403ec2bf1d8d011604e8037008a0b8c020801d00fa391c77084e31dd5027601b804505c6010400e91251dfa01f60848041016a02dc011935300821e743b38769181e175a022c0410ed2397402284a91cb10116020801d09ca397a01bc07d05c6010400e8769014603c401b84a9013a03e40228e4281f313a42728e46813b1da402087a3013a0b8c03e80a301e200dc02384a9063e00743a987510f4a1d9c15a82bf1d86044c1c293e9017a063426586da808f00743b48ee109ca12a476a4037808200743a987510ece1da401b80471daa13a472282b50d76044a078c0a301e23b9401bc31f00824d3c8cd90bf006e454c17040f1808200743d187a50ece1da477584a91dba139c1c28e4b08fa02f2051c041003a028c27184dd008e3b72051c0a3019b392c061c2bf1d95028e020801d0ed2136c26f80a309523b62051c041003a136c25a809d0f461d4c3a887a50ece1da43b580471c863a6c15a85d7031a198c35d8ea51cc607b47478699037a1fba023c041008d01f60208769095201f402087530ece1da41c280c30146466c37480131d420ba475a40c38082007426e82e30f461e943b38769070a02f406182e908fa38f2061c7a30f4a11f471f40a39d3a0ba4759407d9d360ba47584041aa3e0d5403e804101ca004c06640418146010203ec04100fa028e3ce80e901b20d5a03ec767069658e2020c5d11e5e1d4402083d70749010606a80e70112135c3d1875501460acc15c807d14b64e2410c82110bee010422480c28083086410884d71d2639ec7248eed1d523a7c74480f92576010412b87f90ff6200495f883110a222741cb839b01fa068413f9319250101f6078807c81fb1a24366407d8eae1e9499f87570f4a3b447248ea91d3e010412b83ff00fa517c3fc8e7b24863512061c7670185028e06a80e70f461d443ce87670eaa028c0b48a6518e617dc06180fc8147028c07880fd8eae1e9499f8ec881e31d443ab87a50f3a1d9c30687c507fe06bc061c15d0342014a051c0d501ce022426b93890432030c27c84ff1c8239cc7648ec51d86152c05140c3843208443d187550bee1d9c3b4876b1c823a347398ec91d023b1c07c92bb0c8a1fe43ff80ef004e20941c39245126606d4ac08124815f139476140478ed212a2022c4eb1db1007600e80c301c2273a00ec0f1003a1bcc697401d9142007414580c2803b03c4022801d0dda1452022c045008e007445080c30b9e03c437c86ed192a29840578cea808f079c5464045ad1e030a00ec10301861f4c45081e700120a2c099834b0b9e5a3c14487150e2e030c3b3940b08160b6c7b3844f003a042c02380fd008a2bda081c1c5114102be210835d0eee19a4a4f83ab128a251c4a6827b04ee1a2443a8923110223fc44a86a323ca048cbd2845708f616cc0f981fc815b02b4057864d06de2164a108f81034e12fa061c0f112f603c40f38a09020610ec061810d1141040e07881890de62d84504814b0312068c081812f035224bc1b781dd05b619342058913163e106c55589190df22cf20eec00901e22eb416e85c717a906a607886f311422d846958a09025e24e41b782db08b2337a081c1e7141206245b480f1025e24bc004820505ba15ac0d186ab1272225449b88f701421bcc2e382bd0ee629a46af822923da47fca5e864f04061854187810303c1068e504800f01e1062600488a102f710641b2869282e3)))) (q (q (ReplayFast.packedGroup 6 0x10e004804301de2e347008045006e00d401d4045acca009a021c19d008600dc01480c5007604bc496917b008a2e3c37a8b3b0c9a50fc5c14045825e24e444a893711ee08a48f6841b0c9a50941c64043806e00a4062801300861bb45c982291bc2565a021c03701ca04bc49b88f7171e08a4b0b403b806e008c0378cc2806f3fb401d803700de330c211801317b2380c36282a3003900de01b8e07006e365201dc009006e31c40378c6c806f174c2ea801d001217341f580370076318462b94ff18da31bcaac849f0b6a031201dc03b0086377466181b1171d010e2e68dc28077173401d86f505162fda01dc0372ab203141f585d5003a127c01d94b7083e1bd413a835d0dda2ef40e28cc680772e0c2da94ff172100de2e6800901de2e3466080270362376a01ac029006e1d64097892d22f624c41b78009006a305cb2d803b008e102c0284035817a09d4097892d22f624bc4708875006a25c40b38a1907921d342c48bb2806b102c32682db10c2110c220803526e100de0048037081600a4097892d22f624c41b78043008a596c02380518642506c95e84c90da6149c6c340478c3e383c6d44045806e102c014812f12720dbc050864d05b60aa420d8af10696109406c815b0df2220c02286f31c32347c22c8ba6808b028467f8b7901ea3682021c40b018a00ec32682db0836246437c815b06960364212403b8776058a01bc015005202f4097893711ee0dbc60b89711016059c01b87650b0628ac50c4037802a05dc01889870b361d7c13484bf17be252401d83d70b960e9400e84d100c20adc4c981cb0aca02943274029801200fc3e68029137611140a497fb0f160f1c38f80bd0b8e18e400a8601281610e2014c02300de039401f8ca10052093a011c39100de02f413a802300125a4c6194023801a00fc1c880e5004600a62e38a04804702f400680090062008c348839101ca1f343898131121a266439c939f00d50036006839100de02f413a80092d263202011c391001a039401180290552003401b897080830024640403780460e44072800d005220e456c919b0b9600fa014c09f072201bc5d08e27017e1c4c1108955097a141c3ac81170aa225446f68a6b0892219431a86311c0656cc709402388460e44006800900de32045a38c7b01ca008c0b980ee804727b4317400d872200340728023066a00a401b828f00821be407b83aa808310841c8806f0e761cf43ec80432c2601046f640439c2601068a994a72f6d00a61c880e500de00340048023066a2d1c63d903f0fb2583409c4023aeb24fec448400d8722008c3ba8029001a5d6437c889112624a4c3628b5b003900a60048421072201bc3ba8029003a1b14441894128061c1438181f701fe02f413a886b189a279c0234029866a4ca2011c4210eea01bc01486c5004600740048b47006e0a3c34b956d07560cd413a938c806f1084b67826f250900a603787750f2a24bc49c8875112a00a4b4b817500122d1a014c7750f2a24e444a842111061c0c3828b972a0a1154112821f15de1dd43ca892f10ea04e45f781cc804702f413a960b2d2608a409c4015813a008c0ca8014804700540448ecb003a00543b480291d8a136c01140298052007400a8561006e3b0c2728ec70222160201bc0150ed25572014c7670ed201442bd801d1d9612a476181130fee1c4400940238f723b0a00ac015006e00a401187a30f3a5a34994953d0aaa010439d40158eae00543d283fe802b00a400a85f30ab6084c01b80230f3a0a6c041857b050a147a00ac015012e00dc01480230f3a1d0439d857d0656023a00ac0290f4a1d5c02187530ea2011435d86e9013a00541fe40458ed200dc028857b0052008c3a987510f4a1e743b3876b00aa01d401f8c0d1636055c8b785c30042098c4a882ff25ae01145e18bfd17e230645dc835d094203ca03ac051006e15ec01485550eae1e9431f4055806e01442bd857d005215543d182a100aa171401487570f4a4cfa02ac7a30052155401b857b0afa008c3ce873b00821d443ab875502da085c1eb83c0808700dc27c805080831efc198810e806f00a43b3876900a219542eb402980521da4254805100ee00a40c9807d003a01d401b84e900aa3a543b48767003a1fdc32184e909ba010c011879d0e763b940c38e7d1e2206d405e82af0081015601487670ed2175a01bc7670ed2175c01b80550a9e151c76f80a91dad01560c98e8f006e15e42bf80231d72019403f8edf1dba027c02a8ecd066203b41088e83265e3b5c2ed8f6f031e398a03fc0230f3a0b3201bc037003901f601480751dda00743b484e909523b6a014c07700ea019402880230f3a135c2be84f909fe1cec0148ebd1db63b8c77680fb008611c49e2809f0ff21fec4009277104a21bc44e809300fa39ec0c781931cce3a4c08e85af03e624ecbf981df07223b443c085b304aa0d8c19882ab179e3aa4108830d04c23a240b0939913f501f60118ebd00fa3b4449d81831d2500a6011879d0e7613fc27c84d7030e063c0c980a301f600a403f809f0ffe2004437889d012602bc73c8e651d2224ec7678331179e08440db8e84815f01fc400886f24ee1fe407d80650a9608dc4ee8e6d1cd607dc49d8f411cea0e9c73740298f461e943ce8ee51dba39f401487328147008c75c8ebb1ce23984014c54b0b6e) (q (ReplayFast.packedGroup 6 0x240c60c40b780ba11441e58e1708ae22348bd92871be1017602e8e2d0f9a02dc20c8f1c80bb038c6f8805d1a3a002463f8e17019a0364943861719aa25145228875043a479409e916480bb180c02e40c18fb60302038cba5028a374c03885c71c2d01c65d281451ba6050c171822900e221e443a884111ee223c22b845b061e03c401b96ff1be103c658785cb1be21924327801d0c1a186430a85690ada0702038cba5028a374c09e8b1501e201c42e58909035a40d49a282db2d021f82078cba5028a374c48481ad050e37c413a8e2d2c8a1c72076c2f30d52579a071c5ff015e3c72064c36f018e5084056803703323d9c064921481b3385c0668df1250e253444a933518fe115c115821d081a036401b80e19be2162470b9287128a238430b971122d60664070860923d5038670b8df1250e252c47b8945119a185c3d58dd31f42574c0a3859d040e191a06cc0cd1be203642218e17250e253444a87ab0356119c259813d1f4103661b7806d30263e7401b40cd9e3a031448440c9911e2234470917b1c65031e0d5860305b6005c7bf977506b22b3a02ec41300b9031620d84210c9a3352061c40b10ea1bbc71481c510da09d4af28dd28183102c05b40bf801231fa058c1d71a15005600a80b0817700541b940b7802a558205ac01521dd02be00a81508153005448340a5802a5072051c015146d027e00a97c2813b0054bc44097802a502a043c0150ec9020e0ae81cf00a501ae8c5829e80a300540608018808b00540378e770341006602280191a16011400c8c8d0eea00740358d150f2e24b48ea892f11c2008c02880e502b2020c09580368107183c2c4916d2416141c8a98d1880d7011400c8051191a00544b080228033006402280510f9a08540144019803225c403580090106021c049c055125a24e48bd887d00fd021e21080ef2c263192041c01500d60114be1802280d71ca400cc04500a200640118cb9002a102c0118cd722f224b48bd806b079a332a00cc015008a0154496917b0032335c65c806b1cee332a035c0e5250e29f47f24019808a039400c801700d60aa4189406b8842005490f8e7700a500666b480450012039400c8795125a45ec00b8037010632040358c64810721ac7bb87f08033014402280e5274e002420d842127e232043b1837506ee44a400c8d4680d718848fb4051808a007400480510046097a028c03f00a216fc6198055125a45ec497806b0c9501460da803f00a2279c6138c81084245d4a47921f22fe24b449c81f70a9e45ec44a975901fe0c440fd967318c9014601f805100aa24b449c917b10fa1ca401f88f500ff55ecb49804b06ba1dd41d088952c163d24210921f299207a4bac91bd0a9e0c440fb869d052203fc0e9812727bd0146171803f00aa24bc496893922f621f444a806b195a2a8c6ea835d2f4a07a4bac96032c164d548de820105261c0c028406b919a039400b803705b6161c1e28da9194226bc3a193de80bb0054a074055a4063c7a022cc13017a09d421d805501c6011202ac045003a015460980bd04ea016c21d805d017a09d421d9203125e21d403595eb2cea332c6508cad0ad21524264803680d702f413a969316990176b498cd680ab0054bbb80150fba1044022843b00b6007440f87a90ffa002c01b827500aa1dbc02e8b7d2db62dc202ec0150fba10443d4800b04ea207c022843b2bd65a4c6564055974e37540438da8808b0f7421d8a2107ba10ec00e841100aa2f6463d921d125e24dc46688f7008a03bc6269787043a5c9a02ac3dd087631f2022c01508221f6c80180370876207c62683c518b500de02e804500aa343c035801d006e33cc2b48d0d00ea069202ec04500aa343c02e9559018a0114035801d00aa174c2e68d0d1a0e1cb42df407d87d6443c129406b8baa017202ac06b00a901de16d8f9f089e1234198815a80d701ac09f4075802a39da035ca1900aa0174aac80c500d601f433486f300ee10843bd835d006e01d43048d71038635fa03ec0550de601741dd80e11b2101de01b931500eb0174445803680d70174b47805500ba556406283ed00ea33042ea89ef0b9a007466281bb1955015602a85cd00b90156035805500ba370c03a8dfb0baa0074b4e8ddc80eb174c02e406b818a556402e405580aa330a02ec015006e01ac062819d00ba1824206958e80d70054022806b006e067402a8d0f19861084be18dfb2c263772035c01500aa067401b81a11cee286202acbb700aa2862030c2432c25015600480552d6205ec01b4055806e10641b286931c09011660980368077174400e4037807606742e980368087127c00e403b808a010c01d96651b861bcc6b84045971e1bcc5b64043801204fc636403b8b8e00de01d8009008a55640218c25018a00dc0778b45117a3182022c037007601145c78dfb2d1e330caac80c500a6221a022c03b2d1e011443a888f10e621f48bd803b2ab2031401b86f50de632741ae84210ef64d54b0197a5237a115c22a83a10a9e080418d805181fe0732022c6f3193a00ecaac80c52cea1a2402298070b9a0fb441b8db72299011601d83ed106e053c8a640378076173401b85bf006e010c644803716b2002461781452be2341a021d68f007700dc0218d0d1a26011468786f51792341c01d8037005219347fd80c4808b00dc68886ef19e5) (ReplayFast.packedGroup 6 0x3201dc00d007e002c6e6401380220024005816f0026003449a962880330f9c094801e8023004400f803f0016375455180190076340c020804581421dbc00f82e312320c1ca0187f10a9e07dc02f404188361934a5d403b8022007c14089d88023007c1c1801f2c6e002c681803f1baa1dbc55184d7004e00ec0978041126e36ec6e886ef11ee3f9430b9613284a1c048e181f50021010601f800b003e37546dd8fe514fa584a01dc03f0016375400680931959007e3a78041013e005c0228041027a014400f80e50d9e011c01f800b1ad2103401d821d046a5504306805328121d8c199403b801600fc3c88055126e23dc49788e1119a014409e9165006e020c01d8f350f1e013c324923d2631007e044824107ce065c1a8829d003e01aa023c00b007e0154496887d22f624e40068e19199601fc6098d14808b010409e803f009a011c6098044809b002c47a4047825e24e444a8167081a0dbc23389b5006d0116005864a8083005c005800d028a23c200bd5f3001b002c06b8045001600240068c3317b23fb405b400d85c6002400589e7002e2d1c020876f007e11440068c27014204bc49b8939189a23dc44a8047003a58dc0778dff01a6015c02c861b08b60834a8d4047825e24bc466800900161c9cb718c64808b00240058c7c808300fc0058040802f027c6098009007e002c0209203125a45ec0228c7d0016002461989ed002e1a4c01b80c3184d0116004800b144100ee01b80530bbe47a42b34039925a45ec49788e1007218848b586d329a500a6a128d82801f24c420c800b0642506c6c185091bdd002e379803b0016011c014840b008a01bc376886d001e33fc6788cfb00c233d2022c03b001600a4023809f019605fc0d08cf50162011467f8cf906de3f9403186fb19ea28a401b8121025900a601d805b0051011e01d8451008e00a600584950051011e02680450076002c205886d0076002c6c58da103420dbc3b98795125e238449c808b006e018c5bc845905b6011a045c00b038e383a031c58f0531017e07f8062809b00ec005840b10da0134022808b0076002c22880e500be4a4c49b88f7125e238420d954703321bb46c38d9d2536185c01b91ff29aa2dd202fc00b0f56022c20d95471df6017a045c6ed1b0e584c6ce404d808a00ec00580cf0c9a106c18388830df23da40af804d006e570cb87404d86de2b4c052808d2d0202f2022c03b0142033a01dc00b008a002401d804d0dda02b4379808b1af102b601f816a80770134059803f0de602b401d8c52815b02cc376804d007658bc045c7d90016102c1b7864d0836110c2208919155659fa01dc0a1025e24bc13a874b093e00ea026c12f125e1bb400788cd10ea00fc00580c50de6022c67f8c2b19ea33ec2d0804d16a5022e0598275014204bc49780c50de600fc37688cd10ea002c0458a9718a636cc2d0837b16f21d1c056864d0f923d9a045c00f01660314066876f016609d4050812f125e031437986ed001624e444a893711ee233443a80d90b420dec3a58b7512ea2dbc1b0835f0946126432682a900ae106c5b987f11232115c0458311044607ba06cc36f01de58bc7e98b42819b09d40058419025e1bcc37682e306de0334077962f136a0762066c36f00161064097892f0de624e444a887506f61af43a6813d08ce00dc19089110c223602062c00f016609d4376800b0b7e009c379812f125e21d449c80a1007e29cc6228d7d1af20dec1ad864d05b6106c22c95c316d6031c01b40b3816612a405083d72276031400580b3003a127437681c51af1031605080b30952007424f83d7227502ce005834b1835004600881012a81002e007800a814b40040cf40638622073201cc92d23aa45ec49788e129a61884031831d2435002e01c800b0179018e2c4844d241606e48b5400b8016171c004803104ea00e4037812f125e11a435e8035027a041a01cc0390017002c46b4039881a05642e381a1025600e40d0812f006e0dbc37a8f290de60c845f2403986de018a005c009001611a4037812f125e233443a86f50de6168459c400b881a02cc01c800b0c06031401b40398072103405240398b3600fc012840d03421bd460b812f126e24e447b8895018a00dc0d5814d098e026c01c81550c76119c10e8bcb17a2509405840c583420dbc097859b007e3ca44da89048167002405980371e6e0312059c40d0356180c13380b2818b10342cd803f182e3ca404f85a50342241410d836f1369030e64080ef0842572a05fc5cb00a102de151805080e3126c00e405d9e3a234c0048c7f1be201c468e8fed19aa0d7402e8281006e0b6c06c8e2d0ef2385c04e86f90dce141c9f9866706d902762c48d29291a25140cc88e1047629fa02ec0d900b901c605f8f1d00e202bc06186051ba501c604e807111a60b6c5d280d9016e00dc2288e2d1c2e3eb41e58887037e33540cc8ac08187234c06c8e2d018a0b6c04e8ba5016e00dc6d380c305522514b10874302e21ad466a409d881a036405b80371c5a37c42898779019a1ecc4a6889508ae115410e80ff013a0382066c0d9019a38b206cc90901b2369c5028f3881b3021478e82871211017605b8d1d080e017478e89090fb60d3c16d819a816f38b4071845100ba385c1e580b70836108466a836f001231fc06c80711e39036602e8ba501da))) (q (ReplayFast.packedGroup 6 0x47bcad8403f80061f4c70c803f0026386c3c296e6807f000c2e680031c32009c02183ed086d006600c85fb0006173c4f794951bae00940099140807b1754001403b80761bcc001968f193100ee01b80030b7e08a4a82888d22f6041201cc35d0efe010c3348072806f000c01a840700f900d6b478002806700f4013400d80360032018c7770ef2083a014c5d30005008e00189ef08ca4502010c5cd0005005e00580172281007e1078ccd0c2e336200bc0332279003e0998003800600e2005c00b006200dc7ca400b806a3e62001c00b0076005c001840b05b6003c06a8178801f3f7438a930f0746294c7b382db1f3e0ddc205840107be0354055905f003e2a1a006c00f0041000e00586ed00060254014400380ea002c01d8003001e10340114003881a000c006802385b6005c20040038332011c0058041004600ec308801705520f7c7ee864d007e141c37c80032bfa504a023c04f0015011602189d2806b00d48a4401d89da007201bc4df003900d6270801c806713ac00e403189c60072017c4e5003900b626d801c805713a400e402589720072010c5f7006d007e28c80368037180c01b401980923752008c06703f9001600887cd000a58aa00ac4fd26b1004600284bd182d0016008811f0022001401287cd00560054ba6815706ea006422480b9132d006601287cd02ae00bc1108735160e45bc105955900410056002802b028100460028025081600443ae878b00662172008c015027622e42058005004a026411080110e6a45bc58382fe802b02d40028025003e1f3430182150036059400a4005804a007c3e68009000a036c06a80e90892006450280b5005a00d401897512df21d8c3ae87610f861cd4281939d09fe0b142498e1e80630064002801f00625be400f8a050b920032018c01f000a112400c80b50f9a006c3e286350c150066aac801912aa003200cc00501b600644c7800c80330014224873510ca036c110875d267e1e9c06a80e7011e101400f80910c6a1d6c00c800912ee0b7c8c4872f2b5a16b200cc005003e140cb7c4005803e0014ba680910b96269a002c01f0f9a00645e78045182e02d40239795022a042c0888051001a00943e687830f3658449ac8053009a00142f4803080a71f3400f80a929490146aac8016809b58a4b294005803a0134254818f000901362d485a70009011e3e68a0d0e6a263c00b87c6808b25544bb81171bd500c60d99177026e00c200cc8b92ab2002c37a8018806b029cb2040318cfe021a015c02522de1f344a887590cfa055a010c0210f9a1d0496b8025007e002c2be801d0d8601ec3798030804b00942ea8b1b29a2011401a40259636037c00f80d10b021c64adc401f8ba6002c01d801f010a0a1a00fc5d30071005e0068051140a014420d804d008e2b4c1b7800b0de6009401180170056185c38e80c9003d011e0238051009a5dbc205834b038a0a24a6b84250016014c06386f300561ac401b8023002e1be404e40558ad20072029c377097501461a58051013e102c3ec83292c9e299c3a040518696011c335404d8502014402685d680a305fc20883e7008e062a027c6f3002d01360268047808e0b6c014404d809a10441a787db0606013c21280a300f1013e02680470052533c1d1811b0fca54b4373867b018215dc28d404da99e0d3c3ed8180808f1bb400540458dde00a601480418de6002e005805c807f002c2e1403b8016236201cc00b1e3900d60058a928063002c5f8402b80163622014c00b1b6100960058cfc8047002c6cf401f80162dda00cc00b1389005e0058db480271b0c00e40118f1611140a483c70fea1f341b7840b2a8a02d496581d5017606ca006c9090017005c05e8019001a02fc097892f10ea20f40508011001609d400980170012007c09e82d907020f5c1328b4718662ed409c911d05d6579a00fc009002600c400681070022005c01a800c8027004c011840b001a0144585836f002e02f41448283002202bc04b8035011a007a011c011001a005c02886050c0200d200fc017001600440068051025e24dc47b801d00121f6401a88672cb61834aec864916e208a467b40198b8e003200bc0170032004c4dd8050802f00640088025003e00dc00980510d2604bc49b88f7003a002c011805302ce25c4aec801680475d8c006401f801a004c028836f081a163c052806d29aa06ac235802b1352110452f919b0136054ca9182ce8033003400980510c1200642c7801f06de0a640578c16803f003424a8c16803300dc006801300a2028400e800b182e12545c080170dde37bc090809f2cb5005e028812f003a002c01c8d828027172c0064011801a3fb405f400f835600da006c011003204bc49788cd10ea0f5c00f800d0076003c2ce874d007e0dea007c0190076022400880130046005c09e83d70052065ca61800e807f0d2c13a94f8805300640098023025e24dc47b803f043a00a4097893711ee007c00586ef0a62193c70a8af50d2500a60058da90052366201dc02313b1003e097801f007e002c349836f22ca00dcb2d800f1701008e0098075003d00660098019004609d407281c5003d008e072801f0832003401f800b2d26015450b892f10ea0dec063835b00ed004e00c80130022007c005803b004601044c48b5d04860112020c0a1126a0032011c0230232) (q (ReplayFast.packedGroup 5 0x4c2b2801c802b45ecaf681e8801b1bcc6c0400b807a00140018043000200840248007041e004c21b4007800e125a001c00500920004018803d0052000c65c8cd11996009430b911100e23282001c00500920004018803d0052002400180ef18f6319401286172ce64a34b0f40038002000c3ad8005007a00a401087ab00b2183400580571e9e0034019400b8c22185c6c183e1008230145c3801b00a9001601480210002009c027801500161c9c0028dba8017013c0048421002e002c2b2800f1761005e02786f500b2184430b801700762fd2002c61700b100060028d5d0042000466b86f31951000601e801900b600a401e95f1028a0d7402980250efa01240228ba70046000400d840d008d00061d7803f227e444485f802f0001008e003802280b7002464086f318a5014e01e8005009200a40048cd91c4e320c59180211bae083c2c280430dda167471788d510f6001cb3b9675183a09d400780531e5a5be41d1405986ba1084b84956f073a0cea02bcccb2be2379201fc60f0c4200fa026c04f008601c40264003a40e000a02ac88b0005014e2e78002806f00dc68b4051806e02c2027c0370b7d013601b8cf6809700dc68a402d806e30d2015c0371865007e01b8c8a802f000c37a86f30fa62f8c5b5801b012d005665686f3193100461f6800280170dac62a40078fa6000a000c0030baa000cb47800313de000c01b804d030a42040c890c703e64524aac8011224200b402580150002174c00584d3228a44f42a286991e12007c0034011800600442e682bb1f2a452400b802b226e1204aef404b806e000c29d9121009644b48df848c809700b400a8001061a01a402581db03a61fe418c9081030a05f40c18f95209e3d14863404b83fe07d48408183218d00b622380ff0322431a003c01500020c340f181d1000e11b40f881851f290056001803700220ac47ca8065002a1a4415282ad2242111caac9149002e00ac352913722960974290848d228e07e4896401580065a3c15880eb002d004600189ef2d1e01340c2818d0322420482790c703e60474008804f056a4482008c003006e01340c29081031a413c08e90e70096064486381f32d1e00142e9800104ae002c8a28015227a11e406e8011225a007e2db81c9228d00560018037000201340c291492d1e27bc00285d3292a0054269914b228e123434b846d003d002e001919b227a17348a4800b005a0204a1b9136809f000c07f90e7009645242e6916f01d6446489e8259061600b41c59137228a5b5ca1c832d203e04d4896404d80063e542e69149005612a489b404993de000a023d43b00050106038805513ca) (ReplayFast.packedGroup 2 0x4401a800500920004018803d0052008400180510012001c01b804b0072007a003c04d000d002600480ef005a00ac30b802500864442001c005000200f401480090006010c00580ef000e1bcc623400b807a00140018043000200a4024800b001a16148dd88d11196235437a88af002a2efc6668c91001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40217 : (runProg 6 (evenMask 217) (s40217,get4 s40217 0) p40217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h114 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6950,(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R Z4325 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5277 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2380 126),Z5821,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3575,(R Z7252 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z890 u20 20),(R (R Z4531 u102 102) u114 114),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5407 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,(R Z6254 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z343 7),Z3789,(R (R Z7595 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),Z4668,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z1859 108),Z5610,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2840,Z6725,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z578 76),(R Z4087 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5017,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2078 u102 102),(R (R Z5718 u102 102) u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3034 57),Z6820,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3415,Z7002,(R u65 Z22 65)⟩,⟨Z762,Z4366,Z762,Z762⟩,⟨Z1560,Z5309,Z1560,Z1560⟩,⟨Z2413,Z5852,Z2413,Z2413⟩⟩,⟨⟨Z267,Z3641,Z7347,Z267⟩,⟨(R u84 Z948 84),Z4562,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,(R (R Z5458 u102 102) u114 114),Z1729,Z1729⟩,⟨Z2632,(R Z6394 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7692 u28 28),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),Z4706,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1922 u102 102),Z5648,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2860 120),Z6753,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z625 u29 29),Z4203,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1365 u28 28),(R Z5042 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5737 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6851,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,Z7074,(R u1 Z38 1)⟩,⟨(R u76 Z796 76),Z4455,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u93 Z1590 93),(R Z5357 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2453 u107 107),(R Z5990 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z3689,Z7437,(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),(R Z4596 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨Z2668,(R Z6534 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z450,Z3880,(R (R Z7752 u28 28) u116 116),Z450⟩,⟨(R u120 Z1212 120),Z4932,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6770,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4246,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1390,(R Z5216 u114 114),Z1390,Z1390⟩,⟨(R Z2214 u44 44),Z5761,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3258 u125 125),(R Z6881 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R Z7156 u116 116),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4497,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1640,(R Z5382 u107 107),Z1640,Z1640⟩,⟨(R u108 Z2497 108),Z6126,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3735,Z7513,(R u71 Z327 71)⟩,⟨Z1072,(R Z4627 u114 114),Z1072,Z1072⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨Z2764,Z6634,Z2764,Z2764⟩⟩,⟨⟨Z484,Z3947,(R Z7817 u116 116),Z484⟩,⟨(R u57 Z1245 57),(R Z4991 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),(R Z5693 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z696,Z4282,Z696,Z696⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5256,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5792 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,Z6898,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R Z6972 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4334 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5283 u107 107),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2393 126),(R Z5827 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3611,Z7262,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z902 84),(R Z4537 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z5435,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2573 54),Z6282,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3799,Z7613,(R u71 Z363 71)⟩,⟨Z1129,(R Z4675 u114 114),Z1129,Z1129⟩,⟨Z1879,(R Z5618 u107 107),Z1879,Z1879⟩,⟨(R Z2847 u56 56),Z6733,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4097 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1337,(R Z5024 u107 107),Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z6831,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3425,Z7019,(R u65 Z26 65)⟩,⟨Z774,(R Z4425 u102 102),Z774,Z774⟩,⟨(R Z1577 u29 29),Z5322,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2429,(R Z5858 u114 114),Z2429,Z2429⟩⟩,⟨⟨Z271,Z3647,Z7364,Z271⟩,⟨Z961,Z4570,Z961,Z961⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5463 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2652,Z6438,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z415 65),Z3841,Z7715,(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z4716,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,(R Z5655 u102 102),Z1928,Z1928⟩,⟨Z2866,Z6757,Z2866,Z2866⟩⟩,⟨⟨Z632,(R Z4210 u102 102),Z632,Z632⟩,⟨Z1373,Z5052,Z1373,Z1373⟩,⟨(R u108 Z2175 108),(R (R Z5742 u102 102) u114 114),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6857,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,Z7104,(R u1 Z42 1)⟩,⟨Z800,Z4467,Z800,Z800⟩,⟨(R u93 Z1595 93),(R Z5365 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6018,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3696,(R Z7450 u28 28),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4602 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1797,Z5486,Z1797,Z1797⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6558 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R Z461 u12 12),Z3884,(R (R Z7761 u28 28) u116 116),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),Z4947,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1993 7),(R (R Z5674 u107 107) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6776,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,Z4254,Z680,Z680⟩,⟨Z1421,Z5239,Z1421,Z1421⟩,⟨(R u108 Z2282 108),(R Z5768 u114 114),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3263 u125 125),Z6885,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R Z7178 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),Z4509,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,(R Z5389 u107 107),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R Z6162 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3741,(R (R Z7529 u28 28) u116 116),(R u71 Z331 71)⟩,⟨Z1082,Z4644,Z1082,Z1082⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6666 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z509,Z4059,(R Z7852 u116 116),Z509⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5001,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2041,Z5698,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6806,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z702,(R Z4290 u114 114),Z702,Z702⟩,⟨(R u84 Z1438 84),(R Z5261 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2325,(R Z5798 u107 107),Z2325,Z2325⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3382,(R Z6980 u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4342,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),(R Z5292 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z5837,Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3616,(R Z7276 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,(R Z4547 u102 102),Z932,Z932⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6322,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z367 71),Z3808,Z7634,(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z4686 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1897,Z5628,Z1897,Z1897⟩,⟨(R u120 Z2852 120),Z6743,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4107,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5727 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,Z7026,(R u65 Z30 65)⟩,⟨Z782,Z4431,Z782,Z782⟩,⟨(R u93 Z1581 93),Z5345,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2437,Z5868,Z2437,Z2437⟩⟩,⟨⟨Z294,Z3658,Z7404,Z294⟩,⟨(R u84 Z999 84),Z4586,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5471,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2658,Z6462,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R (R Z7739 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z4730,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u54 Z1936 54),(R Z5659 u102 102),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u120 Z2912 120),(R Z6762 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u93 Z644 93),Z4215,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1378,Z5198,Z1378,Z1378⟩,⟨Z2202,(R Z5748 u102 102),Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),Z6862,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R (R Z7135 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z804,(R Z4478 u107 107),Z804,Z804⟩,⟨Z1606,(R Z5369 u102 102),Z1606,Z1606⟩,⟨(R u108 Z2481 108),Z6046,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3712,Z7469,(R u71 Z318 71)⟩,⟨Z1046,(R Z4615 u107 107),Z1046,Z1046⟩,⟨(R Z1815 u107 107),(R Z5494 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u54 Z2720 54),Z6590,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u76 Z470 76),Z3911,Z7777,(R u76 Z470 76)⟩,⟨(R u120 Z1224 120),Z4979,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z6783 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z686,Z4267,Z686,Z686⟩,⟨(R u84 Z1425 84),Z5246,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5775 u114 114),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u126 Z3294 126),Z6889,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3551,Z7189,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),(R Z4515 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6190,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3758,(R Z7568 u28 28),(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),(R Z4650 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1843 u44 44),(R (R Z5599 u102 102) u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6714,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,⟨(R u121 Z1276 121),(R (R Z5006 u102 102) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),(R Z5709 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z6810,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1476 93),(R Z5266 u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2334,(R (R Z5805 u107 107) u114 114),Z2334,Z2334⟩,⟨Z3333,Z6924,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R Z6990 u116 116),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),Z4350,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),(R Z5301 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,(R Z5842 u114 114),Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3627,Z7300,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),(R Z4554 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1720,(R Z5454 u102 102),Z1720,Z1720⟩,⟨Z2623,Z6358,Z2623,Z2623⟩⟩,⟨⟨Z386,Z3823,(R Z7647 u28 28),Z386⟩,⟨(R u7 Z1146 7),Z4694,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,(R Z5638 u114 114),Z1914,Z1914⟩,⟨(R u120 Z2856 120),Z6749,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,⟨Z1358,Z5037,Z1358,Z1358⟩,⟨(R Z2131 u107 107),(R (R Z5732 u102 102) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,(R Z7058 u28 28),(R u65 Z34 65)⟩,⟨Z788,Z4443,Z788,Z788⟩,⟨Z1585,(R Z5352 u102 102),Z1585,Z1585⟩,⟨(R Z2449 u107 107),Z5962,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R Z298 u102 102),Z3666,Z7418,(R Z298 u102 102)⟩,⟨(R u84 Z1007 84),(R Z4592 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,(R (R Z5475 u107 107) u114 114),Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6502,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3864,(R Z7745 u28 28),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R Z4926 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1946 u46 46),Z5665,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6766,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z654,Z4228,Z654,Z654⟩,⟨Z1386,Z5206,Z1386,Z1386⟩,⟨Z2208,(R Z5754 u107 107),Z2208,Z2208⟩,⟨Z3254,(R Z6867 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R Z7150 u116 116),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z4487,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5375,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6070,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3718,(R Z7491 u28 28),(R u71 Z322 71)⟩,⟨Z1056,(R Z4620 u107 107),Z1056,Z1056⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6610,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z479 76),(R Z3931 u102 102),(R Z7801 u116 116),(R u76 Z479 76)⟩,⟨(R u120 Z1228 120),Z4983,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2016 71),(R Z5687 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6790,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z691,Z4274,Z691,Z691⟩,⟨(R u84 Z1429 84),Z5251,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z5784,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6893,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3569,Z7199,(R Z163 u12 12)⟩,⟨Z882,(R Z4523 u102 102),Z882,Z882⟩,⟨(R u1 Z1672 1),Z5402,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6206,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3763,(R Z7590 u28 28),(R u7 Z339 7)⟩,⟨Z1108,Z4658,Z1108,Z1108⟩,⟨(R u108 Z1849 108),(R Z5603 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2825,Z6718,Z2825,Z2825⟩⟩,⟨⟨(R Z545 u107 107),(R Z4079 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,(R Z5011 u102 102),Z1288,Z1288⟩,⟨(R u120 Z2064 120),(R Z5713 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3030 57),Z6815,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4311,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1487 93),Z5270,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2345 u125 125),(R Z5816 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R Z6957 u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R Z4327 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5278 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2384 126),(R Z5823 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3579,(R Z7254 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z891 84),(R (R Z4532 u102 102) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5411,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2566 54),Z6262,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z344 7),Z3793,(R Z7596 u28 28),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),Z4670,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z1862 108),(R Z5611 u114 114),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2842,Z6728,Z2842,Z2842⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4091,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1326,(R Z5021 u107 107),Z1326,Z1326⟩,⟨Z2083,(R (R (R Z5719 u102 102) u107 107) u114 114),Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z6822,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3417,Z7003,(R u65 Z23 65)⟩,⟨Z768,Z4367,Z768,Z768⟩,⟨Z1562,(R Z5316 u102 102),Z1562,Z1562⟩,⟨Z2417,(R Z5853 u114 114),Z2417,Z2417⟩⟩,⟨⟨Z268,Z3642,(R Z7354 u28 28),Z268⟩,⟨(R u84 Z950 84),(R Z4565 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1732,(R Z5459 u102 102),Z1732,Z1732⟩,⟨Z2634,(R Z6410 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z3835,(R Z7694 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),Z4708,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,Z5649,Z1923,Z1923⟩,⟨Z2862,(R Z6754 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u93 Z628 93),Z4206,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1368,(R Z5043 u114 114),Z1368,Z1368⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5738 u102 102) u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6853,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z7075,(R u1 Z39 1)⟩,⟨(R u76 Z797 76),Z4462,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u93 Z1591 93),Z5362,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),Z3690,(R Z7445 u28 28),(R u7 Z308 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4597 u107 107) u114 114),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1790,(R Z5482 u114 114),Z1790,Z1790⟩,⟨Z2669,(R Z6538 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z457,Z3881,(R Z7753 u28 28),Z457⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4941 u102 102),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1987 7),Z5671,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4247,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1391,Z5220,Z1391,Z1391⟩,⟨(R u108 Z2279 108),(R Z5762 u114 114),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3259 u125 125),Z6882,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R Z7165 u116 116),Z88⟩,⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,(R Z5383 u107 107),Z1653,Z1653⟩,⟨(R u108 Z2498 108),Z6138,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3737,Z7514,(R u71 Z328 71)⟩,⟨Z1076,Z4630,Z1076,Z1076⟩,⟨Z1828,(R Z5589 u107 107),Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z6642,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z485,Z3955,(R Z7825 u116 116),Z485⟩,⟨(R u57 Z1250 57),Z4992,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2023 71),(R Z5694 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6800,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z699,Z4283,Z699,Z699⟩,⟨(R u84 Z1435 84),(R Z5258 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5794 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,(R Z6899 u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z6973,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R Z4335 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5285,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2396 u102 102),Z5831,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z194,Z3613,Z7267,Z194⟩,⟨(R u84 Z904 84),(R Z4539 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1700 65),Z5436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6294,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z364 71),Z3800,Z7615,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z4676 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1893,(R (R Z5619 u107 107) u114 114),Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R Z6738 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4098 u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1338,(R Z5028 u107 107),Z1338,Z1338⟩,⟨(R u57 Z2097 57),(R (R Z5724 u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3057 121),Z6832,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,(R Z7020 u116 116),(R u65 Z27 65)⟩,⟨Z778,(R Z4426 u102 102),Z778,Z778⟩,⟨Z1578,(R Z5341 u102 102),Z1578,Z1578⟩,⟨Z2430,(R Z5859 u114 114),Z2430,Z2430⟩⟩,⟨⟨Z285,Z3649,Z7367,Z285⟩,⟨Z969,Z4582,Z969,Z969⟩,⟨(R Z1760 u102 102),Z5465,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2655,(R Z6442 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R Z7734 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z4717,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1930 54),(R Z5656 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2868,Z6758,Z2868,Z2868⟩⟩,⟨⟨(R u93 Z635 93),(R Z4211 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1374,Z5053,Z1374,Z1374⟩,⟨(R u108 Z2177 108),(R Z5743 u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3211,Z6858,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,(R Z7129 u28 28),(R u1 Z43 1)⟩,⟨(R u76 Z801 76),(R Z4470 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1597,(R Z5366 u102 102),Z1597,Z1597⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6022 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3707,Z7454,(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4606 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1803,(R Z5488 u114 114),Z1803,Z1803⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6562 u28 28) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z462 u12 12),Z3885,(R Z7762 u28 28),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4955 u102 102),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1995 7),(R Z5675 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6779,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z682,Z4262,Z682,Z682⟩,⟨(R u84 Z1422 84),Z5240,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5769,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3291 126),Z6886,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,Z7179,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,Z5390,Z1657,Z1657⟩,⟨(R u57 Z2512 57),Z6174,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3753,Z7545,(R u71 Z332 71)⟩,⟨(R u54 Z1086 54),Z4646,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1837,Z5594,Z1837,Z1837⟩,⟨(R Z2771 u125 125),(R Z6682 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,⟨(R u121 Z1270 121),(R Z5002 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2045,Z5701,Z2045,Z2045⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z703,(R Z4291 u114 114),Z703,Z703⟩,⟨(R u76 Z1439 76),(R (R Z5262 u102 102) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2326,(R Z5800 u107 107),Z2326,Z2326⟩,⟨Z3325,Z6910,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R Z6982 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4343,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),Z5294,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2405,(R Z5838 u114 114),Z2405,Z2405⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3618,(R Z7285 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z4548 u102 102),Z935,Z935⟩,⟨Z1706,(R Z5448 u114 114),Z1706,Z1706⟩,⟨Z2614,Z6338,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z368 71),Z3809,Z7636,(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z4687 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,Z5630,Z1908,Z1908⟩,⟨(R u120 Z2853 120),Z6745,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4114,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1352,Z5032,Z1352,Z1352⟩,⟨(R u121 Z2119 121),(R Z5728 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,Z7038,(R u65 Z31 65)⟩,⟨(R Z783 u12 12),(R Z4434 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u93 Z1582 93),(R Z5346 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2441,Z5871,Z2441,Z2441⟩⟩,⟨⟨(R Z295 u102 102),Z3661,Z7406,(R Z295 u102 102)⟩,⟨(R u84 Z1001 84),Z4587,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5472,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2659,Z6466,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R Z7741 u28 28),(R u65 Z427 65)⟩,⟨Z1177,Z4731,Z1177,Z1177⟩,⟨Z1937,(R Z5661 u102 102),Z1937,Z1937⟩,⟨(R u120 Z2913 120),Z6763,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z647,Z4223,Z647,Z647⟩,⟨Z1379,(R Z5199 u107 107),Z1379,Z1379⟩,⟨Z2204,(R Z5749 u102 102),Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),Z6863,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7137,(R u65 Z64 65)⟩,⟨Z808,Z4482,Z808,Z808⟩,⟨Z1614,(R Z5372 u102 102),Z1614,Z1614⟩,⟨Z2482,Z6054,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z319 71),Z3713,Z7471,(R u71 Z319 71)⟩,⟨(R Z1049 u29 29),(R Z4616 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1816 u107 107),(R Z5495 u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u54 Z2722 54),(R Z6594 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z473,Z3915,Z7779,Z473⟩,⟨(R u84 Z1225 84),(R Z4980 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2010 71),(R Z5681 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z6785,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z687,(R Z4270 u102 102),Z687,Z687⟩,⟨(R u76 Z1426 76),(R Z5247 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5777 u114 114),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6890,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R Z7192 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),(R Z4516 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5396,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z6194 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3759,(R Z7578 u28 28),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),(R Z4651 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1845,(R Z5600 u102 102),Z1845,Z1845⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6715,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u76 Z520 76),Z4075,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),(R Z5007 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u56 56),(R Z5710 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),Z6811,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4307,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1481 93),(R Z5267 u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2336,(R (R Z5806 u107 107) u114 114),Z2336,Z2336⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R Z6993 u28 28),(R u65 Z19 65)⟩,⟨Z754,Z4362,Z754,Z754⟩,⟨Z1553,(R Z5302 u114 114),Z1553,Z1553⟩,⟨Z2409,Z5846,Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3632,Z7301,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),(R Z4555 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1723,(R (R Z5455 u102 102) u107 107),Z1723,Z1723⟩,⟨Z2625,Z6370,Z2625,Z2625⟩⟩,⟨⟨Z387,Z3824,(R Z7649 u28 28),Z387⟩,⟨(R u7 Z1148 7),Z4696,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1919 u102 102),(R Z5639 u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2857 120),Z6750,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z620 u29 29),Z4119,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1361,Z5038,Z1361,Z1361⟩,⟨Z2136,(R Z5733 u102 102),Z2136,Z2136⟩,⟨(R Z3119 u116 116),(R Z6847 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7060,Z35⟩,⟨(R u76 Z790 76),(R Z4446 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1586,Z5353,Z1586,Z1586⟩,⟨(R Z2450 u107 107),Z5970,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),Z3668,Z7420,(R u7 Z302 7)⟩,⟨(R u84 Z1008 84),(R Z4593 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1779,(R Z5476 u107 107),Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6506,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z436,Z3866,(R (R Z7746 u28 28) u116 116),Z436⟩,⟨(R (R Z1205 u20 20) u56 56),Z4929,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1977,(R Z5666 u114 114),Z1977,Z1977⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6767,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z657,(R Z4229 u114 114),Z657,Z657⟩,⟨Z1387,(R Z5211 u102 102),Z1387,Z1387⟩,⟨(R Z2210 u44 44),(R (R Z5755 u107 107) u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3255,Z6868,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7151,(R u65 Z68 65)⟩,⟨(R u1 Z821 1),(R Z4490 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5376 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6074,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z324 71),Z3719,(R Z7502 u28 28),(R u71 Z324 71)⟩,⟨(R u93 Z1058 93),Z4622,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1821,Z5504,Z1821,Z1821⟩,⟨Z2757,Z6618,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z480 76),Z3935,Z7802,(R u76 Z480 76)⟩,⟨Z1235,Z4984,Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z5688,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6791 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z692,Z4275,Z692,Z692⟩,⟨(R u76 Z1430 76),(R Z5252 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R Z5789 u107 107),Z2310,Z2310⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6894,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3570,(R Z7200 u116 116),(R Z164 u20 20)⟩,⟨Z884,(R Z4527 u102 102),Z884,Z884⟩,⟨(R u1 Z1674 1),(R Z5403 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),Z6222,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3764,(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨Z1114,Z4659,Z1114,Z1114⟩,⟨Z1851,(R Z5604 u102 102),Z1851,Z1851⟩,⟨Z2836,Z6719,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z573 76),Z4082,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5014,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2073 120),(R Z5715 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3031 57),(R Z6816 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4318,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1490 93),(R Z5271 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2346 u125 125),(R Z5817 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z6961 u28 28),(R u1 Z5 1)⟩,⟨Z728,Z4330,Z728,Z728⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5279 u107 107) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2386 126),(R Z5824 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u76 Z185 76),Z3606,(R (R Z7255 u28 28) u116 116),(R u76 Z185 76)⟩,⟨(R u84 Z892 84),(R Z4535 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),(R Z5432 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2567 54),Z6266,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z361 71),Z3794,Z7602,(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),Z4671,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1867 u116 116),Z5616,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2843,Z6731,Z2843,Z2843⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4095,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1331,(R Z5022 u107 107),Z1331,Z1331⟩,⟨(R u57 Z2086 57),(R (R Z5720 u102 102) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3422,(R Z7014 u116 116),(R u65 Z24 65)⟩,⟨Z772,Z4422,Z772,Z772⟩,⟨Z1563,Z5319,Z1563,Z1563⟩,⟨Z2423,(R Z5855 u114 114),Z2423,Z2423⟩⟩,⟨⟨Z269,Z3644,(R Z7355 u28 28),Z269⟩,⟨(R u84 Z952 84),(R Z4566 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1734,(R Z5460 u102 102),Z1734,Z1734⟩,⟨Z2637,Z6418,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z398 1),Z3837,Z7698,(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z4714,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,(R Z5653 u102 102),Z1925,Z1925⟩,⟨Z2863,Z6755,Z2863,Z2863⟩⟩,⟨⟨Z629,Z4207,Z629,Z629⟩,⟨Z1369,(R Z5045 u114 114),Z1369,Z1369⟩,⟨(R u108 Z2164 108),(R (R Z5739 u102 102) u114 114),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),(R Z6854 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7079,(R u1 Z40 1)⟩,⟨Z798,Z4464,Z798,Z798⟩,⟨(R u93 Z1592 93),(R Z5363 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2463,Z6002,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z310 7),Z3691,(R Z7446 u28 28),(R u7 Z310 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4598 u107 107) u114 114),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1791,Z5483,Z1791,Z1791⟩,⟨Z2674,(R Z6542 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z459,Z3882,(R Z7754 u28 28),Z459⟩,⟨(R u120 Z1217 120),Z4944,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1990 7),(R Z5672 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4248,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1392,(R Z5236 u102 102),Z1392,Z1392⟩,⟨(R u108 Z2280 108),Z5763,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3260 u125 125),(R Z6883 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R Z7170 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,(R (R Z5384 u107 107) u114 114),Z1654,Z1654⟩,⟨Z2504,Z6142,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z329 71),Z3738,(R Z7520 u116 116),(R u71 Z329 71)⟩,⟨Z1077,Z4642,Z1077,Z1077⟩,⟨Z1830,Z5590,Z1830,Z1830⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6646 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z491,Z3967,(R Z7830 u116 116),Z491⟩,⟨(R u57 Z1251 57),(R Z4996 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2030,(R Z5696 u114 114),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z6803,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z700,Z4286,Z700,Z700⟩,⟨(R u76 Z1436 76),(R (R Z5259 u102 102) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2321 u61 61),(R (R Z5796 u107 107) u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z6975,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4338,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5286 u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2401,Z5833,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3614,Z7273,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z915 u114 114),(R Z4540 u102 102),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),(R Z5437 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2579 54),(R Z6310 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3805,(R Z7616 u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4679 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1894,Z5625,Z1894,Z1894⟩,⟨(R Z2849 u56 56),Z6740,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4099 u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1339,Z5029,Z1339,Z1339⟩,⟨(R u57 Z2099 57),(R Z5725 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,Z7022,(R u65 Z28 65)⟩,⟨(R Z779 u12 12),(R Z4427 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1579 u29 29),(R Z5343 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2431,(R Z5862 u114 114),Z2431,Z2431⟩⟩,⟨⟨Z287,Z3651,Z7378,Z287⟩,⟨(R u84 Z997 84),Z4583,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5467 u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2656,Z6446,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z421 65),Z3858,(R Z7736 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z4718,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,(R (R Z5657 u102 102) u114 114),Z1931,Z1931⟩,⟨Z2869,Z6759,Z2869,Z2869⟩⟩,⟨⟨(R u93 Z637 93),(R Z4212 u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨Z2187,(R Z5745 u102 102),Z2187,Z2187⟩,⟨Z3231,Z6860,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,(R Z7130 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z802 76),(R Z4472 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1598,(R (R Z5367 u102 102) u114 114),Z1598,Z1598⟩,⟨(R (R Z2479 u44 44) u64 64),Z6030,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3708,Z7461,(R u7 Z316 7)⟩,⟨Z1023,(R Z4607 u107 107),Z1023,Z1023⟩,⟨(R Z1813 u107 107),Z5489,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6570,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z467 76),Z3886,(R (R Z7766 u28 28) u116 116),(R u76 Z467 76)⟩,⟨Z1222,(R Z4960 u114 114),Z1222,Z1222⟩,⟨(R u7 Z1996 7),(R Z5676 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6780,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z683,Z4263,Z683,Z683⟩,⟨(R u76 Z1423 76),(R Z5241 u114 114),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5770,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6887,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,Z7181,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z4511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,(R Z5391 u114 114),Z1658,Z1658⟩,⟨(R u57 Z2515 57),Z6182,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3756,Z7547,(R u71 Z333 71)⟩,⟨Z1088,Z4647,Z1088,Z1088⟩,⟨(R Z1839 u44 44),Z5597,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6702 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4063,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5004 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2048,Z5704,Z2048,Z2048⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z704,(R Z4292 u114 114),Z704,Z704⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5263 u102 102),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2330,(R (R Z5802 u107 107) u114 114),Z2330,Z2330⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z6983,(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4347 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),(R Z5298 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2406,(R Z5839 u114 114),Z2406,Z2406⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3619,(R Z7297 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),(R Z4551 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z5450,Z1712,Z1712⟩,⟨Z2619,(R Z6342 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),Z3818,(R Z7641 u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z4688 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,(R Z5632 u114 114),Z1909,Z1909⟩,⟨(R u120 Z2854 120),(R Z6746 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4115,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1353,Z5035,Z1353,Z1353⟩,⟨(R u121 Z2126 121),(R Z5730 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,Z7040,(R u65 Z32 65)⟩,⟨(R u76 Z785 76),Z4439,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u93 Z1583 93),Z5347,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2443,Z5954,Z2443,Z2443⟩⟩,⟨⟨(R Z296 u102 102),Z3663,(R Z7413 u28 28),(R Z296 u102 102)⟩,⟨(R u84 Z1002 84),(R Z4590 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,(R Z5473 u107 107),Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z6486 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3862,(R Z7742 u28 28),(R u65 Z428 65)⟩,⟨Z1182,Z4732,Z1182,Z1182⟩,⟨(R u54 Z1940 54),(R Z5662 u102 102),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u120 Z2914 120),Z6764,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z652,Z4226,Z652,Z652⟩,⟨Z1384,(R Z5202 u114 114),Z1384,Z1384⟩,⟨Z2206,(R Z5752 u102 102),Z2206,Z2206⟩,⟨Z3242,Z6864,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7145,(R u65 Z65 65)⟩,⟨Z811,Z4483,Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5373 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z6058,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3715,(R Z7472 u116 116),(R u71 Z320 71)⟩,⟨(R u93 Z1051 93),(R Z4618 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1817 u107 107),(R Z5497 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u54 Z2725 54),Z6602,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u76 Z477 76),Z3923,(R Z7780 u116 116),(R u76 Z477 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4981,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2012 71),Z5682,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z6786,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z689,(R Z4271 u102 102),Z689,Z689⟩,⟨Z1427,Z5248,Z1427,Z1427⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5778 u114 114),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u126 Z3302 126),(R Z6891 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7193,Z141⟩,⟨Z864,(R (R Z4519 u102 102) u107 107),Z864,Z864⟩,⟨(R u1 Z1668 1),(R Z5397 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2544 121),Z6198,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3760,(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨Z1103,(R Z4652 u114 114),Z1103,Z1103⟩,⟨(R u108 Z1846 108),(R Z5601 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6716,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4077 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5008 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2055 u56 56),(R (R Z5711 u102 102) u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4308,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1484 93),(R Z5268 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2342 u125 125),(R Z5810 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R Z6995 u28 28),(R u65 Z20 65)⟩,⟨Z758,Z4363,Z758,Z758⟩,⟨Z1558,Z5306,Z1558,Z1558⟩,⟨Z2411,Z5848,Z2411,Z2411⟩⟩,⟨⟨Z247,Z3633,(R Z7322 u28 28),Z247⟩,⟨Z943,Z4558,Z943,Z943⟩,⟨Z1724,(R Z5456 u102 102),Z1724,Z1724⟩,⟨Z2626,Z6374,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),Z3825,(R (R Z7650 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z4702,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1920 u102 102),(R Z5641 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2858 120),Z6751,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z621,Z4191,Z621,Z621⟩,⟨(R Z1363 u28 28),Z5040,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5734 u102 102),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6849,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7061,(R u1 Z36 1)⟩,⟨Z794,(R Z4447 u114 114),Z794,Z794⟩,⟨Z1588,(R Z5354 u107 107),Z1588,Z1588⟩,⟨Z2451,Z5974,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z304 7),Z3670,(R Z7424 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),(R Z4594 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1782,(R Z5479 u107 107),Z1782,Z1782⟩,⟨(R Z2664 u116 116),Z6522,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z440,Z3868,(R Z7749 u28 28),Z440⟩,⟨(R Z1206 u56 56),Z4930,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1981 7),Z5667,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6768,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z663,(R Z4231 u114 114),Z663,Z663⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R Z5756 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3256,Z6871,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7153,(R u65 Z69 65)⟩,⟨(R u1 Z823 1),(R Z4492 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,Z5380,Z1633,Z1633⟩,⟨Z2489,Z6082,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z325 71),Z3722,Z7503,(R u71 Z325 71)⟩,⟨(R u93 Z1064 93),Z4623,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1822,Z5508,Z1822,Z1822⟩,⟨Z2758,(R Z6622 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z481 76),(R Z3939 u107 107),(R Z7810 u116 116),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),(R Z4985 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z5689,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6797,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z693,(R Z4278 u107 107),Z693,Z693⟩,⟨(R u84 Z1431 84),Z5253,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5790 u107 107) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z6895,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3572,(R Z7217 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z887 u20 20),(R (R Z4529 u102 102) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1675 1),(R Z5404 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),(R Z6226 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3776,(R Z7592 u28 28),(R u7 Z341 7)⟩,⟨Z1116,Z4666,Z1116,Z1116⟩,⟨(R u108 Z1853 108),(R Z5606 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2838,Z6722,Z2838,Z2838⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4083,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5015 u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),(R Z5716 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3032 57),Z6817,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4319,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5275,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2347 u125 125),Z5818,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z6964,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4331,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5280 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2390 126),(R Z5826 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3609,Z7258,(R u84 Z186 84)⟩,⟨(R u84 Z901 84),(R Z4536 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5434 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2572 54),Z6270,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3795,Z7605,(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),(R Z4674 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1871,(R Z5617 u107 107),Z1871,Z1871⟩,⟨(R Z2846 u56 56),Z6732,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4096,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1336,(R (R Z5023 u107 107) u114 114),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R (R Z5721 u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6826,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3424,Z7017,(R u65 Z25 65)⟩,⟨Z773,Z4423,Z773,Z773⟩,⟨(R Z1574 u29 29),(R Z5321 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2427,(R Z5856 u114 114),Z2427,Z2427⟩⟩,⟨⟨Z270,Z3645,(R Z7356 u28 28),Z270⟩,⟨Z958,(R Z4567 u114 114),Z958,Z958⟩,⟨Z1735,(R Z5462 u102 102),Z1735,Z1735⟩,⟨Z2651,Z6422,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),Z3840,Z7713,(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z4715,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1927 54),(R (R Z5654 u102 102) u107 107),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2865,Z6756,Z2865,Z2865⟩⟩,⟨⟨(R u93 Z631 93),(R Z4209 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1372,(R Z5046 u114 114),Z1372,Z1372⟩,⟨(R u108 Z2173 108),(R (R Z5741 u102 102) u114 114),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),Z6856,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R Z7097 u28 28),(R u1 Z41 1)⟩,⟨Z799,Z4466,Z799,Z799⟩,⟨(R u93 Z1594 93),(R (R Z5364 u102 102) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6010,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z3692,(R Z7448 u28 28),(R u7 Z312 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4599 u107 107) u114 114),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1794,Z5484,Z1794,Z1794⟩,⟨Z2680,(R Z6550 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z460,Z3883,(R Z7760 u28 28),Z460⟩,⟨(R u84 Z1219 84),(R Z4946 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),(R Z5673 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6774,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,Z4251,Z679,Z679⟩,⟨Z1393,Z5237,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5766,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3261 u125 125),Z6884,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,Z7173,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),Z4508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,(R Z5385 u107 107),Z1655,Z1655⟩,⟨Z2507,Z6158,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3739,(R Z7526 u28 28),(R u71 Z330 71)⟩,⟨Z1079,Z4643,Z1079,Z1079⟩,⟨Z1831,(R Z5592 u114 114),Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),Z6650,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z493,Z4058,(R Z7832 u116 116),Z493⟩,⟨(R u121 Z1265 121),Z4997,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R Z5697 u114 114),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z701,(R Z4289 u114 114),Z701,Z701⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5260 u102 102),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2323,(R Z5797 u107 107),Z2323,Z2323⟩,⟨Z3322,(R Z6907 u28 28),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,Z6976,(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4339,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),Z5288,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z5834,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3615,Z7275,(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z4546 u102 102),Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z5443 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6318,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3806,(R Z7630 u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z4685 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1895,(R Z5626 u114 114),Z1895,Z1895⟩,⟨(R Z2850 u56 56),Z6741,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4102,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1340,(R Z5030 u114 114),Z1340,Z1340⟩,⟨(R u121 Z2115 121),(R (R Z5726 u102 102) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u107 107),(R Z6840 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,Z7024,(R u65 Z29 65)⟩,⟨(R Z780 u12 12),Z4430,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u93 Z1580 93),Z5344,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z5865,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3656,(R Z7401 u28 28),Z290⟩,⟨(R u84 Z998 84),Z4584,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1762 u114 114),Z5468,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2657,Z6450,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z422 65),Z3859,(R Z7738 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z4719,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1934 54),(R Z5658 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2877,Z6761,Z2877,Z2877⟩⟩,⟨⟨(R u93 Z641 93),Z4214,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1376,(R Z5197 u102 102),Z1376,Z1376⟩,⟨Z2200,(R Z5746 u102 102),Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3475,(R Z7132 u28 28),(R u1 Z45 1)⟩,⟨(R u76 Z803 76),Z4474,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1604,(R Z5368 u102 102),Z1604,Z1604⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6038,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3710,(R Z7466 u116 116),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),(R Z4614 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨Z2719,Z6574,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z469 76),Z3899,(R (R Z7768 u28 28) u116 116),(R u76 Z469 76)⟩,⟨(R u120 Z1223 120),Z4961,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1997 7),(R Z5679 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6782,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z684,Z4266,Z684,Z684⟩,⟨Z1424,Z5243,Z1424,Z1424⟩,⟨(R u108 Z2285 108),(R Z5774 u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3293 126),Z6888,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,Z7185,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),(R Z4514 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,Z5392,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6186,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3757,Z7549,Z334⟩,⟨(R u54 Z1089 54),(R Z4649 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1842 u44 44),(R Z5598 u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6713,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4071,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5005 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2052,Z5707,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6809,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,Z4294,Z705,Z705⟩,⟨(R u93 Z1475 93),(R Z5264 u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2332,(R (R Z5803 u107 107) u114 114),Z2332,Z2332⟩,⟨Z3328,(R Z6922 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,Z6986,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4348 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),(R Z5299 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,(R Z5841 u114 114),Z2407,Z2407⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3620,Z7299,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),(R Z4552 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1713,Z5453,Z1713,Z1713⟩,⟨Z2620,Z6354,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z3821,(R Z7646 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z4691 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,Z5633,Z1911,Z1911⟩,⟨(R u120 Z2855 120),Z6748,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4116,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1355,(R Z5036 u114 114),Z1355,Z1355⟩,⟨(R u121 Z2128 121),(R Z5731 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R Z7051 u116 116),(R u65 Z33 65)⟩,⟨Z787,Z4442,Z787,Z787⟩,⟨Z1584,Z5351,Z1584,Z1584⟩,⟨(R Z2448 u107 107),Z5958,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R Z297 u102 102),Z3665,Z7416,(R Z297 u102 102)⟩,⟨(R u84 Z1004 84),(R Z4591 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1767,(R Z5474 u107 107),Z1767,Z1767⟩,⟨(R Z2661 u116 116),(R Z6494 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3863,(R Z7743 u28 28),(R u65 Z430 65)⟩,⟨Z1184,Z4925,Z1184,Z1184⟩,⟨(R u54 Z1943 54),(R Z5663 u107 107),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u120 Z2924 120),Z6765,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z653,Z4227,Z653,Z653⟩,⟨Z1385,Z5204,Z1385,Z1385⟩,⟨Z2207,(R Z5753 u107 107),Z2207,Z2207⟩,⟨Z3246,Z6866,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7149,(R u65 Z66 65)⟩,⟨(R u1 Z814 1),Z4486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5374,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),(R Z6062 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3716,(R Z7488 u116 116),(R u71 Z321 71)⟩,⟨(R u93 Z1054 93),(R Z4619 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1818,(R Z5498 u114 114),Z1818,Z1818⟩,⟨Z2735,Z6606,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z478 76),Z3927,Z7798,(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4982 u107 107),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2013 71),Z5686,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z6788,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z690,(R Z4272 u102 102),Z690,Z690⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5250,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z5782,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R u126 Z3303 126),Z6892,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3566,Z7195,(R (R Z162 u12 12) u20 20)⟩,⟨Z873,(R Z4521 u102 102),Z873,Z873⟩,⟨(R u1 Z1669 1),Z5399,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3762,(R Z7589 u28 28),(R u7 Z338 7)⟩,⟨Z1105,Z4654,Z1105,Z1105⟩,⟨Z1848,(R (R Z5602 u102 102) u114 114),Z1848,Z1848⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6717,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4078 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5010 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u120 Z2062 120),(R Z5712 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3029 57),Z6813,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4310,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1485 93),Z5269,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2344 u125 125),(R Z5813 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R Z6936 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R Z6996 u28 28),(R u65 Z21 65)⟩,⟨Z761,Z4364,Z761,Z761⟩,⟨Z1559,Z5308,Z1559,Z1559⟩,⟨Z2412,Z5849,Z2412,Z2412⟩⟩,⟨⟨Z261,Z3635,Z7337,Z261⟩,⟨(R u84 Z947 84),Z4559,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1726,(R Z5457 u102 102),Z1726,Z1726⟩,⟨Z2629,Z6390,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7668,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4704,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1921 u102 102),(R Z5642 u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2859 120),Z6752,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z623 u29 29),Z4195,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1364 u28 28),Z5041,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5736 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6850,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R Z7072 u28 28),(R u1 Z37 1)⟩,⟨(R u76 Z795 76),Z4450,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1589,Z5356,Z1589,Z1589⟩,⟨(R Z2452 u107 107),Z5982,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 Z305 7),Z3675,Z7427,(R u7 Z305 7)⟩,⟨(R u84 Z1013 84),(R Z4595 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1787,(R Z5480 u107 107),Z1787,Z1787⟩,⟨Z2665,(R Z6526 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z446,Z3875,(R Z7751 u28 28),Z446⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4931 u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z5668,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6769 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4232 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R Z2213 u44 44),(R Z5759 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3257,(R Z6876 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,Z7155,(R u65 Z70 65)⟩,⟨(R u1 Z825 1),Z4494,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,Z5381,Z1637,Z1637⟩,⟨(R u108 Z2491 108),(R Z6094 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z326 71),Z3733,(R Z7510 u116 116),(R u71 Z326 71)⟩,⟨(R u93 Z1067 93),(R Z4626 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1824,(R Z5587 u102 102),Z1824,Z1824⟩,⟨Z2761,Z6626,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z482 76),Z3943,(R Z7815 u116 116),(R u76 Z482 76)⟩,⟨(R u57 Z1244 57),Z4990,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),Z5692,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z695,(R Z4279 u107 107),Z695,Z695⟩,⟨(R u76 Z1432 76),Z5254,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5791 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3574,Z7224,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z888 u20 20),(R (R Z4530 u102 102) u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1680,(R Z5406 u114 114),Z1680,Z1680⟩,⟨(R Z2556 u114 114),Z6246,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z342 7),Z3787,(R Z7594 u28 28),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),Z4667,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z1855 108),(R Z5607 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2839,Z6724,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z577 76),(R Z4086 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5016,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2076 120),(R (R Z5717 u102 102) u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3033 57),(R Z6819 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4322,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5276,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2377 126),Z5819,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z6949 u28 28),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40217 ok40217)
