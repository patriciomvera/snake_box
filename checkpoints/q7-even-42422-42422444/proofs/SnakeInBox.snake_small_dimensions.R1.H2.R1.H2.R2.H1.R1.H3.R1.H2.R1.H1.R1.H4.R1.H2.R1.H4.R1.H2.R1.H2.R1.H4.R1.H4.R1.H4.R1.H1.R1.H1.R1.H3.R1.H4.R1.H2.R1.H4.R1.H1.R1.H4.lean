import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 981902376712192024) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893667069982) (lf 131956429504624) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 684626317392527492) (lf 3359083) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 1053965469650599980) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834058006599) (lf 1103500665894404116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974509) (lf 7231889370199221420052) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 123156845395979) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 1080963973643829302) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448519) (lf 1103512765085892696) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 882790193923620890) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 125358956437604) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 981902379396546624) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 828752500516749320) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1117015863091724312) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819292319) (lf 1053968771675144294) (lf 12819292319) (lf 12819292319)) (node (lf 15504007367) (lf 891789696731185164) (lf 15504007367) (lf 15504007367))) (node (node (lf 11610988677) (lf 3391859) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 8486340042399976734772) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 134704670638112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503521126143398363182) (lf 8781559987581718446100) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677893651) (lf 119858981683207) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607889) (lf 1080987068085960758) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206735) (lf 5534689829625983565832) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 882796790993436704) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1080989262411497483) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 1080987068757049408) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 6494019600652427411464) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162383) (lf 7305793452179133595690) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1008906383632285740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 1103473177297993736) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 7305766414088694906892) (lf 1892581) (lf 1892581))) (node (node (lf 1433739) (lf 94567060045835) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 123159933517876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328513094792527882) (lf 1103512761730449446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 105557948628999) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1035930175722291258) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 6051207670890045292552) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249001711) (lf 891820483057057824) (lf 17249001711) (lf 17249001711))) (node (node (lf 2214846487) (lf 7896017195049270280216) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 125358956118088) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698602703) (lf 909828288926007304) (lf 14698602703) (lf 14698602703)) (node (lf 3293467) (lf 936856486981271620) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 1450151) (lf 1080958476085690412) (lf 1450151) (lf 1450151)) (node (lf 15235342531) (lf 1103478675124649996) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245291) (lf 101165002129428) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 123155503054859) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1008908583326662710) (lf 7449600047) (lf 7449600047)) (node (lf 14027366541) (lf 134704671424600) (lf 14027366541) (lf 14027366541)) (node (lf 679987) (lf 7969786155846221561878) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 15032975371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 1053965470590124090) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 7453178234893030866952) (lf 14564384979) (lf 14564384979)) (node (lf 17249018049) (lf 7969786163542802956324) (lf 17249018049) (lf 17249018049))) (node (node (lf 1297071879269629968) (lf 8633913979596758794264) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12685107381) (lf 1035947775424774230) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 7674755336560062316552) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7969885260326791331908) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 8855401009271242670104) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691405471) (lf 1080989269525135460) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 6051207673089068548108) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 3539307) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 8855464070661142249516) (lf 129204361732267) (lf 129204361732267)) (node (lf 98530627489893313900199942) (lf 1103489670912180246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941677) (lf 8781442893991406600212) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 864790093561856052) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8486466144289054965814) (lf 11879702701) (lf 11879702701)) (node (lf 1695947) (lf 630578716770140168) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 972878684917268506) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007061) (lf 136354072682616) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 8634040102376557953088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 7453223270889304653832) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 8634112137980363456536) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 1117024664016584816) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 7969732107153134878732) (lf 16577781959) (lf 16577781959))) (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1008911881727377460) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852103) (lf 1103486373316771876) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090799) (lf 7674539171474529533974) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941829) (lf 123157516566539) (lf 3556941829) (lf 3556941829)) (node (lf 3959857203) (lf 8855464076158700388406) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 6124985639985762959368) (lf 16174948497) (lf 16174948497)) (node (lf 206716307161176) (lf 891806189405683744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043618172539877081226) (lf 1080992560946429963) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 8855464081656258527296) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698569931) (lf 7453250292487068925960) (lf 14698569931) (lf 14698569931)) (node (lf 3293455) (lf 891813893100847152) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 837764093523214380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294659) (lf 1103486371437723656) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 7969903243938975268876) (lf 1974501) (lf 1974501))) (node (node (lf 1695879) (lf 15033491467) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 1080983769416859700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772278987) (lf 134702523875376) (lf 15772278987) (lf 15772278987)) (node (lf 17248952559) (lf 7969732112650693017622) (lf 17248952559) (lf 17248952559))) (node (node (lf 84022336846697872777953286) (lf 119859652853771) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1008923976758116410) (lf 169328347856932) (lf 169328347856932)) (node (lf 729157) (lf 828744803935240200) (lf 729157) (lf 729157)) (node (lf 17248936127) (lf 1071964470836232224) (lf 17248936127) (lf 17248936127))) (node (node (lf 4228112407) (lf 8855247886883911794712) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 136354072559688) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794207) (lf 7231979435594699227144) (lf 1794207) (lf 1794207)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3539287) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 8412679162496524402732) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 1103490769752735756) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 972858889278324756) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 1080947480969019403) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 864791188845625398) (lf 16040468655) (lf 16040468655)) (node (lf 114362766885004) (lf 1103496270666399806) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007251) (lf 7231979443291280621590) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346069) (lf 119861129863254) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8634103149472806371386) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384919) (lf 792708304429383688) (lf 14564384919) (lf 14564384919)) (node (lf 3162371) (lf 7674701308757696561188) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1008911879848329240) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 1026943874704900182) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 8781623064364780814404) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 1035947771264024600) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575599) (lf 1117019166055792742) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 7969669056758351577100) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 981884786404933684) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217821735768159698950) (lf 134702523695130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 7674701299961603538964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 963869282075574283) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1026940574022533174) (lf 12953460909) (lf 12953460909)) (node (lf 1958095) (lf 6493884492663606050824) (lf 1958095) (lf 1958095)) (node (lf 16712130791) (lf 747687700647411744) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684850667656) (lf 125359359058020) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 1026940574693621824) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901657) (lf 828753600028393480) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 9150639028225121796196) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 828755799320117260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 123157382496308) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120437257) (lf 1103496268921569316) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 792716001010778134) (lf 16040943847) (lf 16040943847))) (node (node (lf 10268876933) (lf 1080963973643681803) (lf 10268876933) (lf 10268876933)) (node (lf 3959840787) (lf 9150639002936354357302) (lf 3959840787) (lf 3959840787)) (node (lf 712787) (lf 7231790284410349322248) (lf 712787) (lf 712787)) (node (lf 9445854497302812229816) (lf 972874282441244704) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684796045) (lf 981879286967664664) (lf 12684796045) (lf 12684796045)) (node (lf 12953526425) (lf 9150639008433912496192) (lf 12953526425) (lf 12953526425)) (node (lf 120410617757850) (lf 7231916385199915925512) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 7674728336952530599984) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 981890283426283564) (lf 12282355879) (lf 12282355879)) (node (lf 5570617411) (lf 1103496267042521096) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 828744804740546580) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 774702701744422923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1053965470187470900) (lf 3288719399) (lf 3288719399)) (node (lf 129207314768067) (lf 1103496269726875696) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177937) (lf 7674593214670058078230) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546408279781031942) (lf 1035933476472012864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 123159933567034) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257321074708) (lf 7674521149379438624776) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1958079) (lf 936859778536783904) (lf 1958079) (lf 1958079))) (node (node (lf 12819095703) (lf 8412535036313332006936) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 131956428636232) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272273) (lf 7305793433487435923464) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 1071971072872398928) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 1515685) (lf 123159933452332) (lf 1515685) (lf 1515685)) (node (lf 6778560517) (lf 1103472078591655956) (lf 6778560517) (lf 6778560517)) (node (lf 1071986469458493610) (lf 6272640663966070390804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940553) (lf 819749699241558060) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8412580088802280210486) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1103512763743715396) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 1080981567373705302) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091763) (lf 8855473085556978401338) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134423) (lf 891787497707929608) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 7969885242734605287460) (lf 3227907) (lf 3227907))) (node (node (lf 6644097059) (lf 9150449835259330035736) (lf 6644097059) (lf 6644097059)) (node (lf 1548461) (lf 8486529212276024311894) (lf 1548461) (lf 1548461)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (lf 3522861)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1026943870544150552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819325111) (lf 1035953273654001764) (lf 12819325111) (lf 12819325111)) (node (lf 65427854647335) (lf 747674506507845644) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 7084387492795500675124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963883583311200390) (lf 16443179040) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833839) (lf 7969876226739257507860) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 1026919677798285323) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 1117012566570106934) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513254010252492816) (lf 7453115184498247565320) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023639) (lf 936838887815544864) (lf 2023639) (lf 2023639))) (node (node (lf 1270031589404983306) (lf 128657893703687) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526455) (lf 1117012567241195584) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043033) (lf 7453232278088559411208) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244301) (lf 828759099868315690) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8855247897879028072492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 1103463281693196296) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1008923976355463220) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101460469257547055112) (lf 1103489671985922086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911055) (lf 936831191234117654) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 963872580610506763) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 8486367067296275890234) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 7969660047360073564168) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 118759604551712) (lf 2007277) (lf 2007277))) (node (node (lf 103364428988556) (lf 8633850929201975492632) (lf 103364428988556) (lf 103364428988556)) (node (lf 9150449853405433594008) (lf 1035945568885194824) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101255887) (lf 7969786148149640167432) (lf 15101255887) (lf 15101255887)) (node (lf 3162395) (lf 8781623053369664536624) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 963864884029227052) (lf 11879637157) (lf 11879637157)) (node (lf 14161584323) (lf 1103464381473275916) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 7969669061156398088212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8855464075059188760628) (lf 4228243499) (lf 4228243499)) (node (lf 14027415693) (lf 134703329247300) (lf 14027415693) (lf 14027415693)) (node (lf 974947) (lf 7969759134248457289750) (lf 974947) (lf 974947))) (node (node (lf 6715326495144419672198) (lf 14630838344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 1080983769819512890) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 6493947543058389352456) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105569) (lf 7969741127546529169444) (lf 2105569) (lf 2105569))) (node (node (lf 35736342700049) (lf 7896044216647034552344) (lf 35736342700049) (lf 35736342700049)) (node (lf 855787295844221082) (lf 1080992560946430024) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589619408) (lf 7453376393276635529224) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227943) (lf 7969930293024530235454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515657) (lf 1080983768879988780) (lf 1515657) (lf 1515657)) (node (lf 125357547602052) (lf 1103486372243030036) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726117) (lf 7453232284685629177876) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 119858310512647) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 119858981830710) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1103512763877933126) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 7969885235038023893014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10330573015638421438472) (lf 15034171527) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091735) (lf 123158187802688) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 1071931485487104008) (lf 16577650839) (lf 16577650839)) (node (lf 3318163) (lf 7969759143044550311974) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 1035911484024619032) (lf 11476983971) (lf 11476983971)) (node (lf 35738356244511) (lf 8855491115348650704982) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069)) (lf 3260721))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1008923974476415000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11732412989545260630046) (lf 136354476015736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848296484) (lf 7969660049559096819724) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1080987067414872108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630151028807) (lf 1103472078725873686) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 7231916391796985692180) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 1053936879865249836) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 981902378725457974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712335) (lf 5460866824533992112136) (lf 1712335) (lf 1712335)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 126458467762187) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322647) (lf 1008923977160769600) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 7010501413119470108680) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 8486529178191163850776) (lf 125905692565667) (lf 125905692565667)) (node (lf 7084410014100092207262) (lf 1117019166458445926) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007335) (lf 909804095509102604) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 8855274923874838855732) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 1103473179177041956) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 7969930269934786052116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3556941843) (lf 119858981683211) (lf 3556941843) (lf 3556941843)) (node (lf 8855301943827497320592) (lf 1117015865104990262) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948559) (lf 5682263782215928414216) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 891803990382395424) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 1117018060974129252) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 1117015865776078912) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354006220952) (lf 828755799051681800) (lf 136354006220952) (lf 136354006220952)) (node (lf 3211535) (lf 7969876238833885413418) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8412535047308448284716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231119024) (lf 1103475376321282056) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1974503) (lf 7305793435686459179020) (lf 1974503) (lf 1974503))) (node (node (lf 1695883) (lf 105562176487435) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1026940573888315444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246156383641610) (lf 134702523826218) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 202317723713616) (lf 7231862349700968775702) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830836387863) (lf 105557948629003) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 1053944574500208698) (lf 12550824083) (lf 12550824083)) (node (lf 729171) (lf 6124994647185017716744) (lf 729171) (lf 729171)) (node (lf 2105591) (lf 909834881834975264) (lf 2105591) (lf 2105591))) (node (node (lf 4228128799) (lf 1008905282778464280) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 126458467762248) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794263) (lf 936849886690279432) (lf 1794263) (lf 1794263)) (node (lf 3178785) (lf 972885284000301124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1116987273641525292) (lf 12416508041) (lf 12416508041)) (node (lf 14161633475) (lf 134702523580428) (lf 14161633475) (lf 14161633475)) (node (lf 130307900137643) (lf 891794094777696276) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 1026904284635267083) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8412553067204515938358) (lf 11879702699) (lf 11879702699)) (node (lf 15906513037) (lf 134706147819630) (lf 15906513037) (lf 15906513037)) (node (lf 1666396739890462770) (lf 891813891356016662) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1253401) (lf 15033524296) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 1080987068354396218) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 7674539163777948139528) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952545) (lf 891813892295540772) (lf 17248952545) (lf 17248952545))) (node (node (lf 10625612834976808763408) (lf 9150422813661565763608) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685107373) (lf 1053962173934288982) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 7969903241739952013320) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 8781541999571487998020) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 9150548914451132366872) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575611) (lf 1117018066544164964) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 6124994649384040972300) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 9150611975841031946284) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217785703672605851654) (lf 1103490770423824406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 98965106786356) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 8634040096878999814198) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 6051162634893771505672) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1071957876719599642) (lf 7986798647) (lf 7986798647))) (node (node (lf 828746454143238280) (lf 136354072559627) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 8855401031261475225664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 7969732104954111623176) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 9150638986443679940632) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028256) (lf 8634112179761805312100) (lf 175926223028256) (lf 175926223028256)) (node (lf 15503777959) (lf 6272640659568023879692) (lf 15503777959) (lf 15503777959))) (node (node (lf 253963) (lf 3408249) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 8855301945472603127860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535120453641) (lf 1103489671851704356) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 7969687076654419230742) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 1026920777309929479) (lf 10268876947) (lf 10268876947)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 6493920521460625080328) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924184) (lf 882802288551657504) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403094669) (lf 1117024658043895920) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 9150611986836148224064) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 7674611221371986198536) (lf 14698569883) (lf 14698569883)) (node (lf 3326223) (lf 909828291610361904) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 981886984891351084) (lf 11745419427) (lf 11745419427)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 7969930265536739541004) (lf 2040037) (lf 2040037))) (node (node (lf 1433759) (lf 126452897726475) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 1117012566435889204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 1103486374122078256) (lf 14698504387) (lf 14698504387)) (node (lf 16175194321) (lf 828753600967917590) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517438318590189256710) (lf 123158188318784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 8412679170193105797178) (lf 169328347856916) (lf 169328347856916)) (node (lf 729109) (lf 7231799291609604079624) (lf 729109) (lf 729109)) (node (lf 2105535) (lf 909835981346619424) (lf 2105535) (lf 2105535))) (node (node (lf 10671579287) (lf 819738699897421848) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 125359358771272) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761487) (lf 7305766411889671651336) (lf 1761487) (lf 1761487)) (node (lf 3326241) (lf 1071965575314260038) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 8486466138791496826924) (lf 11879620745) (lf 11879620745)) (node (lf 4899512387) (lf 1103496267310956556) (lf 4899512387) (lf 4899512387)) (node (lf 129207851638955) (lf 1071938082556870676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 7896071254737473241142) (lf 11745452199) (lf 11745452199)) (node (lf 129756332376204) (lf 1103490773510832196) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768329) (lf 123159664713814) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 8855464078357723643962) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 101164196823048) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 8412580072309605793816) (lf 2885984291) (lf 2885984291)) (node (lf 1581245) (lf 1053965472469172310) (lf 1581245) (lf 1581245)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7969930297422576746566) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 1053962169773539352) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575583) (lf 1080992568060018794) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365607) (lf 8781325796003048243212) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1008906384169156660) (lf 129205167055019) (lf 129205167055019)) (node (lf 127007486173379) (lf 1103489671180615706) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856897103) (lf 7305793440084505690132) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 119858847449095) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1035947773277290550) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 828739306377019400) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 792723697592205344) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878684850651272) (lf 125359358771211) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639157) (lf 1035947773948379200) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 7010510420318724866056) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 981883686356418604) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 9150666049822886068324) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 7969759128750899150860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1035926877187407924) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 1103500666968145956) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 101165136347158) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147957909) (lf 864793392096739386) (lf 12147957909) (lf 12147957909)) (node (lf 12282405043) (lf 864793387868880954) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 7305577260705321746440) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 107764488110112) (lf 2105589) (lf 2105589))) (node (node (lf 10335977612) (lf 1008900884731887640) (lf 10335977612) (lf 10335977612)) (node (lf 16711688377) (lf 119861129429064) (lf 16711688377) (lf 16711688377)) (node (lf 15101288663) (lf 7305703361494888349704) (lf 15101288663) (lf 15101288663)) (node (lf 3277079) (lf 7969876242132420296752) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1008911881190506540) (lf 15503581351) (lf 15503581351)) (node (lf 6644359235) (lf 1103500665089097736) (lf 6644359235) (lf 6644359235)) (node (lf 61030076801067) (lf 7305586274501646270484) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 837753097467133963) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1080987067951743028) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 1103500667773452336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952529) (lf 7969741119849947774998) (lf 17248952529) (lf 17248952529))) (node (node (lf 100615582834835) (lf 1116998269764829248) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 1026940574290968634) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7969669054559328321544) (lf 1761367) (lf 1761367)) (node (lf 140753999085758) (lf 972891874627551264) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1302679) (lf 8633895965198249279512) (lf 1302679) (lf 1302679)) (node (lf 105015911211163) (lf 136354475212872) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821465) (lf 7453367386077380771848) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 1071975470918910040) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 1026940573351444524) (lf 1351817) (lf 1351817)) (node (lf 11953940559313576148996) (lf 1103473178103300116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062978719843958954) (lf 6494001592850987663380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 837764092583575563) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 8486367065097252634678) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 1103492972668338246) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 1080981565829988363) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957927) (lf 8855491099955487916090) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 909801896485847048) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 7969930278730879074340) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 963853888912949272) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 8634103164865969160278) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1035951069798907928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819325103) (lf 1053967672163516516) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219142) (lf 792710503452639244) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11611021453) (lf 3482023) (lf 11611021453) (lf 11611021453)) (node (lf 8633913991695816810634) (lf 981886985428222004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177349128326) (lf 134703328296992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143666995246) (lf 8781532965983954173972) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 1053941275965161483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1026943872557416502) (lf 12953460881) (lf 12953460881)) (node (lf 12396716465226540187664) (lf 7674476113383164837896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023607) (lf 972867685371379744) (lf 2023607) (lf 2023607))) (node (node (lf 10404224882845061103626) (lf 131956428824688) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719513) (lf 1026943873228505152) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904298930329) (lf 7674593206973476683784) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 7969786166841337839658) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 819749695013699628) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 1103464381204840456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 891813890684928012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 8412679166894570913844) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101460473106039078920) (lf 1103490771497566246) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911023) (lf 972859988789952534) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 119859250151435) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8633941019886220738618) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 8781316786604770230280) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 130854232637472) (lf 2007229) (lf 2007229))) (node (node (lf 12617678988) (lf 9150359763266782461976) (lf 12617678988) (lf 12617678988)) (node (lf 1531963) (lf 1053959967663112264) (lf 1531963) (lf 1531963)) (node (lf 1843415) (lf 855785093397463048) (lf 1843415) (lf 1843415)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 119858310742060) (lf 12416508069) (lf 12416508069)) (node (lf 15235326147) (lf 134699569905676) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 8781325800401094754324) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 119856969080856) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8855473082258443518004) (lf 7449468971) (lf 7449468971)) (node (lf 13624713357) (lf 134703463465030) (lf 13624713357) (lf 13624713357)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 14630871112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 1117012566838542394) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788998) (lf 828747002958528520) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105537) (lf 828755800930730020) (lf 2105537) (lf 2105537))) (node (node (lf 10625612834976808763408) (lf 981886983549173784) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 855787295844155546) (lf 1117024657037197384) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8781623061066245931070) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143287027277830) (lf 3408231) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 1117012565899018284) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 7674593213570546450452) (lf 1941739) (lf 1941739))) (node (node (lf 1812111379) (lf 119858311258156) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 123157516714038) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 1103496271471706186) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7674755344256643710998) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 15034171403) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1035933474257174592) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 6125057697579801018376) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 1053925882802536472) (lf 12013854883) (lf 12013854883)) (node (lf 35738356211759) (lf 125359359737956) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542276) (lf 7231790286609372577804) (lf 195719848542276) (lf 195719848542276)) (lf 3309873))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 8412679151501408124952) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 1035953273251348580) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676963) (lf 8781316788803793485836) (lf 15906676963) (lf 15906676963))) (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1117015864433901612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687899719) (lf 1103478675795738646) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 7453277320681902964756) (lf 1941733) (lf 1941733))) (node (node (lf 5570224147) (lf 1053936877918584843) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 1008923976489680950) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 5534653800828964536328) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 891813891624452122) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007063) (lf 128657491050507) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 8412679173491640680512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 7231862342004387381256) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 8634103130781108699160) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1080992568462671978) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 936825693675978764) (lf 16040911047) (lf 16040911047))) (node (node (lf 1417357) (lf 3539315) (lf 1417357) (lf 1417357)) (node (lf 26941055131661) (lf 7896071253637961613364) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964805) (lf 1103478676735262756) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194347) (lf 8781587009179482718228) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893637) (lf 123157516566535) (lf 1677893637) (lf 1677893637)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 666607513789169672) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 936839987327189024) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698373275) (lf 1080990363466727526) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 8486529200181396406336) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454570648) (lf 7231889363602151653384) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244303) (lf 7969903260431649685546) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8633895976193365557292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620096901296) (lf 1103478674856214536) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2040039) (lf 7969876222341210996748) (lf 2040039) (lf 2040039))) (node (node (lf 1302663) (lf 9060286475) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1035947773143072820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328513094792527882) (lf 1103496269324222506) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 7305649325995941199894) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 963875882433953856) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 1080966172667084858) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680005) (lf 6272568599774962565128) (lf 680005) (lf 680005)) (node (lf 17249001663) (lf 936856480001851424) (lf 17249001663) (lf 17249001663))) (node (node (lf 2080595991) (lf 8412526029114077249560) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 128657491050568) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698602655) (lf 972878683709308936) (lf 14698602655) (lf 14698602655)) (node (lf 3211553) (lf 1071964475802632260) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 981902378054369324) (lf 1515687) (lf 1515687)) (node (lf 15235375299) (lf 1103486371706159116) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 909808493555613716) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 1035911486239457304) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8633913996089433210934) (lf 11879702695) (lf 11879702695)) (node (lf 15906414733) (lf 1103489673596534846) (lf 15906414733) (lf 15906414733)) (node (lf 2023669) (lf 936849887629803542) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 131950724382792) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 1117015865373425722) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384967) (lf 738665108095631368) (lf 14564384967) (lf 14564384967)) (node (lf 17248952513) (lf 936849888569327652) (lf 17248952513) (lf 17248952513))) (node (node (lf 1297071879269580816) (lf 864774696171208728) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1548475) (lf 1080983771698561110) (lf 1548475) (lf 1548475)) (node (lf 7181459491) (lf 7969930263337716285448) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 7969903274725300846660) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 123159933288472) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691372703) (lf 1053968771272491110) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 7305586270103599759372) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821732469624815622) (lf 1103496267982045206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 98960878764043) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 8855401025763917086774) (lf 12953460911) (lf 12953460911)) (node (lf 1695943) (lf 6124949611188743929864) (lf 1695943) (lf 1695943)) (node (lf 7986667575) (lf 7969876230037792391194) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 136354072715384) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 9150548936441364922432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 6272640657369000624136) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 9150666008041444212760) (lf 12148056197) (lf 12148056197)) (node (lf 175926222913568) (lf 9150621013826612281444) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 828753600296828940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 963869282075738164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933166964745) (lf 1103490771363348516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194319) (lf 738672804677025814) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 1026920777309929483) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405347) (lf 8855473083357955145782) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898670224) (lf 828743704423596040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018041) (lf 891809487940616224) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684845205) (lf 774702703623634968) (lf 12684845205) (lf 12684845205)) (node (lf 16711622837) (lf 8634112159970596012096) (lf 16711622837) (lf 16711622837)) (node (lf 14698504347) (lf 828759097586614280) (lf 14698504347) (lf 14698504347)) (node (lf 3162391) (lf 972878686393663536) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 1008908582655574060) (lf 12282290339) (lf 12282290339)) (node (lf 5570601027) (lf 1103490769484300296) (lf 5570601027) (lf 5570601027)) (node (lf 2040049) (lf 8781623033578455236620) (lf 2040049) (lf 2040049))) (node (node (lf 1695903) (lf 136348502523915) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1026943872423198772) (lf 1433647) (lf 1433647)) (node (lf 15772246211) (lf 1103489672657010736) (lf 15772246211) (lf 15772246211)) (node (lf 16175194289) (lf 7231871356900223533078) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546404981246148614) (lf 123158187737099) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 8486466146488078221370) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973254165) (lf 7305586267904576503816) (lf 5973254165) (lf 5973254165)) (node (lf 2023663) (lf 936857579513495584) (lf 2023663) (lf 2023663))) (node (node (lf 12819095707) (lf 981884784525885464) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 126458870415432) (lf 103916399583387) (lf 103916399583387)) (node (lf 1761439) (lf 7453340364479616499720) (lf 1761439) (lf 1761439)) (node (lf 3178789) (lf 972888582535184458) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 8634040091381441675308) (lf 1450149) (lf 1450149)) (node (lf 6778560579) (lf 1103500665357533196) (lf 6778560579) (lf 6778560579)) (node (lf 1071986469458690250) (lf 7305649324896429572116) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 810742499986800684) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 981890284097372214) (lf 12819226795) (lf 12819226795)) (node (lf 129755929673868) (lf 1103496271069052996) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023651) (lf 7969849206241004863510) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233367) (lf 1026938369496236043) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 9150611983537613340730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 855758700152094728) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 8486367048604578218008) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 1080987070233444438) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 666609712812425228) (lf 15772475619) (lf 15772475619)) (node (lf 3440941) (lf 8781623070961850581072) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 1080983767537811480) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 105015911309487) (lf 1117021365079048298) (lf 105015911309487) (lf 105015911309487)) (node (lf 56631493189671) (lf 7305604284502109274124) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129205167022243) (lf 8412535051706494795828) (lf 129205167022243) (lf 129205167022243)) (node (lf 127008023044291) (lf 134701180551200) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 7453367392674450538516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 119858847449099) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 1053962171786805302) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 7231754255613330292744) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 882795691481792544) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 126458870685798) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 1053962172457893952) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 7231871349203642138632) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 7969885243834116915238) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1008905284120641580) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 9150666053121420951658) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941351) (lf 7305703363693911605260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3539321) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 1080962874132201524) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933703852041) (lf 1103478676869480486) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 882787994900365334) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190661) (lf 102259413696523) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 981890284365807674) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 7453151213295266594824) (lf 5839151123) (lf 5839151123)) (node (lf 2105581) (lf 108863999754272) (lf 2105581) (lf 2105581))) (node (node (lf 12617728148) (lf 8412490000317058220056) (lf 12617728148) (lf 12617728148)) (node (lf 136902151184537) (lf 123159664312392) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101288655) (lf 7453277314084833198088) (lf 15101288655) (lf 15101288655)) (node (lf 3293463) (lf 7969885249331675054128) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 8486367059599694495788) (lf 15503646887) (lf 15503646887)) (node (lf 13356277955) (lf 1103512759717183496) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7453160227091591118868) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 864774695634010123) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1117015864970772532) (lf 7449485359) (lf 7449485359)) (node (lf 14027415749) (lf 1103512762401538096) (lf 14027415749) (lf 14027415749)) (node (lf 16174948529) (lf 7231889371298733047830) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 117656804573256) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1035947773545726010) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8781325793804024987656) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105593) (lf 6272640672762163413028) (lf 2105593) (lf 2105593))) (node (node (lf 1564831) (lf 8855256894083166552088) (lf 1564831) (lf 1564831)) (node (lf 102816351084699) (lf 1053967664244621384) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821457) (lf 7674728314962298044424) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 7305793463174249873470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515697) (lf 1035947772606201900) (lf 1515697) (lf 1515697)) (node (lf 15369543875) (lf 1103478675661520916) (lf 15369543875) (lf 15369543875)) (node (lf 1071985919098699946) (lf 828753600833699860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 936845489248239752) (lf 963864887317676076) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 8633941017687197483062) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 1103496271203270726) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 8781532967083465801750) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1117010364392734806) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957911) (lf 963875879145504832) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 936823494652723208) (lf 16577650887) (lf 16577650887)) (node (lf 3285391) (lf 8781623046772594769956) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 119856968564760) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244535) (lf 8855464093750886432854) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 6493920523659648335884) (lf 15772442787) (lf 15772442787)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1053965468308422680) (lf 12148056227) (lf 12148056227)) (node (lf 12819325087) (lf 1080989269927788644) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219110) (lf 101164465258508) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187981) (lf 3539313) (lf 1187981) (lf 1187981)) (node (lf 8633913990596238000266) (lf 1008908583192444980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035945575395639430) (lf 134703462531104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110620845065368920025317422) (lf 7674737328758622568468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 100064618414134) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 1035951071812173878) (lf 16174817457) (lf 16174817457)) (node (lf 1513271052884099088) (lf 7969624018563054534664) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781975) (lf 792724797103849504) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550660251) (lf 136354475335800) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 1035951072483262528) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007638) (lf 7969741112153366380552) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293453) (lf 882806693443436586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 7896026213243641315372) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595545776) (lf 134699301470216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175128805) (lf 972878683977744396) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8486466143189543338036) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1103496269055787046) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 6125057705276382412822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238247673875) (lf 123157785698362) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 119859250266170) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 5682272789415183171592) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 891817184522125344) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1117010363385823304) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843407) (lf 882806691161735176) (lf 1843407) (lf 1843407)) (node (lf 3244315) (lf 972881985465417790) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 123156845625388) (lf 1368229) (lf 1368229)) (node (lf 13624729795) (lf 1103472078054785036) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 7674539170375017906196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 123155503054855) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 9150639001836842729524) (lf 4228243495) (lf 4228243495)) (node (lf 15906463885) (lf 134703731900490) (lf 15906463885) (lf 15906463885)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 7896026202252887867526) (lf 15032975367) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 1026943872825851962) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 7231817306008113594376) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018097) (lf 7969759141945038684196) (lf 17249018097) (lf 17249018097))) (node (node (lf 1297054836638023696) (lf 1008908581313396760) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 846779546229620890) (lf 123159933796438) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 7969885227341442498568) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 1026943871886327852) (lf 1400875) (lf 1400875)) (node (lf 47833655337027) (lf 1103490770289606676) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726061) (lf 8781397857995132813332) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 119858310512651) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605713) (lf 1035927976699035702) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 1103500669518282826) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7969930271034297679894) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 15034171531) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 1053947873035092032) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 6272631650169745866760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1080947480969412632) (lf 15235080355) (lf 15235080355)) (node (lf 35738356211743) (lf 126458871365734) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542244) (lf 7305577262904345001996) (lf 195719848542244) (lf 195719848542244)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 8634040080386325397528) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691405487) (lf 1053967671760863332) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789637) (lf 675616912067182604) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 8634103141776224976940) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687948871) (lf 134702523662358) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 7674638249566820237332) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570256915) (lf 1116987274648551468) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333678096) (lf 8412679167994082541622) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 936849887898239002) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 131956025982987) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 8486466149786613104704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 7305649318299359805448) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 8855464059666025971736) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 1117021365481701482) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 972854491231813644) (lf 16040911015) (lf 16040911015))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 981890283963154484) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 134702523777060) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 7305604289999667413014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3556974613) (lf 123157517230134) (lf 3556974613) (lf 3556974613)) (node (lf 3691421747) (lf 8634103147273783115830) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 6051198663690790535176) (lf 15101206673) (lf 15101206673)) (node (lf 25233924214) (lf 972868784883023904) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703129) (lf 8634103152771341254720) (lf 106115288703129) (lf 106115288703129)) (node (lf 136354476007576) (lf 7305676339897124077576) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260687) (lf 882806693846089776) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8855256905078282829868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1597507) (lf 134702523547656) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 7969885229540465754124) (lf 16712081637) (lf 16712081637))) (node (node (lf 1433735) (lf 117656804573195) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 1053962171652587572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698537163) (lf 1103500667370799146) (lf 14698537163) (lf 14698537163)) (node (lf 202317723467824) (lf 7674584207470803320854) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 47832447049751) (lf 963875879145439243) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 981902378993893434) (lf 1482805) (lf 1482805)) (node (lf 679957) (lf 6493929528659879837704) (lf 679957) (lf 679957)) (node (lf 2105583) (lf 972885277557686304) (lf 2105583) (lf 2105583))) (node (node (lf 4228112411) (lf 8486313005409049673752) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559987) (lf 131956025983048) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794255) (lf 1071957875511640072) (lf 1794255) (lf 1794255)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 1008923975818592300) (lf 1368201) (lf 1368201)) (node (lf 8338874188302428700867) (lf 1103489670241091596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 936830091722489876) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 1053925882802143243) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8855274924974350483510) (lf 12819243183) (lf 12819243183)) (node (lf 129756332376260) (lf 1103490773108179006) (lf 129756332376260) (lf 129756332376260)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 119861129830486) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 8486529196882861523002) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667287) (lf 747672307484590088) (lf 16577667287) (lf 16577667287)) (node (lf 17248821441) (lf 972878685588357156) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 1117012568717590614) (lf 12953559221) (lf 12953559221)) (node (lf 15772459235) (lf 8781623031379431981064) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7969930296323065118788) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1026940572009267224) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 1080990369036763238) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 7674521151578461880332) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3309935) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 7896026217641687826484) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217821735768226848774) (lf 1103500666028621846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929871) (lf 972878684514615316) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 123159933534262) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 6272523563778688778248) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 7969885237237047148570) (lf 2040055) (lf 2040055))) (node (node (lf 972878684850667668) (lf 125359358771207) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653868811560468630) (lf 123159933616192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 6494001586253917896712) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 810742495758942252) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421881) (lf 8855491123045232099428) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526567) (lf 7969741114352389636108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 119858847612980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933703852101) (lf 1103492970386636836) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194287) (lf 747680004065984534) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 1080963975187660854) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 8855491097756464660534) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 7010429355525432049672) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 936845484885409824) (lf 16711884985) (lf 16711884985))) (node (node (lf 12684845197) (lf 7895981166252251250712) (lf 12684845197) (lf 12684845197)) (node (lf 136901614280857) (lf 8855491103254022799424) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410684874907) (lf 7010555456314998652936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7305793455477668479024) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8633913990591875072044) (lf 15503515811) (lf 15503515811)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 136355549855972) (lf 6272568606372032331796) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695919) (lf 774702707851493400) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1035951071677956148) (lf 3288719403) (lf 3288719403)) (node (lf 15772377291) (lf 1103490772168654896) (lf 15772377291) (lf 15772377291)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279848181766) (lf 1026926274868150283) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 8634040099078023069754) (lf 169328347742228) (lf 169328347742228)) (node (lf 565269) (lf 7453160220494521352200) (lf 565269) (lf 565269)) (node (lf 2023615) (lf 972886377069330464) (lf 2023615) (lf 2023615))) (node (node (lf 1302683) (lf 1008906382290108440) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 128657893703752) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008926177661403294) (lf 7674701293364533772296) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3195173) (lf 972891881070067792) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 9150548925446248644652) (lf 12416491657) (lf 12416491657)) (node (lf 6778593349) (lf 1103464382010146836) (lf 6778593349) (lf 6778593349)) (node (lf 1071986469458690218) (lf 7674584206371291693076) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456905) (lf 810742494416699403) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 1008911881861595190) (lf 16040452267) (lf 16040452267)) (node (lf 129756332327052) (lf 1103500669115629636) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023635) (lf 7305793441184017317910) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 1035945571099918422) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512780695877238806) (lf 8634112156672061128762) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134471) (lf 882780298318970888) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 7674737337554715590692) (lf 3219847) (lf 3219847))) (node (node (lf 3422871587) (lf 8633941001194523066392) (lf 3422871587) (lf 3422871587)) (node (lf 1548469) (lf 1117015867252473942) (lf 1548469) (lf 1548469)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 1117012564556840984) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 105015911309471) (lf 1117024663613931632) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 738667307118886924) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1206973497100812292) (lf 3441009) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6862972516324592599178) (lf 8855256909476329340980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023109831) (lf 134701985955872) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833871) (lf 7674728321559367811092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 119858848161844) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1080983769551077430) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843385361) (lf 7305541231908302716936) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023655) (lf 891802890870751264) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845061103626) (lf 126458870415371) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297269) (lf 1080983770222166080) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 7305658325498614562824) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 7969930279830390702118) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8486313016404165951532) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 1103458883646619656) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7674638245168773726220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 981902378591240244) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101460473106039095364) (lf 134702523793446) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040943791) (lf 891795194289324054) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 963872583899070522) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 1008911882130030650) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 7674512142180183867400) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 114361557975072) (lf 2105533) (lf 2105533))) (node (node (lf 12617728140) (lf 8486276976612030644248) (lf 12617728140) (lf 12617728140)) (node (lf 16711622809) (lf 1026938369496236104) (lf 16711622809) (lf 16711622809)) (node (lf 1843419) (lf 7674638242969750470664) (lf 1843419) (lf 1843419)) (node (lf 3490073) (lf 7969930285327948841008) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 8633941012189639344172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 7674521155976508391444) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 83571943997464) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8486529193584326639668) (lf 3154468903) (lf 3154468903)) (node (lf 15906513099) (lf 134702926594110) (lf 15906513099) (lf 15906513099)) (node (lf 9445818464107209818288) (lf 7674611229068567592982) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782161559) (lf 14630322183) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 1053962172055240762) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 693629111553441800) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105585) (lf 828753601907441700) (lf 2105585) (lf 2105585))) (node (node (lf 35736342749209) (lf 9150404799263056248856) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221098) (lf 1080990361923141704) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345441489) (lf 7969876220142187741192) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7969876249829001691198) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 1053962171115716652) (lf 1450121) (lf 1450121)) (node (lf 15369543813) (lf 134702523645972) (lf 15369543813) (lf 15369543813)) (node (lf 16175177963) (lf 7231871355800711905300) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 963864884028997643) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8855301946572114755638) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1103500669249847366) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 10330573011789929414664) (lf 15034171399) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 119859652919360) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 972852292208558088) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 15235063971) (lf 123155503448088) (lf 15235063971) (lf 15235063971)) (node (lf 35738356244527) (lf 8634112172065223917654) (lf 35738356244527) (lf 35738356244527)) (node (lf 8634112179769926238370) (lf 828743704692031500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1080987066072694808) (lf 15369281699) (lf 15369281699)) (node (lf 12819292335) (lf 1117018066946818148) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 882782497342226444) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 8412553066105004310580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035945575865442438) (lf 134704133701664) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503521126143666798638) (lf 7969885233938512265236) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29138736029715) (lf 963870384875814966) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686353) (lf 1053965470321688630) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226540187664) (lf 8781280757807751200776) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 101166210138144) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698143899) (lf 1053967664244621323) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 1053965470992777280) (lf 12416639129) (lf 12416639129)) (node (lf 123159866687640) (lf 8781397851398063046664) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326221) (lf 972878685991010346) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 981884785868062764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 1103472077786349576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711999717) (lf 1071957875780075532) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302667) (lf 83571943604235) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 8855401024664405458996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486230763019452426) (lf 1103500667102363686) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1974385) (lf 6272631657866327261206) (lf 1974385) (lf 1974385))) (node (node (lf 47830433718291) (lf 1026922976333217803) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 123157785149498) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 675614713043927048) (lf 14698569875) (lf 14698569875)) (node (lf 140753864851644) (lf 936853181466918944) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214846491) (lf 810731500642664472) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 15034171464) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843359) (lf 891813890416492552) (lf 1843359) (lf 1843359)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1053936877918814252) (lf 12416589991) (lf 12416589991)) (node (lf 14161600707) (lf 1103473177566429196) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 765693303332274196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 123155503964184) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 981886985562439734) (lf 7449468967) (lf 7449468967)) (node (lf 15906513093) (lf 134704134553680) (lf 15906513093) (lf 15906513093)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 7896026205551489900678) (lf 15033491528) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1035951072080609338) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7305604282303086018568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018081) (lf 7305703376888051138596) (lf 17249018081) (lf 17249018081))) (node (node (lf 1297071879269629976) (lf 8412553050711841521688) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953559227) (lf 1026940576170016854) (lf 12953559227) (lf 12953559227)) (node (lf 7181475939) (lf 8781541966586139164680) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268844169) (lf 3457383) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 1035951071141085228) (lf 58827831877675) (lf 58827831877675)) (node (lf 56629748359235) (lf 1103496267847827476) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177957) (lf 6494019607249497178132) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570207763) (lf 123156846141484) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 1053942375476953142) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 1103500669920936016) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 8781623039076013375510) (lf 2007221) (lf 2007221))) (node (node (lf 119307280507029) (lf 125358956118027) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 1080969471201968192) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 1116976278525247512) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 128657894621290) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p34088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42862f980348fdf226c3f7481b81be42d240cc2d301c6109c18147e3a1421f8a201c8190805128603884a0888721ac40d443b88861cdc21d47b9916e1ee283dc2d101b241ec15290faa1ab020c06c82a9008602523eec01721aa1f7289ec0f902ca052289dc08d039e44ca89cc45508f140160479004a0eb014c80740b381661b0483a424380ce090a040c06b01011e9e3d380b2832f03ec0cb513780861f5606b87d4a26b03cc28080d0a26703cc28180d0a2630c34068512f861e0342896c275087d44ae21381daa203021c85e47a1816644043d05129905e1e22893c39f070d441e037910690f7186c450887aa23b113c3d1c0b3223a1e8a262c44f0989426e84d80b2a24b0b5c83d512382ea0772421c8b91085448604782e301a1447e03180b30f4222dc3c48079000a41fa88ec8b9108612fa84ec0d1011606da419c0b3213a052a3d2c0b30f421e9445b88a70f1220cc03b80070911444e05987a10f4a22dc45387891066444c24444d38122134a88dc09309d5446603782e501a1445e258851880f7438c03d510f838e021488751158d82146a889c00700f144461b3908aa21f04041b390bca21713cc031844f22154436031910b8956122a884c77d0129441e315849e8f571eac059510581661e8445b878900f1440e031816b0295131632a84c4a20322dc425851aa1ff430442750fd8f4202ca83ad075060d41fe83f82429033206405948a19176228437150fb812a436686c87dca1e7018c87950f9a1821fda87bc0dd21eb018c03d50f3807a01d2878c039012943be0b580dd05a2422a876c063212543ae1fd81daa14f109c183508b80c6429c43587dd04820044002908aa14f018c3c887b5214d426e84d824690331e9c4468818a11b02cc84681e28edf005c059876f0ed91f9e43587e6a1d301b40e9856902b520b6453882ca1cf04248644839903a20e23bec77d016543963d180b28eeb0ef40598775032d4066059851920321e8286bd0d70859438e86181daa1c343043cc4283877a0a0a86fc0870505203e45d880ea1bb1ec43e350db8fce4366435879ca1af22b441147798ef2215286ac86b0eed1e0e3c1885c915b22bc45647a98f5202ca42cc8bb10b12036194834a8f0f10a43c3880c84b309641c350d3a0c60d22868c5250dad433e1948348a19b203445e88a90e4d432e28280d0a19301b40e8837902b11f8645b87e0a18f075406850c583da185c12447d9914e1f62861c7c72183229c3c650b580ce42d285fc16b03b542f603280b3213a054285dc8bd101942e622b84ee8133020c1548098a16f418c39350b5807601d2832d0650e4d1e5e45c8796a0ef41dc18250b389b21b5a842c6e3210a21ba854c08700ce07b485482850fae22e43f1509ba1361f6284bc06721511f560df80b3012e1df63d088b70f291de6059877d0f551dae3ea87dd0ed61de43c48837212d42c63d280b2a12f425c03c50af8166122c3d290ad914e20ca855c7dd10d620da854c1ed0485429e03a80030291429604a830321471e5c850c8b90fe9427e84e80b2a133426405947b1914e1ec284ec7b12137229c3d250998f4e40ac0a447fb8ef21fea84bc00709151eb645b87aca12b019401e80dd02d6424e03a9073816641cc3c447bf911a1efa843d0870fa9211e45b87d48f7722e43dd482f916e20ba3bac7bb0edf22e43d1400983321eec3df876f0eea1e8c42380b3001212fa848c7c303b9423e059908da0e61f0a3d9c7b3111a1f6a845c14900ea42263d69087916e1e227fec3291ffa22a4842c8bd113d41f6047907ca107022c04681b6a047024481150818ef21f72441c8bb110541fe3ee80b30ef21ea283ec2ed053506a604681a8a0f707b412041a9822206a283cc30320ef02cc83ac7f320e722dc3d0489984da11123c0c7811131202e04681a88f0b1d5c355875283fb1e1440541fb83f607f437c507187d641223c1c783116541be0ab838aa0db0274277506b8e061c92828d051101941a619490678e5241961a5906391561ffe45d87fea0bb1bfc82e477f915a1dfc4118428a0c30fbc39f505f8e1212142ad505d86660d6240fc1f500691e1e3c3881ea0b710ac1b6881f100f22f44035059864e0d2a82bc14506d9415629486d6a0a71c3c3a947b78f061eda828c8bd1151218645e8860a09f0f641ed8341053120064578800a09b00bc01885f6a09708041778298a09302740db5047828a1572822c6e7200d410e176829686030c040ec842ca0830bac14c503f8cf6133c273503d87b20f7404781f305da0a6281dc1f3056e0a5a81cc5770ade046a81bc0910a0e117426950358dfe0e941f38356a0671f5445b87f2a0630f8c1ee502f8eb60fa439f502d906a40ae44687b2a053126c31086290df1409e1f0833506ad07de06180c9006907d60fa81f70df1409603885070931408e28484d2a0431444068501f89e6147280ec6fb0e1e1cc280dc5030a59406645b884aa02f1c3c38b864ea02b175439f50138a02404603884550935403e03580f1010140362808498844b08dc1128034a0170fc439f50098dd2401e1f5873ea00b0bbc14d500383f20a5a800c7270bfa3ffe4558871917621c27fec5df0dc53fee382858b0e512fb62c18bec9ff31c1c3944ff78e521b6c1a44ff585fe1b1a7f9c32b07ea0efa7f8c1f905d6095a7f7c2ff0555) (ReplayFast.packedGroup 6 0xfa4344809f058d1f8e16783030fc6437a924c6850c19491e16781eb05460a12922c2a9012a428e8518304a487072c0888160a483159491fc50d093d488e2839222a13f070484f814ea47b0ccc1f78358a47707341e982ed084548e61e99042a46f101419d83d6a46b02940dd5233888a46442ec52318bba17f2917c5dd0ef548b61d7922b82660d62914c22706ad463e3b0873e8ebb1bec3ae918ea44f19dc39f5225876a1cc2911c45d093548863ae873ea43f0d3436f8600a43b20141a4521b8dea183290cc46f0bf5485e1db8730a42b0cd41ee52138106021c8fc5211866a0d6a907c3a706b948363b1873ea4170f9c39f520987ce0d62903c1a5240b133c2d852039022200440652018bce19b28ffc6fd21f5265e2f585e90069260e4cb85b71305196e04480870cb547f61f1873ea3f71abc06851f985fe0ab28fbc7f1055d47d6147866ea3e70a3c1eb51f186520f128f7c1f3053147b6044808723c947ae4568884a3d31d3c1ec51e78a0614ac06851e58bbe197241bc067106e42b484091e3a162003412151e1811213ec436509da0e20fac84e51df88aa126285cd0b909a547763cb88309c6f038406a80df1c6d44a6245912900f1476e2f6866ca3b344a403b4faf9f663ed42598fae9f67129c2568fb2a3af475c6b980d51c45475e06e80d71a31475634484eca3a71b34191517b812a45ec0ee51d1884e070c85a51cf873e05828e6c1c906ce05228e5c15902c215a40c951c988aa15dc8b851778cf245da3eec7dd0485471e05281b6a14300f403c46338bea4282316c62d0c661be28e2c2e70645117e230845f0df1470e41c84888eeb021c16c8774a3830fbc1ab51bfa10e090a8dec501093546ee13b8dc0a373061487451b783d243cc8438240a36b0ccc1ab51b38072025a8d8c06d03a203428d7c4370e7d46b601c84b1235742a403b51a983a605628d3c67b0ce546963e68214a34719dc8d0c6a50ce1467e06a919d807201d28cdc75b0ea546660ea8422a32f1a048cac7570e7d464e39785a6a3230b9c0ea9132a31f1a0439f518d83aa4082881c1eb050a440c10c518b8bda19ca8c4c4490911461e35380d0a30b04240b051838c1e126a8c0c15b006212628bfc1dd22fb025c8bdc7970f89408617a9020a2f314342bb849ea2ef179c3395175a1fe14628b9c60b227145c62868498a21b43043d8910d00ed1e7607180410f3945be8548074a2db0ca41df479d854a1e728b5c531229d45a61a487ff104210a28b3c6d30da21cfa8b2c4b50f1a43d28b1c4b521e9458639785a2a1bb077486e814a8dc72054371515f805e08e2848c86d212145762b4815ea2b71154250515981be0a94446515783ea08e28aad0c100f1454e2879010a2a31bfc37d83b8a29f1dec3fe514d8892122a8a5c1d1229304240ac42c580820252160c2c50e7a0b028a3c67b0e7d4516017811306b208e289ec60b08f1227e433889ea26b0eec2128422a24b430403a511783fa1b8a887c67d058d44362c0814aa213422403a479d850a1f9c3ce809488b3116c22c86f8a03b1d5480e51038fa21f9287ec2d121e3036402182a9213543be1aa90c580b604e2854c78b214f1e5c04b438d8fb209021c2c3850de20e32852d0ab09150026044800880f7018c03d509b8106429283dc08320f542560419108a0ff019c83f502980ce426a45ec07120511dae034876a9177070484a4283810e0a0a45cc0e1222d22de16990a6898b022426248af85ba443a453c069218922960e0913c914701c489a489b8382440a448c1c121dd223e27a910c911b020c878488b85ae42a203cc06300f101d6031807480ef018c03b424180ce0902142c087050906660428198833702140cd448d80d21232245c06909150256041809489830224260448980d21222248c0690921123e034848e848b019c122424980ce0922123c067048d05460328150829701940a5414d80ca05320a7c065029d05260328148897f022425f44c38112130a04bc083012d21f6457887c90cb22bc4324809915e2022439c8af10e51fae45d87ea8ee3229c3b847d1914e1f42436c8b721f91da645b8768908322dc4454829916e2102413c829104d20564148814900b20a440247f190521fc2433c86d10cd2176436885c907f21b441f48879136221a43fc89b10fd20f644d883c90eb226c43a477b917a1dea440c8bd1101207640e889090ab207442a486b90d6223a3e9c86b0fa51f2644687c88edb22e43b6482b917220aa3e7c8b90f9d1b8e45286e2913f228c371477b913e1b8a00bc77b002d1dde3bb80168ee71dcc00b47718ee2005a3b6c76d002d1da63b48016a16b037403190b4a20f019c8924197837e065a873c501220d412e047904aa083023c8205043811e410a81dc08f20754036038900c86b71bfc1ad425780de095a14fc08f053d0a5e04782968533023c14c429b811e0a6a801c08f20050a76047829c893701c424d415980da05620afc06d02bd0586036816082bb01b40ae415b80da056a306c6fd0c190d6637f835886bb1bfc1ae43578dfe0d5a398c6fb0e611276038849c893f01c424f449980e212620bec17d21cd409e37f9026a04b11748124ff180de3fc28a1c4e30e7d45063ac873e8f1b1e34453913f8f8e077287dc6850e7d438e0848138a16b438c03a4197810a065a03dc4b500f5)) (q (ReplayFast.packedGroup 6 0x495a727c61705be13f4063806d00c20094044844f0fce194432a82991c9e37cc73f8e5f007203540b581c124af01d48609256a6cb23942ce53639f8e44f62538fc09e0b009c00c913c9c77154c038806d1f8e3b8c79a80dd26c63c14080889b20561e3c03a8039007e38ec2708fbea6c706b406480b70a5a01c466d9166a6c316b426d81b2a6bf05ac7a0535d80e201b475b81671cc54d6e267866ca13f0d9c16e909ea6b3154c2ce535780de01c40358d9705be0b746ef87511b954d5634480a509dd4d4e327827504e2183c6d88d8526a307a4989534f8312169a88ec08922394a360e2928ca69b03140118dab10154d2e01380190c9211e29a4c5dd0bf54d1e960872aa68b0d9c84c533f841e180a992c06b0106022468984db1b814c6616f82d11b8e1b346d648e591ca4c94397895f00e201ac0138019267e36fc98c933aa67f01ac01380190956128c99f5343a67636fa42bc70d0a62215c2a85129802a001489453418a62417a99fd3191b794cf6038933d095612c4749533d80e201ac69984a31a613946036806b1ca104f60a0813d0edd4cee25584b11f7d4ce63c4882f091147768ee80968c13009c00c860908f14cce343873ea64b4c9499988e512be01c403580270032192c46f93391bba128c23c8dd6a67301c403684ab1df205ac7a75337a1e61e2411f886ca6674ccc992c3b7203945a61939168a63701c4037806b095212d46cb4feda29e0d22472d31b076e23927ecd21d2461379e038806b1bce185c6ee4f5380e201b477e8feb06ce185c7ec87511fd92396992931b019202dc038806f00da01ac13a82710c8a193429693331bca3bf47cb8feb1ee63d4c7db816b12be0b4445f88e5090622ea999d33311bd4cd6037806d00d63674769816b1e4d162646f896b0b12257a999c58f12bd4cc6773816b1e714cb6996806d00d64cbe6e2816d1a913946728932f1a5a01b403581651a914cbe0368e51265b01ac6b54e61804600641f781389ca339840b581711ca1398673081671d654cae12487b302a11b4606480b70da14ca68b3852ca46b0fc491a532787ca06940da53258e5e4c6a991c7ff06954c860b581711cad4c7e037806d08320cec1c7531d80e201b40358ee31b7e05ac79a48d791ca235c24288d8a437486c1ab531b804e0064326864b08f2032405b852d00e201ac7e38dc31f82129c4af53198c9611e2963c0c9016e4b1a98bc78f106a12ac98ac489000e01da989c2d120fd1dae3b58242a0b707140e3905aa6230f8c1ec530f8ad6060c0ad530d83d24c2e16f8242a61314648aad155109d013602680e9010120b6416884483ef07dc24d53078a1e126a982c5ed0ce94c0e79184ab1e494c0605c85c302c14bfe07d8198a5fb1c6c3a9525785aa036485850db8b56202a424c40b24ad1f9e260869d10d62122141c3bd054a0a0c0cd80030022436a141c7c10f7e1f9c3cd8283000a02526d5c3e50e7d358e04380851b560f4c6b150db859e436a97dc1c50202054297cc4650df14bde16b8248a5eb07240a852f380b61832978c3f1036e06ec085880aa5df16ec38285b717c94bb685c84eaa5d70e6421f52e982b60e3a91bc3df246d4b9e04f868909d54b963b185250bb1487e036815b0052034242dc8ab10e217ea36ec3df0e7d1806237885b0aa21b743708601257a0d2a42dc85b10be21d4402921ea5c71b7c1a652e188de4b7e2ef85faa5bb0e5491e52dba5b621d42fe86d90dbe1c9c831834ca5b7200c458834d0db61c9a96cc4cf09d90b1e1f88689014a0b1a8c5c091011e462a96bcfc51b8e129c7e552d59b223e042538f82a5a73ddc7c286551f154b464398896a59f177c2fe921da43a21e2966c08b011e1a1c11982c8a37f46fc03c485790ae21842ae47858e2e1e12965c3f30ea54b261548e30a58f1b2c29652c3818602d4048808b005a006c961847909d24b1627686d18da214b2961c0c3016a024404586850c8e4a9a94ec5952539468633b91a0a58322ac3ff880ca57f164409390669eab1a047aa52bd90ea200a95dc8ab0e4d4ae6045808d03714ade1f59082a56b13ec350886b0f513d56048808b0a4a13aa75fcebf06ce3d52959c27f0cb1415e3869056a5530fb495452ad87d2022c04792aca5631a0c16352af910e204a8d0c091011e4682956c311058d4aae2ef85fca553089c164520b8dfe482a953c52d09d54a9605f80c10116023421192a387d606da950c3eb087d4a7e37f9060a53b1c4c398529b8d4a1b5a94cc1ff04021be294bc7370e660d0437c820107b94a5604382cf0f514a4e03381e90ed14a4627d844f0c2e1242947c617091d4a360808832a51703640718d08842b07a410a528982de053a943c65105314a167e184b11f9d4a0e287849ea5030b8c159927f83e60a5a93ec60324f73ffc39352798bbe180293bd25f01a202341ee51eba3d6196293ac6c524e71e044585271a3b21222937ce0302de37a2936c2d105aa39f286dc2a521b538ae16782d11c55436e04a90db21bd49ae31b8256a4d3195426052678f36025a932c1c50202066a931c0db0d8249160219244a4c30b9c2115109a212052a92fc08f05da034292ec67b0cdd496e26a8dfea4b3045c1e892578b86202a92ac1171015494e3b6878aa4a301d43c58797111920ce0328832a49f017c01a524d8bde1c7c37c524b862e) (ReplayFast.packedGroup 6 0x6463d89031a474cec7e04c7b8206114c2e885d30fce18f406e807100da008c00c8e6102721bfc1aa873f0c12348c2558eef18f63daa691c0dd00da3bc47b68c7b838234823f3c071004e00644b589a708f206243f349a79e6e12ac79a496b9e8212ac7a2490388f21f9e342883e8c7b009c011801902c618f423c81390dfa1a142e990608c7b01c4036863d09564d7c777463d8ba23bc40b58f448aaf17447e044538aae2654229848512d5155e2ab857f08a623944648103019202dc038806f00da01ac030802700321f9c481934f1cf235242ce85a708f2154c38e8d6b02c618f4303852d133618ec6e1851709ea427c3a88dba9207040c22985570fce032405b806b120636f42518e5f1b85240e2ab88e5269e040a3f3c027003217fc25580c9016e01c4321852d1cb64d8a2abc45311ca267406480b700de01ac2c687e71b3a155c6eb84a308de379448189908aaf23944ce858d00d61f9c0368d5308a611a439588ab10b215442ab896b92f2170c4b549038a5a4b1c31e8de713291f9e472899d0b1a114c25587e7004e006423c80c9016e01bc324852d13363e5c39588b10c821e044ca86170d851f9e25384ab019202dc0378fe71f223994481852c88a723944ce8103019202dc038806b08a616343f38ddd1fc212c42378feb134e26423f3c8e500e201ac2ce85a702c606246df933b1c751b461f888fe88a7040c3f3851311ca2674464807100da01ac013801908f2163463d86d11bba3f2477c827108a6192413a899b1f6a145416888bb1e9d31ee013801908f22324038806f00da01ac030934f0b3a36fc98e8f831dc6154c79a80e103823c147b190f30f12192432087ad133626540a78515266d1f9e0818027003211e406480b711ca1f9c4d3c6490a59236e45587ff20b11f9e4ce80711f8e4d3c2c68fea8da301c40378f9526363e4a229cf71096a3dba081c10300e201ac69984531d3a038499e806d1ca6398c0e0816b1e0a348473646158b66236a229c06b00e2040c699806d1ca6114c2e88e9f031a05bc2598e930c2a160446c46158b66269c27081b288a7040c28980c9016e23944ce852d0c92190c4c889950b1a23944ce87030e4a22c441e846f096d040e08184a708a618543f386d09207185c32189948c2b12ac7468c7b04ea240c74344538206129c25684ab00da114c30a8e571d2e399c06e81c126423c147378d218f1a43ca30ac06d00d6174474c8e591cd206340b5861511ad269e062802310160f9430cc4e10375185601380190bff190423c44538aa61f9c03685b308a6395c74b8ea31e0a18242e98e6f269a399c72e80dd264204048798595a112226a229c7e70baa174474c860909c211469a681b2820701ac696810308a223942ca8d390952129430c8d370c2a34c2228c06b020617fc691899d1192058c2a9806f1a5201b46908061134e34dc27a84a91a4a0704072909f08a2114a691c06d00d6165c0c649a782c6154c0358e7d1a4917fe0358d2d0bfe12a42528d371a62186430a88df0b26267230ac06b187201842d985d509aa3c143048d251a6a349c270934d011213e468191371a4517fe2dd806b0b4e34e2081c06b134e040c47285890b4a34e2081c06b00de34a40368d211a5a34940e08e7f1a72174469b933d09ea128c072872f020612142ab85590bfe186430a80830112340c26d8d348c3301ac0378d2905a209d469545ff80d634e4696872f00de34a40f481f103de349c43788a90c1617fc39289a28c2b070483f41ef83e207bc3bd410380d601bc694806d1a420184463897508a234bc16e8367216242f485680130206041424886190c2a3a12697c06b08a734bc69d44518c2e0b7c85890ad0922004c2298451217a0da41b28e858e4a3a0e3bd88a89cff05b42aa88d8934f01ac692806b00de34a40368d2100e2009c00c818d0afe4d942e8859b1a6e4cf425184790c0e39fc69d8617134e3a0638b863a9cff01ac036818d0ba234dc99e8027003211e407284a309ea166c2bf81631a4239fc2428641134d39fe035806f1a5201b46908061118e427c697c7511a5d269e4d3896f0aae15642a887830e4939f6036806b1a42070406480b70a5a01bc69480711a66018436a92c71a5634ec93680e309fa185c73d8491001e004c4194e7b906a42b481590b10016052a73cc06f00d636749a78d90907f008c00c929f027112ee39584bb107e22ca73bc0850fa939ce42187d6843707a4168803d01ba05ac448807506ca1e243c5834b108e1f3c10d9349048539c616e91109cd73d4c1214e659fce4b1c7f44e5f8c8614b272dc8e5269d393e3ff834e98f709c4737490380de39ec16880df03d201b472b8e672642070487991110f123a4442387510486185c75247e7804e006437e847918f51b4606480b70a5a4b1c36889030fce22361f291668fcf01bc73b8e9b0c2e0b7c27e86bf018e00944468e95089e1f9c3288655053e3a02446c06f1cee1b5474180df1d360b7c063802509b2459c6fd83f1052e3a04152909721b22232481c6d50d7e1354270916707ca240c1f88e4e920701bc7398df107e201bc73e8e79018e009414b86711ce20a9432a89029c9f01b40308e4f1cb63a247358ea11c0a037c168816b0382022427c8e558072424a727c06d00d6018427e8e4f23ae399472a8e851bfe05ac0e080830072))) (q (q (ReplayFast.packedGroup 6 0x24bc4d283670c2e3f6a47ac2ff121224cc4a892c120d52306460883b85a212b426a86631c7a389c724827109f222ec714466385a2037c256806d00c200e404a879921821f6403a933102d609c478d81e911da050412042bd894e12b43f38759057a198a3f3c4b919dd0af625684a7018e01bc0368061004a1cfc26f8ef31f223ecc26b80df05a23d1c7f281c10d1219ec27184f90532391415e8fa28cc712b425384ab19fe3f9c304873e8437114c15a87590436176225bc2d7212d086e21b82b500da01c43318ef91e9e05ac06e821b1fc200fc03a806d00e23be47a781c102d603743c6421b856a01b403886631df210dc7a7806f1f2a3f24289846904e212dc7b8883b10e21ffc13a821b1f69198e2298103056a10dc3ac807100da01ac25987e71f7e064433147e788a60ad497284370966114c15a875900e21f9c7a088f504ea3eba47ac07100da3bbc0e0816b01ba33ac0378f8d11220d7c1b38fd511ea109421781e30e7e1f1c27190c1233a390a47ac07100de3e341688ceb018e0314030802508461d447f183e50e7e135c344867b09c63f7414c8e4309f63e8415ec03905791f9e2298103086e1d6425c827109be138439f87e707d60fc43318027003211e447a83b70b1a241a47ac58d0c9623c64d582ff12a51fd615492508fcf01c403682751dba3cb471a8f5f02de037401c90a921e51b760e49110886f0ad422984370bab1d642ec443788a60ad4038806d00d6175421b8dbf1a9237146b58191265a39fc94e858d11d518163e787f4886f114c08182b500e201bc036806b00c210dc13886dd0fce37746a98d9d1aee362c6eb81c1009609d46dc80e30c0a405447681b11a3923b616881e90552425404a84830f3222be3ec82428c0b01bc0358d9d05a201c46ee80c700c2009426b86890cf6138c6f182991a3a13e430247e78206114c15a84370dba09c42ea80c700e201b40358025115e35346b88d871ba205b402582751b6623c439f86890cf6138c14c8d170fce233c1d588ec91e301ac03882751b66038c0368d4d038206c41f28d1711e245ea457c06d00d612946a58d6f1b0a15540e082751b62038c457901507e201ac47a82a90362345247ac5bb11e922be035806f1b2a0b446c280c700c2009426b86890cf6138c6e982991a2a13e43f3804321291b76038806b18a631342528c4a8c0b1f9c84a44378972137c27084d508a6040c15a85d500e201bc036806b04e2181436e88fb202a10bc21b81ad1b5e36cc6c78db91ad2351c6da8d111ab2155427c80d7115d23ee21282f711f60fa416548fb91e201ac94580c700e201b40308025052e230447d8903123e361c6a08d8b1aca36240e0890f09f2423a48fc0432135243e0b681c103c5240e037806b05a20b3c6c648fb80d64a2c038806f00da018468b8d091a32341471581c109f241e2478c0c700d6009415082970fce342c1518d0e8c0b12e426f8453202a0f9430248ed91da0edc1cf890711e220fe383863da16e4162302c4b909be114c15a9015018e09d4012827109c2149403585bb0b6e0fc414b88fb0c0a01ac31e87e700e201b40358d1d1a2e1554682483d804e006423c47e7854a0aa46be463d92e2251417f88f48c0b34446bf82a71b4112e601380190dfa11e215ac4530ba20ad215ec2a521290ad608184530c7a12e406380b700de01b403585d30c0a128c15e8163031236446a48c471b7a35ac304873f035a356c08087e705be0b5c16e82d11b8e368c6dd8dad056a10c48e947e7894601ac6de932500de36447828d8103d203940368d49038213d4419848520fd0af6035802700321f9c15e89031b791f9e037806b004e00644818d948cc7182441f42bd80da01ac41f86091a9635bc0e080e50e5e13d403582bd1b4a021c342868126a50af6063806b004a0af414c86770cf2198c9a980891ba50af63438683057a4d4c0418d148c0b114c081863d00d618146e14613834a0cec1ec46058e5e06242b0c5bb0b4512e631e807100d6376c01380230fce181425c85610a81181631e806b00e236fc39781030312154c2d145678e364c7a25cc63d00d601c46df872f08a6174c0818189189a008c00c84b912ea159c73081390e7e0d4430486f91ba2181423789a289731f9c31e806b00e236fc39784531ae20394081818900de365c0368d4d0afe018448f835f06d20d941b387251b9622ac45887ff107a12e42dd88c711b24d5c3a8874f1bbe13dc30988a1089a243c1aa8d87009607a409e490f921e0ee4406840b126d184e038806f0bb6184c31d896e923f01ac0388d7101ca01b46a681c118f6372c035807100da353406280230b764d5c3a8874f118e247c6ef931f09ee202c85e81011abd31ee03580711ae203942e9806f1b2e01b46a680c7018a008c01283f30b76247c97e871b263e24dc4058d5f115e0ef42798da71bb219a414f47e780d618f403881031b7e0624229872f0b66168a31ec453020618f425384b108d21744038806d004600649b18ef7031204e47a6835501ba05ac0e08d211edd18f6229810300e201bc0368061004e006431e85d10ba61f9c06e8c7b0312348c23c86090dfa1cfc0d68d251f8e3b947838f87010a04047828f65007a07a487987890f5a1da423e889a9a4b0374038806d09563b8c0e08f051a423d8a63dc4530206174c2e88071004e) (ReplayFast.packedGroup 6 0x34ae020808301f207042c480d70f321e543d8877110da08f40a449a780d601b42ab8d4903e2040c08e818b1ad639fc2e88dc48aaf155c06e80d503e2129c4d38e1d09c23cca4d3c55701ba01c44d34557820600ec03a85570f121eb43c58103007607c4256811d00de01b40358061031622fc6978d2d1e723b9c7c484d5114a070407c8fcd09f2113c6954d2f80d6040c08e806d031622fc3c487ad0f1607c4255803b00de018479b8ee51f0e22940e080f9029611f42408d2b9a561db2696c06b02060474036818b0ba2237a695c23d10d9155e0f884ab094e12b47e1855703e2129c0378f8109563f043c887fb0f12210442380c9018e02dc038806b004a14b496386bf0daa4b5c7d384fd0c2e0b5418290970d3a0a849438f9c9a5303548b74d278076429a692c2a903d20b448788099084a1e643e887d9042a09041a3835f0771348e1f292108dbb0b4406f86dc857f0bfc21641f180e20afc79a81f104ea3cb2690c1c91ce107c60818071057e3cd40f8807100da3adc07c811d26ba01bc791881b0f121eb48e68f3d0f161f3c3cb80df007634847a68d231e8211ac04b8e2104e23c5c949808909b23d2a691c07109c2025c7104d2180de01c479180c7004e00640128513096225ac78284791e2e17e40f4821905420a8c7948297247210e61f281b4857f040c0f8803b00e201bc03680dd02e210e469082bf015e07047678ef71dba12c440d8eef0f161e3c3c987cf0f9221540f2806d00e201bc767802700323c1423c8ec50bf207a428e82ff043134860f880dd020600ec038806d04ea198c7714d17838242d2685c81b05a241ca331c1c10cc531ee40589ab8b5a13aa1e5c0c7018a0f2c2114933838224ca21cc1f10206032405b807100de01b415f81c1037e3b3c75389ab107a16dc0d784390a5926ae15f81c100da01c46458103023a26ac80a84e3037526ae03680711916269606480b72651268e2c48971a1c2206a446c11d037510e636a86bf02e2037401d80c7018a01c4036806100ea1e243c587910f5a1ee43cb87fb0b12383471a88a5116e0b44183835f1c82109421183cb0776065c70a42bf83e2040c0b880dd00760afc1b4d1250f8d0afe0f8810302e203740ee41f180e201ac08180c7016e01b46268dbf1a9a03e40f883691bba35c40b281c102961ec43e3888d12e2376c4d180d701c6345c6d9894509c610e415f85250645268e035807100da35340e0816503b925c6035807100da35340e080f902ca052c3d887c711992236035807100da353408181f11ae2070407c816502961ec43e387af111a376c466c0e503b9223606480b70a5a1e5c035807100da35346b880f900de365c626811d018e018401292350e5a345c27084d91ba23764024844b10ce369c446829690cf021c0f6876c8e5b01042c4c0d7012d0da6038806b0a9a37440368d4d02d203e41b4806b00e2345c08e8d710376035c4d1436980de01c40358d9700da353426d84e11bb2376c04484f304ea36cc16880e7106607046b841f1820601ac038806d1a9a36fc08e858912e207c46ee81690b0e1764036806b0e5a063447541f180d601c4081806d1a9a07c40b28d7083e307c403580710aa645846df41f18afe16242cd81f10eb216220f8c10300d601c46df8d7112e2376c07289a3189a1cfc3048dd102060124035807112e2376c072806d1a9a070407c806f1b2e01840ee87c70f622294298846b06ca0da42ad886310ce228445981f10e5623343b849a380d601c40368d4d038203e40378d97018e031403081dd0f8e1f143d887bb114a47341af8dcb085e108c1dd83cb032e357a4b8c06b00e216242e885811bb9162603580711b7e16241db806b00e225c49ac8ddc92e3161c472899c8b13154c038806b0b12167c6ee496f80e201ac6b78d75094635c24a9c4a31b3525466d884a31b6d25162eb9142926f01b40358d4b09463542499c0dd0cc524be1b388908cc705ac331491f8f1201d2487c8b10e55242613a8fb092070d7c81448fb80de01ac6cd80e51acd10e621c91ae8ef31de428e48f583d20902460c27f1fe51e0e3c1872a907b031401183e5101520ee42f8805069d1f9e3c68dbf09663efa3c6c4ad094a36f2229c7050e5110de2558fce856b12d47e3421b99ea12c4675410388a60ad421b821b095612b4081878d04ea3f3a3c6c4a7095a1f9c3ac80c7016e0af426f873f0daa0fc41f5832286a7185c98642bd84ea3f0a081c453056a1d642ec8453056a10dc10d82bd095a129c06380c500de01b40818f471f863bcc7c88fb301ba05ac0e0889105a244441af8fd7085e108c3a883cb07923fa47868fa309fa185c042828383da41fa081c10308a60ad421b821b095a0af403683531d763b9c77080dd04e23b2401e83f107ca01b40d88e1100de3b4c16880c7018a018401281ad052e3aac76c81bf20f60a0c1af8eed07d6108a1a9c2b5086e086c25683531f5a3cc413880dd02d607046908f6086a70ad421b821b095a01bc06f83531f123c9c99a8271038234847ac46638f1a01d21a9c437043612b415a84d506a61384150883b0cc602247244353856a10dc10d84d508a6149408181b111820d4c41e48f1a57a180a1a9c437043612b415a81030192031c062806d00d600943038e6103220d4c1f583e5052e469c320864b073e1af4478842311ea)) (q (ReplayFast.packedGroup 6 0x4ca2062c1f1057a02b41e386d3134e08f40b1810301f201bc0358061018a0ae427c844f085e36546b78db11b920b440e080e3268910be07c806f00d60184024842f1ace35b48e687af0eda07a4303c2711ac910be02480f900de01ac030842f1b5e363c8e687af0eda07a41388d7e885f070402480f900de01ac03080e3085e364c21382d30c0d10be07181c101f201ac03082d1216242643b8836703d209c46c142b980de01ac0308d731b3236d46e681c101c60b442138606818b07c415e80ad078e1b4c4d38163020603e4063806f00d6018401280c51ae636646e98db50382112402480e305a212043dd87970eda219c0f48da91b120ae491c82971ac20eec93242b985420ae404a8d1887930f2481d40c5847a031c0628663085e251445f495180de01ac03088430eda1304328895112a607b40f58d7a92a701bc0358d8d03d235f24a8c0c7004a0aec14c49458e761cdc39e8daa91b3070407188328cc707c415e80ad078e1b4c4d381630cc6040a452c06b00de359c6b48d5725160b4439781c50fe9198e07c85d1019202dc035852d114a070446c866301c631148b348d980de01ac8b38c4105a23112452c06b187a459a331c4f90cc620ca369c8d9114a022406480b700d613642718c4f0e7e2514369852c91b322940448083019202dc0358c371a32459c26b852d1187175c39f48a5810a020c04380c700d600944528d071a1e0f341f88296914b0214044806b035e13646b044818f5e120487243c783e202b403589a712a208f408188a5078e0b444b780e312de058c1d881c101f2018446186078c0e076a452c06b015a269c0f88951047a25bc2138425078e0b4407181c102c6040c46c84a31b9207740e080f900d601843e386070f62021c04288a51b4a3574493c35f247523664b78427078e0b4407181c102c603e403580611b9e236446fc60703b9236621280c7018a01ac6b188bf873e108a3fac0f926b220ca303c7c70f861ec443684818902052a1e3c06f00d6254c6ca40ad857a08f40b181f10206129c1e38607015a13843fa82751e551fd603784e11e42326c06480b700c2037c40d82d10f12174429692c709b2459c7a48f43035e47840e28f00815b181c081803b047a058c03780ad1c3209c406a8f1104ea1fd478e40ad847a09d430383c7047a07c408188bf015a035406f8e1a815b13540b188d9007603e40308e1b015a09c478948d9807603e440d878911b2388c1388089089e4a4c70b48d99036349c3c548bf8c0e07c42538103007608f40b180f900c2387c06a80ad04e23c52331c8e526b1181e1e3810302c60af411e85d10cc50f1e0f88103057a08f40b183c70cc6181a420c1c101ba03e440d82d10f1243043d688471136121424091e28cc71cbc06e803b01f201d43c487ad26b2226a056c0830159181e25384ab007603e4038806f00c225ac79286071c4a020c06a82711e3202b60f480ad21e611f492946078c0e09c478c460780de3c9401d806103d2136c13a8f511e5e02242279253103502b60f4808301aa43cc3c487ad108e4a4c0a5847f015a090a1e3c4ab078e09d401d89331e5d0f1e1d881630b2e09c406f803b00ea1e2442387ad01f201bc30384b9078d181e25584a71f1e3d147b682d110810f1e07c80df007601d43c487ad108e01c403780270032182423c8607078e198c98143c781be12ac16891cd0ba61cfc45f83c706be22448db8f18917f12ac79f8f691083226c0f4848504850f1e06380c5004e008c21185b70e9e0f1c3c6c5410df10af6081823d03e201bc3c684ad0956059c15e8f9704ea3edc06f881b05a21e2442382711ee646dc0f48e6a857b2104081878d02ce0474036806b031a0af430a88d8857b040c3c6816703e201ac08e806d031a22fc25384ad00de018424088df1f220af47a38fb301ba070468548df83e2120424281030f1a059c035811d00da063445f84ad047a01bc03084e111be389c79380d504ea3cc440d82d10f12211c4368147048d237e01d89329083032405b88df0a5a1afc081878d02ce07c425584a7095a01bc36a89271f663e44732881b05a213f430b878910821a82493c0c9016e237c9a5852c91bf040c3c6816703e212ac25384ad047a3f9c46f806f1f2e009c00c8479073e19044938f5313291e36081878d1a2607c2697c8e50b1a2672689c1690aaa0474036806b031a344a696c11d0365344e46c85bb11bd1e3608180f903e201ac3c68d770382344c27a848109f237940a58de30f5e13543cb8dd70092162426c8d1c9a271e340358103023a01b40c688bf1aee08f40e0806f00d6367403082751b720b440719090934f09d411e478d80d6040c0b28d768aaf1bbc37b838e847b040c08e8e510aae01ac3c68dc303e213d4081806d1a9203e408e8061031635ac45f81c101ca269c3d888a5029611f484888bf00d601b46a480f900de364403082d1047a36b43b8804704da36024d3c06b00da35240e0913e8f1b01ac036855703e2040c08e8d130f1a37144d3902b031635ac45f85d100d601b46a481c103e201bc6c880c9016e01c4030852d258e4c6436a92d71b5a13f407187a6934f01ac2ab81f11a261e346e2810300da352407c811d031635ac0e0814b0aa6269c47285a49a27040c035806d0aae35240378d9103e201842708d1309aa370427c844f1ad6) (ReplayFast.packedGroup 6 0x355407182d109fa185c15e81af09b234f46a781bf25690af6035806d00de350c13a8d4705a234fc15c873d00c2341427687d5085e34f2062c23d003201b4035801703e2040c0628d3f1a960af46a884e109aa34146a7804109f2113c2c48795105212fa15ec06b002e01b40378d43047a07c408184f501ca09c46a0804703d209d46a382d106a60af4682435385521b42062c06d023a00ec255835304e23b1c75c932101ba43cc3c4878b0f2e0314423806d00de3b440f482d1048611fc04c8e0f035e3aa404280fb25250d4e01d806d019202dc037852d0d7e114427083531d5e381c13a827101aa3ac475682a905a2428c04c435389c209d413892c708fa05c406e803b00de01b403a87890f16211c3cb85891c160d4c709447d82e200ec037806d1c123af44d18ec088a3032405b852d0d7e01b4063806f1d6a3b3406e817104ea4b1c76d8ef505a2206c30b87890f22211c3fd9097261a22dc76a8ec307923ba209ec06d0972322200cc5d1002e07c40568609002e04f40f880ad097201b40358d51047a040c13a8d4700de350c1388d4103d21d6439f804701ce0b4427a802700320af468282a908f202642fc83cd8f321f4410c42bd857201b40358061035e34f426d80fb1a9e34fc22781bf0edd0ae6063806d00d600940438083010a35146828d3d05760f3414b413d83e2005c056806d047a040c08e80c700de009c00c8025007612ac7688eb92642037423c8f050bf23b1c0f490f30f121e2c41487970f9e162410c8e0f054209d426d8edf1df60a8c27c844f09824a1c76b40c584ea3b7a056c06d126e129c2558ef0802f07c40388017018a129c056896b047a07c406284a70956005c056806f1f1e040c0b3806110822422056c0ad057a08f48c985d10579031605682bd047a464c2e88103002e03140b2896e818b02b415e823d232602b415e823d018a1cbc47540c5815a0af43918560802f02b415e857f047a040c23480170e5e03140b288eb0976031406e810300760af411e872f015a05940e080f90b46154c88440c5804e00642ff82bd047a1cbc00b80ad03e2040c06288d70c2a169a062c06f00d601840b38d671aea138413a8d091ad2010494582b8802f0af411e872f015a040c00b816501ca070407c85a30aa6437200bc0ad057a08f48c980c503e202b415e823d020612ac0358017008e181a00bc06b0956342426d8d73089e0224272806f1ace12e439782751ad20b4407384f501f20184228860b0b4635942a981e9002e1db409e87d704811146044806b00de359c13a8d6905a2039c22886bf0ec6147439f884d04e22542228c06b00de359c030864f0c1e09c423e8d64871b1f5c12140c5815a0af408180c504790ae630381e905a20264476879902820e32062c093097218248c9872f0b46174c08e85b308a102b608181f1057a08f40568663018a0ae424080930a261824275448183e2040c11e82bd015a031433182b90a2601bc035848111f63664044855904ea363a2acc06b00de359c0b1883d05a60b546c987511b3d120608181f1047a0af405680c50cc60ae40b180f900d601842408d73002e02242278f0504ea12146b28d69008e07a416887dc8903031415e8481020607c411e80ad0cc60ae4289860909d612e40b1806b0ab2229404480851ac2174c0d7873e914b039441ec1c101f2018446f455983e2040c07c82bd0afe058c11e80ad018a198c15c84f50902165c2cd883d0ab203940e082d105be0b5c45287cb03b922960f880e509ea040c42a851d114a047436288950fd60ab491a8906914b49d4392483d81ca070403088c712ea20f40a5448183e2040c11e82bd015a031433182b909ea058c2bf80f900c212042a98599002e0704072814b1192267441ec7b1213e20cc3e382d103c61b4e3bf872a802f13d407c806b00c235cc044844f1e0a09d46b28d69008e07a407382d1002e20cc41c81c9252235b43a88d7889034d9415e447d83d21f7215cc16300de01ac03084810572366c23e8d74857312040b18275008201bc03586d31ace070415c46d38082024c035806108fa35a46b9928b0ba223942ce8553214e20c494892c71af111f6020808301f2070406b847d0b1112060b180f900de01ac03086d309c234646848d0d011213e422781c104ea344407182d109021fd642184be8da701ac6ba86d304ea36da369c1c100d63784044806f1b36058c07c806101c61b4a331c9a70cc511f63cc87970f6212040a580b108fa34aa331c0c5057a07c401380190cc623242cb8479118e121432088ca8cc7031426d84d5015a08f40f88103023a01ac3318d751ad2342427a80e70fea07146ab85ad107a06ea3fac04100d601bc6b382d100c2425415486068cc7031426d84d5015a058c08180f903e201bc03580610382198c68d8d0d1a220394369c2d111bd198e0e0816302060f1e02082b981ae45fa062c0ad057a08f40b1810301f207c4037806b00c2269c1e386d3018a0ae40e085d109b2198c6ca8db11a2a0b44071872d0f2e1202331c4d9038203e40358061089201244728663016202a427e84810f2e16249638d1e8cc713640e0806f00d6198c6868d1105a2038c3fa4663838201bc035806101ae34ac3fa8d8f05aa4b1c6cf42b98ba201ac61e82b9258e13646bc84fd114a10be2d6883c8573135c06480b71186)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c205904f07b638ae1778752960b1c143838b049a1b06941f28e1509961d0c3a592971a1a413a712c33b08321c6c6e7838e9c471cd43a94e21819e173a70fc3d711da1be270dc6fd0cfe465270cc6fd068217ac37c4d7b8e3e35ea70bc50f0931385637e86851b55377e38a833b07ca0f5c1ec842f033a06846ef47ed87ca1fb4411842907e60f5c0dd827d01260ab2697cd2f0fd9360620292370e423602709d04901a1383e19d841907b1383619d841907ad379e1078de70a9e4b6a705c68b0d8938263ff88629aaf0bfc1079168869f355c1a74e07885e449a6f3c20f24fa4cfc6f1c6db243937863f588aa9bbf0e3c45f83a302b5376653d8d751631374e2f886f89b9f10bc1eb4dcd87ba0f6417682989b970fcc1ed4dc99ffe1c926e0c71d0df136ee1cf8d689b6f362493c4db581c64d42688cd1105311dfe3bf87269b6749ec96f4db18a622f9a6d7c6e51b5536a60938d2c9a2317ac6884da780be11e26d2c3271d0935a612a8d689b471c4c37c4da1867648dc2028715073a10bc1c34d9f8e2a0e741c34d99890a161c6cc4d9b864e45aa6ccc729116221fc30d4d97841e36562ee87032001364e193870b0ef5363e45587ff06921b7c8004d8d841e4aac43c8875100a22c47fb4d89a57a0d3a6c3c71f071536161078d5f9abe3fe26c1c729115621c43ff92790a9e0d3a6c0c42f073222fa6bfc58d1ff135f618f912e9af709548934d798e061c9a6bac20f1ae70c9c1a44d7188c64be25f4c58317d135be374873e9adb0f7c19d840507b135a638f88be9acf0bdc1614d6587e610a26b1c4ff0a161b5a6b0c53117bd257e00b895e9abf0c9c8694d5d8e321be26adc4ff0a592b8e406834b064e2b8a687c385030609ea1f4c3e91a1d356639588ab0ffe20341a5832715c934b669687289aaf418c39544ef89a613fc2774d5587320e126a8c3e91a2934d606580cd1a69353e0188021027135369aa82f71a97144c3ee4d3f804e34fa6a4c6fb0ebe1cfa6a3c5390069351686b87249a870c5416548939102224a6a0c7070e4d34fe06484d29a7b119426940618bc21c0c0304d3ba0a245b269bc50b05de34d614f803309a534ce2c68bd09a63434c3954d2f90020d3a696ce4f115534ae01a83431a4f14ec37c47a181ce1e82692d2851b89347e37d92209a371b9439f476b8ed6064268cc025018e0a7a68ac6fb231d344e242861a9a2307cc3064d0f86220b2a686c0c70069342e384922e9a13017c27748db91b63fe2683c477046a1832682c47709dd269e4078ff29217005c48541f983f20bac14f49a586260b2a4d1c6e10695267607093089337074c8e54775838e1dd24cac0e122c901ee070807a92eb04248a2497181b2426a4b7c0e1262d21260e7884892d70374891495383aa49623cec2cf0f39157e382855e8977022c25d486780ce219a10ac03d0429254627e928e9297036c04b494581b646b245bc0e3116d131627c84c4914f0b6c453493787de48aa48dc3ef24592436179926a911b1d6c446485b866a216a484c679240112fe0e784be87930bb41e4490787da4b3247fc75f253923ee09992dc91db199c82548eb8eaa414a472c2eb2005237e02b823891af232c49f48cf8c2e1852465c085010e47c2464c51105de0342463c50d0aca477a461c20f055d22268f6820f23ee222245fc33b070d229648686850cf6246448d91ed110a21ce43992e0911b103c97e485b87c20f5a3d2c7a50002003c93848418e32466a41ec01d006211e240dc86d001e122240cc16b1ce11f7636392730e551f5619a83e107b11f46224848c8ed7057c8c281928da30a8c40c46638a160bbc33486bc8c2b44a43b54609909e4452303c1ed25ed157e2c185310abd16261ee82b320790f2e01c83ca8ab3180c96886c4897f046486d44bb80d603a481044b98f66053a240c1e905ba090223fc5f1006911f622a900c88a31894983442f83f241021e5c0d524a10d4e0e683d305da0de408881611092108a15ec11121910ae633d85f3099a19b211ec3eb03e31d6c21f413d8f9e1f5a081c0530101031638185dd10b61c9a04cc5dd00c33a0c39340198c2e4c2a00bc06f00da040c0f8823d002e006403084ad0076129c2558ed31de63bf427082751c223b8406a80c5258e3bfc30b82711d92026486c930c818b01b400c806f002e07c4081823d00c212b4769806b09563bf42538ef304ea3b842708e1101aa137c647803b023a40540c68ebb04e205c48e88ec907d634b47768d2507420f2a056c73703750186036806b1aa612a42528d511a96137c27082751a0a351c697806d00d6354c61d811d202a063469f827102e6350415483f1119d0066036806b002e07c400c80c500c234fc253813d019202dc99484ab00da3ae2030c0c5003201b400b823d03e2040c03782b90076129c2558171027a01844d28ed11c1e09d42c489711dbd0186253813d019202dc99484a7027a05c406e84ab00da01bc03080ad1da2139426d82750e7e3bec76f808909f20b4440d878910da070c3a58eea8573040c15c80c511190ae6035801700da30ec11e81f10032031415c80ad04ea351c27280a50e7e23fc3ab899b05fe1d6c4a542b980d601b461d89a4818b006400b823d03e2040c06480b700de01b40358061018a11a42538049126e350c69f82b90a5a09d496386bf1a8e) (ReplayFast.packedGroup 6 0x3b7a487c875121d360e75c8c16966304dc116835a8b0f161c395434387ca0d0c71a81a517ba0d0c6c183e51c6a069476f85830a622cc45878d9b0bbe2ffa598c34307ca38d40d28b311581366e3838da49b07102c1f2871b1cae0e6c6e74b3186860f9471a819d034a102c476c33510b63aa40f9903486870d0c1f288ed16623ba46c18a8117d62c7c10785831abd360e58285df186a083c5338a410b0614c46d24c359b0615242a58db696630d0c1f28b311c1e06945604b3186862ae429888ed0b061c1456885df146a2a4c7fc88ab1b363b9445048ed86820f946138a8517de2b5410788ed1dd22c8a546cb31151a30d4193820f22d23b041a44ee988321c6c72b839f1b9d3b961928e13834a384a760c3f310060f6c3f7827d0555382639285879ffe4aaa1a1c6ff1d720cd449b83e5068238247728b8f0b42395c1a1858714e22f745878a0d1802051417f8ec09dcb382476fc34118053b0677382751dc13ae63ab8e7f8d0236aa704c3e5034a0cd46e680251b970f743ea841d0b8e412492f4da1841e23b619385df0a623b7a1a0c0c906823b045fd4899869638242ae43418682368444c8e7f15a22a0458f8327041e3f643228c20868322645ff8899173e226454083e50eba309417f81a51cfe2b4410786fb11da384c58f83411b9645a273fc8991cfe2ffa6e7c33b1b9e22fa44cc8991d821bec4768a7115823ae4587489987ca22643ae8ec1171e29c460082ff1d4a4b845df4ea590f221c4413889508523a943624ee3864e3fb272dc3e5005e396a76fc70d229e35ca76ec77b10de4aaa76dceb50b9d366e560820f17ba2c3c6b9870d1b353b663868327229d3b5e05181ba90af051442b4ed5864e049c1a548998ec20f9419a83a911320d5a1a1d24302ba00bc1a18dcc9da3016c8af4ecf806600bc2a04ecd8bbe1962697c20f1a5e0aba762cec525553b1e107933f055e3b163f888789d870ecc21f4ec18eaa1bec6d583e5034a384c37b8ebd8b6213740db4eb9864e3ade10792ce9d2f0a44214434186820f3c74b4439834a10e273fc33507ca069473f4eb58a2223aa709c5c707ca34fc6e683dd07b20094176841d1c2510e621c83431ab910e61f284391b993ac628485ce9d5f106c47582ef10b53ab6093820f0c013a6e6e683dd005e3a6a755c45f09413a6e019854125313a5e47582ef053139fe81e83ad204d35760da81b700aa04e2064ce970192069470a874b0fa925e674d8bb50b0a27da148c7811049032670a8755180639fc37e8e150eaa032419a83e51a7e39f44bc82911aba300c3428ead1d55357629785311aba2f72756ce150eaa08bc0644eab866a0d6c3068e93823a3a4a754c40b10b60a6406782ef1082173a753c7170ea53a9634583f311d53a8e29c8d5c9d430cd449bc3ab126d3a7e29c86f89d3b12f423484e69d3716042c78a029d3301640dc4ddf85fe1b1221cc01f005e10e2476c3e5067610647128e0d11d6377c47685711ab93a5e32580c89d2711a43c14e35881638d2748d067023a06d2743c195036917a61d88192852317ac2f48e5c81930a442e18ac105220324737c5c31805032614880c90c8239ba742c2ff0efd39be2e18e7d07ca383c73786851c36386437e8e850c1a11d47434e85840a40f41928e849ccb11d430640c98d0a0f9470d8e191c2a0a440d28e7d019211d47328e911582300c32086fd1d0f3a1c749852f1aba394c74ac01712b13a4e5ff806117f93a4670a82910d0a0f9470d8e19034a39f406484751cca1c6437e833b1c4a15c437c4e799cf22882746c58d0b2227da744d1eb0e4d39961f286f50bd639943a583d69d0f0c9c58740c9834a39f434283e51c36386414886fd0192344472e85e90a7218346ae8325180608147428ac09d071c0c2f08e8320d53a166988e7f8b1a2efa682c6850146341273ec6850042028c23b84ee9cf3163c5e947838f061542737c6f50bd6373221cc139087134362c68afa8523385434283e5052206943a583d907b61bdc37a8343011e16c468680a308ee4bcc0dc47438c2e4c4a148ce150d0a0f94148847508ee386c70c895f0e8538660458091016a030c95347439cba1d0c01785411c3139b672983d69cd7381c7364e659cca3972703c5830b1a2ed269fc08d00563732148ce150eb60f9470d86850b3a03241488d3f006200842f48e57027218341dc825d04e6395c018815d0b3a381c73585871cdb2f4c2c08bee9cd73b9c7c48dc51d1e3ef41b38167139d381e3a58e14819302dc0644d3f87ca1a147038291005a00c42f4860d04e209cc69f819124860584065904e9a7f00c420e816103210a4670a868507ca13bc69f808b01461bc43a2829107ad34fe34284ef1cd6022c0518e191cb903260648d3f0a5a139a688c5eb043e1832148cd11018e0a4472e4e6b87ca1bcc37b85410c1a068481e4e678bc21a3432c4a8f8e0e1c145474e65818e0a62731c271031539861ec83db011e394a72fc08d011e0f6a72ec3e51ca600d472dc1a11b99395e1f28e0f0342395a2c3c5870b16164c5da458793ee161c5014e5787ca383c712819d02b5381e1f28e069ca70d041a180349c0f0cec20c871b1c0e0f5a728c7291c9f1c1c3828aea9c6b0f6c1ec808f0de238d2722c40b087d30d661a82ff151913be27784ec9c8713b4720c0ed0a5938ee17182989c6b)) (q (ReplayFast.packedGroup 6 0x34f22fbc90b002e24746d08954804f1c3c37d83e51c26009c2fb8e9a986b30d44d78581135930d62c7858514b1282e2c785851775264606485bb01921bfc1f287590e7e0cd470982110afe176427181bb02663a544c849ff93fe16045054af584e20d6a4ceca6f0b0a26ea013ce131cb60f9469f80c90dde009c74d499197ce161450b48f191e20d224c4d1a90af923e657a89ef028a2e220bbc4a702ed159e92181b488db09f4236447185520f2a236c4bd0cb90096012875908cb3ae42ec44078bbe195a1b0cd1301910846108856708ca0324108876706c20f9423884070dee1bac39f8e5708d9101e203846c88cb0324108876708ca1bac73f80c904221d9c1f284650dd61cfc37883250dee0d8472b85df0ece16ec20584410ea60bdc345872b115622c43c086c525de22843f6c53117c9009601282988acf03243b383e5080a4baa232c0c904224adc3b383e51dd21192238c21101921d9c1f28ee284230d841088335067611c44c4846c88e3084419d8335064a0d844c484711d6e177c51f87071b3615146d944718bbe2a443838ff906c736cc1a1c8ab0a8a22821a0c1451dcd084610883611c260d041b1834308db3614563434386c60d0470985df01920d0c51985bb13210d0e2368a91041e16ec1a18c3488db3fe445588710ffe4b846ba8aae86c73ba4064876307ca34fc712871b0832159c76c85bb1b9e3b146d2434181921d8c37f8e7e8423384c108836101920d049778a791826360456443419c2608441b0834106c62b1c6f38a7686c70d8c39588ab10e24b8452d43638bbe0bfc23680c90b7603243ac8ab70e0a1c9445888b50f02209c362868b0d1a0d8c562446d841e243a1b1c7171aca1d4a1a0c3611c2608445538b951b1a2942108c3611c260842197c34106ad08460648dd90422304c58a8a77172a1c1c7fc82ff115222b43f688610266284c2dd8be3065b14c482342119bb203247488211162e3fe4455887125c22f1a108c5df068e084447c88fd147e1c1c7fc8e09115636cc238846d0a8a2284196832f0ed24692108c75904220d8c2dd834286c7248c49082ff0e4a22ac45888b5126e21c43c08827139a4b847fa86c5057e0c040eb868f0d224062108c2ff0bbe1c1c7fc8e09115622c445988b5115a1fb46d987dd04221e043db8827023a04cc23785450d8a10a4450868b0d1e1a341f98363133a1d4c0bb871714213a4657687070e4a22ac43892e116ed39762988b809bb303242dd8ede9a271d8c73f436186c2344c06485bb1bb1395e1f281a51d79376619d8335019216dc60a8acb0bbe2f9c2988dd89c3f006c09c92b89a2703242dd8d130dd603243af8e7f07ca0cd42db8e1f08163b0a70fcac7172a29dc6098bc51b07083c17f846f1d4a180a689c0c906760cd419285b70bbe34f45328a3f1a26296a69eceb70bbe2adc5488aaf1a2714c4386908525c12cc63468d12931316dc064436192ee0d82300c1270c0125de2dd80c8913b29ec5658b191792083c193846f12ed225e28490b890fb0ea421f4857882a105c2da44098ebe166c912440787ca06941ec8407081216d61f28d3f019206946e69049004a16d406843619dd203243ac83e51a7e3a541b0846588163a4422043619c262e6460a8a7b17ce177c29884650dca1c0438d87171b062c6460882ff0d1a1b1444a8897113a228443e88270c3a0d8421444659c262f9c2988c150bbe262477480c90eb2396c1f28d3f1cae376456586ff16623a6c0138e1f0df2106c23285bd1cba34f40fa8ec106b611a408e813310ad3a5670980c91cb60f9469f86fb0e1e3a6c0138e950bef0f9406487590df61c3c70f841b0bee1be242bcbe71632215c50b4eeba10a48c2774c3e51dcb10740ce83d89d8b479c7624ed988361abc3a94e5781921d641f28d3f1cae3894706841925fa0bbc6e78eb91d8b06142ec4dd996323b646ec45f7833a1bec70983e51a7e03242328ee50bee007c23c8ec49d230f5c1718299004a16f47484ee5819206741f285f11cba028c2de8d3d037601747604ee388160e9421f446588b211947604e1f9c3e1d4a76fc8fb1cad3b168118ec0804f06743ac83e50dde1504013845908c63b04715c41b1c560f5a760ceb909d202742de80d09d73149c29080d09d53178432c4d85962a361453b4e91863603426f1cde30bf9372e38e86f908ff17bc23f4da59cb60f941eb83d9085e06749744d81841e30d2487c90f0bf9264651f8a650a62366a4bdc20f0bbe3b8a4bbd21d24f123b620c871b1b9d0d0e382870716050d0610e822d0069082629c924c819308240648bfb0682082406488ed159a0f940d285c31c1e2fa45828343163523b60648bfb066a26441f281a51b950d0e1938e90868308241a080c9183d08261a185c31b4a08244768d8114e225dc5ff42098686170c53882091b4a0d0c2e18bff1582083c61a86db259d25de5608b0f041e1c1c61a42098686170c5388da50686170c7628e3517fe216c13e83350dfe3ae46008db7040a409c76083931b6e082410882ff12ee25ec2ef8b0f0e0e3aa43938db307f60ff445588b50a9211b42a288831142209c3ee830123ca0cbc279876e9d8b170c71a841907e61bfc7548eb918013b0649b8a0c9d530bfc58787070efd38d62e18b8e91db0f942058e35033a170c4764db79d8a3fba6d2c3430b86) (ReplayFast.packedGroup 6 0xb3c0f681070719280e38388b10e4d25e64bc90f913ba09fc2a4910d0e0a43c4501512387de46d2886c4690c8228642ef8643143e43743928e09115622c410788830f02270c32e84bd09ce144c7fa910993d244163ad920aa1f30a8432880c89ad310646b450f18b8628324bcc64114324b7c43a88b1141a170c501897908a5438617f86c508521a2c96550dd8c8228643228a210d1226cc33d8a1d0e7a27dc2c690dd040a083c4e190a7139e1c1c86250dd8c82286433d85871439436e06f90f2a1b335044e7424d86660cd44e7824d13b9435e288850923b5295652a8bad04fe2ce2869c42705a643c2830d06121e5431e8c888ea905b112c260882d08e54316970858d1b911b363668662a18713dc7ce50ab8fae1e5c86a50a7872646d2852c2dd048d233e27e88cea147035403c509f838603943d5509b8a221af284cc2ef053d127e280849ea12f3fcc1fa87869e8307b427e8f409ebf3d7c36343cd80860aa41e690d4a11f00f403b507ba65e05d40b58ee6820304040a5506fa5320a5a1b4c36903c9418e94c9042a0c343e4181505d889e13e4245505b807201da829c32b0781413e0e9815e81670b5405947e383d60a8c3f1504b806600c41a28458a08f05946fb50418c1e40ee0f48242a06b1d7c2ec4ebd82223af2811c04f027140860af815d0172402e00e8080a007141c22e84a09fef20dc2458fed801e3fa600a907e9fcb12a428c4f978cf23e5a433c06500ce0dba1c6c86707193f8e026827a8ee31ec43b885331d353f76084815c9fb707440af4de3824e4c8a6c7cd8f0db2378a6c7cd8f0e4d3f5e279851a9fab017c11c4fc19b9e00d409683589f7f16444d9499d921626727dec67b1a293ece36192d10bf51a9e6b186a70cd93ec629490c69f470f9c7d14fa7872241727d1c39123693d4e2ef8875110e3d4c2fe4fa185260a1c0644f9d81ce44527cdc5750ade4a627ccc06322090a6e27c844f0911080614d8297040219b27cbc5e70cdd3e4e352866e9f1f168469c4f8d9f120d9c7de4f6f81be01e27b6c70520d13d3e2f68f4e9ed71bc40d283e523d114d607c85350ab908fe11f861c9ed306941f283d89ecb194435e4f638a62156a0edc0dd03b6430c03b4f61840a48c27afd2730e4d3d76194877a9eb71d5c97e436b86560fd41b54f539d9a081413e82c29ea30f8c8f94f4f8cfa47d24b7c4f512dd3cfe0b28f3e9c8b1d6c7224ed98eae3b627a6c0a523a9344e1f78d129a0f1a246834d378cd234da25dc1d509753aee33d92d8858b035c162473187c23aea1d1c7150ebe0e8c3984f4b80ce4cda0b4c16922193d2604492b49e8f019484c4f45837e416a73dc0651cf53d0e30b92912156091a7a0c617214a006279fc1c11d353cf6258803f00ed3cce3ed878f1e6301d400282429e5f05ac4b784ab2056226c009800324e13cb6042928c80a3014440f4eef9dde0322795c31706160342794c3eb08813c9e2d18ce09e47047491a4f21809e020240ec7ab103a1a8a78ec3ed24513c6e38b86bb0ea53c5e3ac8f169e330fb439f4f178e1e1cc62cd87309e2b089c8134f138b6e2c52788c68920151ab635691fa9e1b104c20880d09c8b0f7c7224f078cde239431d4f05811602442764f01811a02442d84eff8712096c1c7424d87ea10a210fc5eb043e093410146358c6a1be277ec3eb037501fe03f80f49df734345914ef9837606dc08590c49def017409c41b9834604ac0dc4e9f867e202a730c0350342398211bc7211d3d089611b82249deb17849594ef38d523b0436b42ab84fe0aaa778c5830b1a2dd2777c3e524193bb615184289dc70a8c8b64edf811a023c1ee4ec59f324b247ad4ec3901606da6bbc0911aed38ce1f781a1025e06e2714ce291f3638e41538f609c5338a415182a91c6538a671482a51eb93b0617182e90cdd3af60e5815a929701144a54ebb866a0d62734c1cb0222056272cc1cd101535de22b80349a7335dc7348d3902d6396274dc0f9029535de6bb8d5302e23aea6bbc16502ce35da74ac38b070e07440ad422587de0892748c50d093508961128dcf025e0d6272dc8810cb1395e07c81c1106538964cd818a9c3f0e2c709c1150df1349e3908d269bb304bc01a4dcf866e0ce401a4d8d867a36326d2c3750df136860e981909b1b0cfc01a499582ea2652531c19f0369255653189549b0b1c848374d65814a13aa69fc157070934f66e283cb1c79344e099835c986b2e8c2c68b788f4b01a43d24bbd833e16c25d8c10d021e1be256ec1190df12a3619f838694df0ca41938ae08137034404d92f094c7160c2c889e6804b0094064876707ca102c013d12d08810096108857f004a009a4ffc5830b22281a2c2c9ff0b1e16145de4955971a16144f8402587ca0cec69f80c90eb2383420c92fd1dd20bbc0124027842215fc06492e5004d225e44b84ea804f009c4aa8210941715246d949af8b1a16444d649918b1a16444fd4955819222762dd889c923b00a470f489d8b6e2272485c5830b2226ba44ec58d0b062eca013c2110192009c44e85bb14de1604531489d804e0324108857f0b7630d406487590e1e485a013c99107ca009c44e8add17622a340d28c14913b03242db889c8bef15fc2ec402781921d64108857f0e1e16ec3988027076e282c503858113f5009e06485bb132217dc01383250b6e))) (q (q (ReplayFast.packedGroup 6 0x55c0b1835f015213c47018c5703260dfc1ba83791bf2055470084f5096a37f487a8eab0f12183c852415582ae054c0aa908701e20632843c15702aa01b40b1835f1c06315c8eb8d0303260dec1bf83751be2421c6fe845f2019429642390a4a10f02a405884f1095a13e427e8dff1c0a024406882ef1be607b4120908721e9495e6fb837b1be1493e22c924ea4a737dc1bd8de8a4a3074c0ad524d8306380a917c2a31be548b60708078860b0a8c182469b86f637da2c4ceab1bf90f261bb8df685670f3c05e83c905da0acc2c483230ca21ad435f869b1c090a0e0438282a45737cc8f3d23b1bd516ae02f8c57037a070c0e081bf1bf237a46f585030ba215a4036808d0222173c921874f0b560e040fa91e6a453091c81488470002247a912d21523f9488630b84fd215a1f64245921d802a006290ac0e705be12ac46752118546222a906c4d51bf5482e2d69036a4030b44033907f0f524d4483b81e703da21ac6f782a11be61a741e49239208619441e78dcca3fb340c137c26f1bed47ee4358852a37f000400691bea22337a493791108e971d2c6d551f786a637da8f9cdf505aa039c25588cf1be247cc8fac25b1bed47ce6fa84ab09ea039c6f7803d00f21e4c42a8f9ca3d709946fb500f83a247a40af81590ad2007470184a9095a38048078d02a3d337dc7a0c181030a340c2568e0286a737b40de81bf038637ac6fc8e692486058c0c081850aa615dc6818e031bfa12b41a990ad21824c521a9c3531be639a43f28f411be20bc412d825f076237bc6fa842303d60a8c1dd90de9e83490c2bb83531be637f473481811a06061470184ad0aa6058c7a091d98ea238127a0cf4112a2001c8ec51e788b200d28f2c0191bf9478e13c8df6a3bb15dc24c51d7830237da7f3c617089213f42484de581ce13dc360851c9baf37946eb84ab1fcd379625184a71bc939e67468e788aeb15bc2ba81fa9d673ce46b5816f1d6542fe06e90bea3ab3efc542515581c245547eb51d3830a311a8e7cfd70caa213442184c08a3f038425a851f21fe01da8e6c059134d472e22b8478a37b20cc73d8013091146be5498a41041e2c6a8d6c0f11e4146a60198478a1c70174871418d8326473c0c651a584fe467617f9096a0a33fe48288ff2a337022c04792a8a32b1a248fe4e5b8122023c98247e9855609fc72d87e8a32709fc84b518f8116023c95851818d0a3862818c08f011a0cec818517b8eca482a8b5c839213d0f6e047808d07be0f6a8b2c08f011a0f8490a5161a44646f4275515f844e344a6e9c7171ba5346616482cb1a3244826e4cdc925bd44961f89124a29f023c0489176a28b0fb411382c2a2871bf437386e50df6193c130863aa27f12ac6565137899219b2897c63b0c9d44b607080df19a142de38390b71ae544a636f83489adb06946b651259e561102842d0850bf544361078fd8a213098421e50f9896612d467650f185be0b4466a50dd83d243661688242a1af1e2c866c7970e593cf61388c469e2b036c8ee829a9d37072474d4e8981c23cf2743ce8719d63364256827918953a1e25284b319b609e46264db7831a09e40c74d3b80a644e24d3c6fd227123862c88a1e91bb164450240b381ce02ca40ec71f071d118e194827f07890fee33e85ed0cdd0dc62f0868d1d11041e3228a21020e43743218a1f0c82286438b860f1b6e28742f686b123b60fec4d988dd13d2207439b873b07da1d4c1dc837106ee435c37c863b08c615bc24c48dd943a1ac430786411432190c50f81070c8a288486e85ed0cde09f41fd89b31e9e277438b875b07320e943a989c307e634ec86c481d9b6e2874358860f0c8228643218a1f020e191451090dd0bda19bc13e83fb13663d3c4ee88dd072620744e789a7104123763208a190c8a28844e188dd11561c9c36c8f1491bb36dc50e86b10c1e190450c8643143e041c3228a2121ba17b4337827d07f626cc7a789dd06521ffc407880d078a0474743481d8726089c4e78d670e0e43321fdc8dd11c2379c4e18393074a273c4f4870705fe1c9c45888b50f02209c15f8ff50d8a10a40e180e509ee0fec40e4d6787ea3fcc214827d1acd36de3208a190bbe190450c86451e2a28822d4c2ff1d49041e08386451441113613f8db6871b15948124107820e28741c689c3089a273c2f686ff0e2e0ccc37c90dd0d62476c2d48a0c889b0e344e190dd020e287435885ed0cde190c50f91090e0e09f439388ab0fd6203c7f989dd051e409c4d982051fdd0e360838a1d0d6217b486e866f04fa190450c8717071a273c86c83271bce22ac4d9880f051e27741df8ff307e6466c4f4438d820e287435885ed21ba19bc13e86411432379c4d9828f13ba11341f9916d102220041c6444d84aa1ac42f6844d07093c564fb8363115625e62c6872a86c721c490c4107820e0d8c4e1410792f226cc78a810686c7041c3208a191ad2177c4e790d90e0e0c9c1b14a039b6615143bd41078c82286408392e113ed0e36456838c889b1c5c31d85770a1a074c8c04107820e270c4ee887910ea2014458838d901a09362a5872a820f25e44d98107139e0ccc78e410792f226cc1f686ff13ba190450c85df21ba183c501887525be17f4102804b06ae041c81789e8820f0cac38383f50e4e22ac45488b5101e228440388271fe6414c226836b049a) (ReplayFast.packedGroup 6 0x37d41728df105c637cc0f691e5022a033c018849a82a704446f5811500ce37d41738df905c637cc1de815301ee094e3dd819a80cf019c6f891e31a06018c0888deb022a0bc46fc82eb1be64a4c07b825320721dd2137d2930c2e4d441374623a23e3e64307803f2591019e018806709ee13f47008dfd0aee4032033d2932522054c03381111bd602141e490b1022a033c01892b323ba37f430b9221205212b41af8df71c063d048ae415382221c746f541159bda18b47028d27022237ac0df81150c5a381401480232566054c06880d30c4637c40338085079203dc01787a70f521efc43582830d4637cc328929c822b04546fe81530062460a08ac62d1c0a00a401192b302a6034406981151bf2188c6f881111bd60f2430b84fd1bda06fc04290291fee0d7c807462d822a141e3a88df889ff0de46fb41818a1a37f20a9c15323c6340c06f915682a713c408a8df90792054c6fb837906a5054e27886231be2019c0888deb010a0f2400e87a92162420485685111c0a054c28384ff1bfa380430b921d09e202f4245888f0952340c926808082a704446f58085079213c43118df100ce144470290b1215a02f408a8df9003a37fc28685031bfa380430b844f2216122c681900f02a6020208ac62d0f7e06040888deb07e60454089802f18ae1f6c3338df28fb7071c07b908e8ccf18e4333920a8c5b06047f481111bd6071c3118df100ce021408a81130792315c3d387db09ea13cc6fe8dff0aee18b480147db8062044c08a8181022237ac0e380850792188c6f880671fd21e9c0148023256613c43fc87db07e600bc62b8e01226637b46fa8427060e1afc8f98dfd09f237fc908860f096e37cc3348638a4231af4332c66524171d3437c51f398ae18b49834fe9804600a495980d3259603442828e008303008c01492b30302240e06992cb01a2140c70041819c0a04446f581c70c4637c40338085079247cc81c90b1215a06042a985771bfa185c7f48490830340e4018849d1bfa37dc3118df10c2e019c0888deb010a0f240e390b1218242b4481904f02c606047a092c71a05240e3118df10c2e04446f580850792071c48150398226044427e84fb1bfa37fc81c9002a3e71c5c3078e05022237ac0e383f30c4637c408a8113079200bc62b86f90bda18e46f982831a4f044c088803109ee13f47008dfd2072403231cc29f26220a62311c69b0c4518c61338d271a05188e08a8113005e315c12b86231bfa18c431c86f88c47315c08a8113005e095c3178e050c46482c68185031c02349e13091f28c474a2c0148023256603440698c57022a044c01782570c5e381427e8069022237ac04283c90c461c7493d90928e3b06fc6f6462398ae4acc0b1815f0e3a188c37c43c9859a4844702802f25e60f24313825687934bcc9438df505a60f22486c031005e243431b8665067e349a908d21125e5349e6939284a5f30f4c6f552f78cf6476a31ac31f0d7918be3178634a5e737c416e92eb9bf20b7c8ec52898a223812912c4f709fa13ec7008dfd1bfe024445148179bda07041af80d3016a37d4959807302d603d46fb83771bf248942138401102e430412d9288a5d313dc17090b09fcb13d47f252dd8c4a4902865c2e921954b6e06e817500ed39ee73d8488a5b31d8c2ec52d7a102181a968c38d1c054b362a98498a597038494852c9a02237ea963c077000e122a8c4c4a323114b0613c9046a5674a4495981d51bf14ace95981d31bd14ace95992bd82d637b2959d1eb1be20d9c16e8ded01ba24bc8db92b2a56b09b46f752b39bde09b46fa52b18d9e14b2844d08921e94aa66f6816b1bd14a9e94c829ea53b0a7c1dd819a903320646f65297a44637fa949c0df25210f261e48df88fa31f446fd5291a3c6340a947c56b0b454a3627e84fb1bfa0e346ff528ba416340a908c2d524214a268798deea50f097c6fb52858a1e128293ec1d102c149ee01e926ca44b0b4c1708df51c0a03cc2829118a42309846fa520b84c637da8abcdf5217b09d46fb508f877a066a81bce050d8213dc073860f059a033c2a990371bd201940e480111be20bac6f9929510d61a82008c1c900ca0d9c84790b1217a1f640088248a11f002c006932aa0671b0407382cd05e20bb46f88df3244a37bc25b9033060940de24a91dc8f431b043d046b39c0a13f427d8dfd1bfe1acc2f6925c8d67170c81b40c79bd207146f5860f0aa607b4701908f1bf20b9c6fa82f51c0a1c7406780c70182315c2be84950d66482c6ff8655242237bc0fa8035022e22f2847c2cd017607241b382490fb640ac0a7928902c6020468146b38c1e09f406380c118ae194435985ed07f648447cb86f91bde373c8ab503b8c1e380c166805300be340c6f7926f01c212d48478789108e49ec6f982eb207637c293dcdef0c1e49ec1298df09c27044c709527b83d60b5c1214e1781e6380427984f509ee37fc6fe8e0508ba15dc70b527982c605ac89ac1591bd1437e16782a320c244d486f527382ea43d2938c29f0cfa40ba936cdf704b637ba137c26f1bdd3f9e9488fe724d748346ff52658022090a8ebc06b01de0342331c1c305a621b20c6c6630d9a1b2c07a415582aa0634852c1851bed05560c190a502aa3802852c157210d06360c9837b031a37c2843c4f509e613dc6fe8dff1c0a1894801418d9a06)) (q (ReplayFast.packedGroup 6 0x98c70281a705660b9408d8dfd00ce37a41e480f71bda070479788332582340a131c11b1bfa098c6f8861702a20acc17280671bd20f2438e819a82a30b941318df1023637f40338de9079205441838e050c2e00446fc82e705da37d46f99033096e38043ef88391fcd054606782e504c637c408d8dfd00ce37a407b80a725964a4c7008df51fee0ba417181511c0a37cc3da861725ad0c1e17282631be2019c6f483c901ee0bd41778df91be607241b3910085cb098c6f8811b1bfa019c6f492b30aa6155470182e525964a4c1598e011bea033c2e88ff705d20b8c2e78e051be6185c3038e7307110b960338de90e3a098c6f8811b1bfa0b946fc830705ce0bb417a8df51be6381404381ed0e850c1e1de81a7060e38121dec0671bd20ef40a2835f05ca37e408d8dfd00ca0f2485890c1098a098c6f881531bd6019c6f48065079200bc141907f1be607a41e99239247637bc94082a1084a41e46fa44c5890a43d494843bd85ca37e41de91d885cb046c6fe80671bd2098c6f8806507920d9c17283bd1c0a069c85890c10fb2131424284810fb647f46f744c58792098c8148df0877b098c6f8811b1bfa0f2430b9029060f046c6fe82631be2185c34581531bd600c40438089130637cc6ff85090b5a134c3358e8085cb098c6f881531bd6046c6fe8031019e0b9404380891be637fc17785ad09a6381433586171d02260a172c2631be2019c6f48065079242c43ec82e51c0a0bbc8838df285cb046c6fe83c90c2e091a131c30705d637cc04383c905ca37d494980671bd201941788df9039221b43e187a9088642c43d880f71bda109c1de88331136411c1318d02877b07240f1814508010e260a98deb023637f42d684c51bfd0c1e183811b1bfa0e243188e048713019c183851302a637ac08c8117004600a401792b318ae18bc288825701a21d4438d838904be098c07a43078566054c6f5811b1bfa019c6f480650792008c01492b31c02140c6f680d1038203c4681816b060e154c2aa8e030ba2173c2d6911d1bfd0c1e08d8dfd00ce37a41e480f710661e9404484a724d509be8f58df0834f054c6f58031005e021c0448df3034e37fa129c6170335069e2858669053e069c269419b906e3fb4248415382a6094c70291eb1be2019c6f481c5010a046c6fe83c901ee008c01492b305d23fa40cd80d123ae03cc6818ded1c0205ac27a8f4706ce141a0cdc2532511054e0338de923d637c40a983670335054e6fa8153033737e412991d882a7066c94991eb1be2019c6f481c5010a01941e4826f0f52110c0a9840084df046c6fe80671bd2008c01492b309e213d40688e0101e2340c4978dec8337094c70291eb1be2019c6f481c5079203dc17a82ef1bf237cc1de862d0335094e8f58df100ce37a40e2811b1bfa0f2430b84fd04de094c6fa9293060e0d9c8448df884a709bc08d8dfd23d637c40338de9038a03dc17182e71be637e41de8367114e094c3eb426f8566046c6fe84fd23d637c430b80671bd20714042806507921ea43d5908110720c1c2878df504de00646818015000a12440a290928a1f019c6f491eb1be237dc08d8dfd09fa07141e4808500ca1ea4840861704d24c346f74307823637f427e80671bd207141e4808523d637c430b90288567008c01492b31205053628185d10b9d046e693863500ce37a438e80310052008c00e80671bd205341b38df90792349c30787b321120d7c9598df7060e37d421984231ca6228c70092cb00ca0a0c6f9923b1bd6046c042853b20fe1ea40f4886b1bde0acc24c430780ce37a48f18d031a4e183c1e480f700624a4c183850f1bda05ac799902b20710c1e1e492930f66349c30782831be6019c6f4814d06ce37e4844835f1c0a18849008307010a10948f346219a4e18a43108e05029a0d7c018801d004600a401792b318ae1b04700900d0a7634ac211927120c50c1e9499201060e003445787f6a1130b9c1768df51be64a4c14147b3a522019c6f492bd015202bc2788d270c1e019c6f483c901ee00c424c85530f66052a81cd2cd0295403e6fc925f1be53fde0338de9004600a4959919101e637e488c83671be1349e0188e90921b1b048ec47f9a112052a124d2bd1a0505362869291006212642b282491bea4a4c018849b0c1e126403383c924de05343d9d02b1e6618d63158df084930924700803109361264011802925661ecc07990cb22421aca124c0310936183c24c806707924b2c2b28e0323c6340c3fc814d24de12d46fa87b5205618d4840878f1be201dc00282488ff300c424c85651c06019c0a6902b24de12d43c787e3a52643d231ac0292566315c3d982e52232228c91286351c011f6e03c8005048105360338de901ee154c2b2926f02991eee8df90288f67019c6f480f700621eec17282e705c637c46fc8df30932126c2a9860f25ea1ecc30347bb80ce37a41e480f70062008c01492b318ae03448eb80d31a0637b40b581c11e8e02146f58117023222f23d3cde90e3b07046f646a3a50e37c231ac4f31c0a37fc31b890d0c69199e12b84a106be154c97d462d8f7a1f640f6811586ce0902033c11500ce38141778df305d237d417a8df91bee04446f583bd252609c46f787e302a7109c6f64067822a019c6fa82e305ca37cc6f881530fae18b430784b68c5b054c3eb811500ce) (q (ReplayFast.packedGroup 6 0x37fc70292b300e205440cd925f1be6195401584c086ef00446ff8e05031a37f428092b300e205440cd925f1be619548f58df1005612dc3eb8843098505460088dff011206346fe8501005601c48ab91eb1be20b4494992b302a20a0c1bb900e82a3455c8f58df105a24a4c0088dff0112478c6818063005606346fe85010c46183c809849f02a237ec701803f0ad64aa484943778056455c8f58df105a2478c681929300c6008c959907f205200141af836721260df46f4419b86ee37e2008c18d1bfa488c307819b1bf206346fe90250056455c94991eb1be20b442a9801106e507b601192b302c605641ba8df6833706346fe850100e2478c681915723d637c4959925f1be6488c30784d5096e37ec423803f0f123dbc25992d0805706346fe802b0336381427d929683374acc0c68dfd00e200ac70284fb1bfe13c48ab91eb1be20b4494991e31a0607b423d819b1bf2497c35990248057455c8f58df105a24a4c8f18d0303da11ec0cd8df9031a37f4038802b231911ee9468e05031a4b746fe42538c4a4a0a0f6c18d1bfa008c95981ed0aee056a0f6c18d1bfa008c95981550aee05820c6c0232566063405781ed04a6154c0ad815502c106368f58df1031a3804230915705a2478c681929300464acc30a84ad1c0612841af847b1bd215a40b0447b8e3a11ea0a0c35f00464acc0b181412269128623d818d1c02478c6819157252647ac6f882d108c2002c7028615094e37ec26284a11e86496a250c16300464acc2a98143094113168f58df1031a380423091e31a06455c168847b252618542538dfb095a380c8db8def0b5637b223dd1eb1be20634700846122ae0b448f18d032526008c95981ed04a6154c0b0815b06be058c91444618c2e1182129c25309f211ec6ff4253831a38048ab91eb1be20b44949825308c111ee0c68e0123c6340c23d84a7241911ee0c68e0122ae47ac6f882d123c6340c94988cf08c107b60c68e0103da11860058e0483db07b430791e31a06455c8f58df1031a380416892932566233c27e84ad002e0a0c7018df30ba2140c80d925f0f0907b66f4915723d637c416891e31a064a4c03181ed1c0a185c27e8253130641fc814886d000a051448f41ed831a002c700418d88f6455c8f58df105a2478c6819293256648540c684ab09ea38140f68df3011e0bbc068806d1bd21184462806310da42c47cc91130f121f6400290f5028a0902230c1c90a0d07b68f58df123c6340c8ab92151c0a141c8f58df103da021c27a91e31a0612ac8ab82d12526018c01192b308c221b485891130f121f642a990f50482058c1b384a182b637a2230c4f523c6340c255915723d637c4168929300464acc0e48de908c209043ef88470f123dbc87a800702c6056c2a991c288c307246f4915723d637c4168929306be47da182c2cf06090f26255922c877b12c48aa844b245a1a343c4882909810e2693c8dec86fb058c0ac43738aee37a2175c2d521610ace27a84a3229906366fe8df10a22381490a929080df4a1c9208e03096a143403780632566315c6fa818d094215dc2ba8de924de1f8c3c490c10f5a0bac3338deb011a0acc06842eba5960bc417582f31bf237cc70281c9010e4ba20c6c4551bf600fc22e8dff2482380c25a850d259601e48aa86c11c0a0bcc0c6430782d6494a159c2b30afe008c9598df51bee0b940b1926f06f60562172c25b1bde1e443fd87890fc20b946fc83731bd20dec1834377838637b21b9c7890fc20b946fc825b1bde1e443fd87ad017a315c0e4830706be0df41b9814f0aa615542c443079fe237cc3688dec85cb02ec12d8def01a64acc1bb82571fe2079c86f8df2856749b4131c03d01a601e20fbc57f0046058c93790c91bed069e6fd803f096a24348aa9296833737a40e49110831b1e4c42a8789105213cc8088dfb007e45542258f9d09821afc7b28e0482a312b42598dfd202637ea07bc5e70c19002e28290bd1bea4a4c6fb8ded034e03c468182651be209c40058e0302ea03dc0a890f4801703c46818def007a0b4405d8ded25261b2c28280232566315c39781f7056637f40cd800b0c1e01e435e864f0f1219442f387e104c6491c6f48df3117606340448dfe8567189480884510d7a193c23086790c19002e39782d12526008c9598c570336183c24286bd0c9e179c1318de902d622ec879800b0b29098e0c2815b02b2158c2b68da4833707a4168929300464acc12188470f1243cc0b1816b24f237a41bc815b1bf2154c0e1819a83ef008c01491b91bd1069e85e8df51bee37b4949827904e2340c6f781a71c0605d487981518f1e1f240a88506834f1b2c28281538ba214b20a8c1750237070c89540f7896612b46fd8dfd0c4a4042058c60f09aa1f42054c45508a100a66f68d0302d600a428380a9015e01bc7388df0805300ac959802900cf0ba4899402b804600ac00d802d012237fc27c8dfd0c4a07da014cded1a0637d401484f1256603440338df10ea2205c6fc84271a0605ac05480b123ea37bc31390611fe248ba033c92f0a0d00a617982f51be224bc6fc402398ae00c408d8dfd02a637ac08b8119004613c427e84f91c0a37fc2d6866509a5008e0a98deb00ce37a41e480f7004600a495982e502a2098c70281a70a2203441598e01227603c46f68df51a0605ac46c42b382a2) (ReplayFast.packedGroup 6 0x2fea0a0c5670315031e1938de311563fea05bc4cf234d02c633d8689019102ae3448d6480e31a342f087e880df038c175402b8d0a3522014c2e90d9e0c8a011c3e71f4d00562259268801701646bb400584de37dc00282d104ea37d2002c01523c601bc00280f5005237fc6f680711bfa002c6f48d03005637c401187890f5a211c81292230aa6183c932889a8053002c6f491e309f600a2011cded005637c40058de923c6340c0b5806f000a03d4055801500e237f406980750046000c6fd901308fa183c2a98f332056226a015d26d001637a48f18d0302d601bc6fa80ab000a034c05d92b321e61e243c887e10ff602c46f986d1005637e2058c0ab002a01c46fe862b1fe101be00a80af001637a400280d30176478c68192b301e648947008ded1c0a01bc0b58df10ea239c46fc40ab802a0d7c0558df1016201c46fe80af001637a400280d323c6340c843908b0aca49ba058c00b1bd200148f18d031c0203cc6f688911be902ae1af80711bfa02bc0058de9000a034c8f18d0323ea37bc0378e011bda05ac87987890f5a053c2a990e680df01c46fe91e31a0613dc702863700dd01c60058de923c613d427e8e01005300a47024015802a09ba015c1eb21bd00560058de923c6340c05b878f0f9200542128ded038242fa00ad1e31a064acc0588def03d2001406980bb005602dc3c4884704820d7c00a87e100e237d486f8df30486002c6f480ab24763d2c0e28dea816f02c46f791e31a0600f40058de9000a034c95e8074816309c46fb40ab801637a400280d323c6340c0438085015637cc6f58927211501c6015800b1bd2001406991e31a0637b40e0908b1bee0d7c2198071010e02149154071801637a40028ded038203cc70080d3017a478c681806310da424c3c48003007e43d44198dfb0956154c8ef8dfc8047478c681803f000a034c8f18d0300464acc1c48074805709bc0058de91bf2072400280d323c620646814015801637a48f182488017001406991e31a06018c01192b30016154c00a80f31c0237b4015882f018e01c493c8175060e37dc7018df106f215ac6fc8dfd03860b74255881a80e301c40588df1016e050416e84191bf105060588df10056211c038835f220e37cc0028015016e002c39080c71bda034c8f18d0300c646dc1208def001a09a443688bf037e4be2063c0051c2e005205bc0b11be200ac423807106be441c6f98005002a034c8f18d03250237bc8db848125d502c634d8071802a1a8c0058181005620bc002801501e63804005855301a6478c6818023095613d44a8829b091e38146ff860f0d9a37cc16b87a506a6266a015c789000a00546f680f31c02002c06991e31a0602c425a9272802b002c0c08df5005637c4168800b0aa601c43c4882f108e02dc06384610486005424640c7a3c603d400240b78016478c68184ad016315a47014071a3c6340c00280d300464acc038815902c647a487a4071a3c6340c005800501a602dc05a802318ae1c842b885691c0612b4131807921ea37bc01f81ed03ea493c6fd402b80464acc015869b02b100ae00580050176315c0ab802b1bfa15cc2bd81fb0c56095a015c163000a034c8f18d0300561e24879926c8057002c0b18df50aa6001406991e31a0620bc6fb8f41030a096c07a829b1c0637bc6ff90f301620b92005c0232566058492b802b001637f400291e300e2118407a4071805637d416891e31a06002c6fe8023256605840ad8155000a034c8f486148057008c9598161005613fc6fc402b800a008c959816102b6058c1af80d323c6340c0158df105ba46dc95a402b80464acc34d81608017008c959815b214a008c959816102b605540b1835f000a034c05e91e31a06315c0058e0101e637b40c98df506f60de41bf83751be237e475582d10386183c914400b9c06008c959816102b605541af800501a602f48f18d0318ae12d40058df51bda064c12f837906fe0dd46f88df91d560b740e1860f0f75002e8f18513000a0bdc07a4005831a37f428681410f4e031c0058e01005606346fe807122ae47ac6f882d123c6340c01192b302c20d7c0a88789108e441c12082471be60014307808f2006456c0688dff1bf60bbc1de8e0482a3031c0058e01031a37f48f18d030022477c6fd40c7801638040c68dfd00e2478c681915723d637c494992b302a237e492f8df30336183c25b88470f12031c2b58e0303ee458a063d1e31a0647ac6f8800b1c024acc0c68dfd00e205446fc925f1be6066c30784b7108e1e240088dfb028237a40e28deb011a15bc2b280d12076031a0cdc1511bf2002c700818d1bfa478c68191570aca380c80881a6830315dc6fe4151828206346fe81c906e505060058e01005606346fe915723d637c416891e31a064a4c0a08dfb007e12c47cc91bf0112183c94b4141831a37f422a81411be6023c0058e01031a37f403891572566054424d925f01a212646fc82ef206d05460c681808283002c700802b031a37f48ab91eb1be20b448f18d032526018c0438283252a42c4307886b218200446fd845524464c1c6ff8e050caa1b0434f4011807e12c4916400b801606346fe850100e2478c681915723d637c494992b302a2066c92f8df306ee183c8098dfb007e004442290c10fb201d40a09106802306346fe850106ee183c24d84470022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ce20f8f1a903f10f431d481b8d62476a40cc05f22e5205e1fa90528fd30ca496742d985ba0b647bb47e3859e440a3f0c11324f91f6e358925c856706fc15946bb8ace1aea08ac2dd02291a9e33b86a6804b17e401242118bf2084230ac0f30c291f4627a918884bf1d5c12f47bb830e3c82014c0f300511ed61d5915e8f67035482d47ab8072428a304c6771f2506a60e581a880d7038c304405180d601420b4c0f902d11e9e1f28e60867f0cfc70f47a58e0a366204cc70301311dbe06c924480f705d403d4743803a25d2397c6771de516162fb8584879f409423e84ea848316b412043c980b6207a159c0d703b907161db88fe82030714080419b80ca07243d4406d80da023c0f9810900b600d4176904303a247bc1e791490336056a00cc019056638f200cc1e90032211c3c480430792371485582771f590ace0f480190fbe20e430b82b31f861cbc26d8fcc8e5f07a400c87df10aa113c3978de51f591cbe30b930d0fbe20e444782771b891c766ce8d8b1a3a43f46dc4431886210d439f41f583ea375c25684a9094a37520fac1f50e3a12cc2578dda8e3b3f7c25a8dd083eb07d47f04711a6863f1a17dc2fb0d2a1b1236dc2f70a261b1a367c5b1035e13aa366c3f50d3d1aee8ca80c88d670e640f846ab87d61312354c1f3213118d631a8ad08d470edc78b469f8656415a34dc76707d648cc0fb466b84a2095435e4667a4ea1c9a332c16308c9195e12a8d548c6f1c4490b413f828604fc3b7458b8dfa4cca1a0c58b068118d62db8ac68c63177490c41f583ea3faa317c5751fe20f5a316c05f235208e2311c47900b213aa265c685099611d427646218106018c06a8e548c2b14149584607899e1cd43a386708bfb1c6c74a45f78b1a16442c189f28b9f017423c45ab8afa04244c44595852a080a2c4cd89246115ee78f8ecb02d636422bac2f104ad15ce1cb91b484b3103c12c456d8f02382a2b3c67b1b5514ee20581f081ef19e407b450f86562282141c20f0505142e10788710ffe44a42fe4507816e1bcc90244ff8ad23af2262c31b0889130e0b5816d1a3912de27a8f2e894307040ee449b82d6345a247c32911e112363b083e710f9005627d801488f70fbc6a4446580ba353c23c446181260a94762443d88be12621dec2f123310e5609b812f08fd0e461e484f526710e2613f8e66821f043c6a3437f8cb24abc1df437d875a3c721bdc997046605421bbc6a506eb1c643ab875286e719ec9ad436380660a5c14e82ef05710d4e26791a2860f0eac68942eb8cfa0a3c1f182c8850721c43ff92e30bf908c609b823084531a0c1148d4284c704dc691425f8d4a1d4a12dc6a9230d09361f68dcf06b5091e1f3920e829f053c381824917fa1c1c587870517ba09545df82470b26041c1cf8d3e848f09243818bfd0c822fec5df86d90e560d8c455414f8492053c538870317fa1c1c587864117f61c145ee8bbf04aa1b646f38ac106660e4c1238a0d0b26243c10291c0829f09243818bfd029e1c1c587864117f62efc20c8b5107e61b6c12683bf04fa0fec5ff825b104221c4970425b8492053c3838b0f111a2e3c1378ac10e062ff43208bfb08322d446c782050db60fcc12683bf04fa10a417b80a5058109361248707161e09bc560841916a220444008f231019092638285bb04922adc3838b030e021c0c5f085bf04aa0e4c12688fb14010936199838b02c6056c084923c8493053c2dd87050e062f843838b030c822f7c38087590ea610642df85bd083e25a44b38de701362992123c333072a36120a7c68b04b6092435d86b90d56091c12f8bff177e093413187350e6e1d6c5c7814f116225e2126c97d0e0e2c3c4af86db0db2108420780d1171e0a0c17b82ff14e219045fd809f04de2b049678205058209f432c888704990a0e3838b0f081e2e3c1f98e970d89098e12d82490d56091c12f8bff0e0e2c3c34586d904c60a0c36288951106196413e885b16a209fc53882e58d12055a141c70104de29c412c82ff171d09be1f68227214d098e12486bb04b61aac123825f12fa257c35c870517ba17340688bff0d161b6c560826f171e0a0c36186c50a260bdc17f8a71013e19045fd82630d120b0416583e31a6e13aa141c6db0f020932137cac10e0a2f742e68707161e1b6c137824c84b30f9c1998fa30722096421e426f92fa257c06886d9110e196413e923716a209fc9258a70849b22c4401824d0695098e10292ce846308c4691414f8f021b1417b82ff14e23d4c0a7425f8e0a097c2dd8be284bf16ec12f87590d721aec38287071606259c4b48b81081e16fc0688263087610fc07980eb0e7a4bb2131c7050e0e0e64581425f8eb21aec34587050e0e1b6412f87510b7616fc581896712d22d1c19d82630e5615fc232426987ca0f5a131c8ab1162220c3c086590d8a09f417f83d707c6299212fc6bb0e0a097c2dd85bf12ce25a475c425f8eb21ae435d868b0e0a16ec2df896712d203442fb87050db21cac45588830cae196425e827f25ce2992124c7050e06092212dc7050e061ac4124cbfd0b762f82123d2ef180109060e78eb0846f073c40541fb86763a7a0fbc767254107d66eb84b11bb907b62f685e70c9d069e3b091091b3d066e2f98236831b17747d94181a0f63aca0abc6ff1e31055634686c282a31a1c306414f8c82) (ReplayFast.packedGroup 6 0x97c3368f0d0b5a0c8485992a2850719ec2678e43207d050e0a1828302ae0fac04c85b70b1221d45e58a5d179e0ecc0f885df04fe0fcc2078afb0b860cac5da83bf0a621c343714397840a4aaa141cb3f17a22cfc5bc8099167e0a0c2e18bb4850721d40a18b3f17961d5437d8f110aa614c41cb901d0b3e297417f83af15620a0c34588eb07e61562411c5dd0e123baa2acc4290a1620821d7d29f11f6246c689867b15f60c941028bcf0e1a177c76e439794ba0bfc1d783f307ea23ac57d868b072e377c558850b11290ebe21488211046142c4048ab1075e0e5c4fb869f15f50a0e10782ff1bbe156444a854f0505050e04c814312b92586344902e92bb16dc5e941438132050c2db8bd08d8f10a42aec27d05ee0b1a2adc5df0a1d050e5e2887501322cfc0a185c31cd62ed41f585310e0a156c2a28afa8ab71c944558de50a1e2f342ed85df179e1ac41b94143967e2f1404c88751a2e170c2ce85c316f22ed429887050e4a22ac45488b5101e2184413855b1aa22bec0a187470aba2ac41948dff11422f3c2ed83728abb1c9445a882711621e044b0895d1ac623ec3638deb09ea0c0428c8d45085221541fb909e8287170c5da87050e4a22ac40788b5104e354457d8531115221842ad855d02862ac419493471a62083c0938a5d13ee0e7c6708f108287170c5da87050e4a22d441388b10f02258437f83ef1ac623ec8a38deb179e0c040a189791b91358e17f826f14b935461fa8ff3085209f417b82ff058e297268bc5c31cd52f165e58b3f8b6e02621f4c20507d121d604c85b7167d1d761f5875c84b3200c43a923081330964326809895f3166c81a425984b22efa353c7571e221b9418a8d43058e07cc35389f5853e426417687528d4f005c1f887571e220c548c782c70dce1b9434086a504be1a9c1448fb10dad10263ab8d1684b3026412c84091b122f045e48aaf14b609246c08bc48813005c7aa85250d021d5c35286d70b7e16f46be434d8bda3c1a12cc0990a4a1a043ab80a501560c546b1929b2171026604c8bc682af0fac7de409982ae0264387825908122efa12ccd5101322cf412c8bc1155e296c4fa8329024e083c1a6880310ea48c470242598132055c6a88b3d17820ea41f3870f0eaa09640f883f314b62be41958e0b1f7a2f12705c5df04fe0dfc3468e058c8a2f0a6a8c157013216263448d508a8709742fe415781322cf40ab82ab17822f1c5bb8aaf14b60ca410782ff0a862be41fa91688a872efc10783a313ea049c75b8589178a2f0c33d85bd0a85380e33d881a85571bec3aa8f1082af1d540ab8bc1178e2ddc52d82ff05562be48c98bc512b719ec94f42ab85fe1d541998397253e470433d8205178a0aac95541578d121d540ab46b39006221c7664545881e1aca04ccbc901322f044ad8aaf1bce2efc52d80a50a89256e00b895b074a2efc6ed81f7063616f47864e018e3609626fdc205060d15162df92f08133026459e8bc1178e2f245bb8bc51bf62be40a78dff155e0fbc47d89f50b2215147044dff865236cc2a790649bfb1a2405282c88a8b081485340998cf62f0459e8bc717922ddc6fd8af901322f0c40d84c90a87005c358881b0bda1c6c4ad8bbf0eb216ec97e90250b7e107c04d8f06813302642a2854326923ffc8354099977e1d6494f8aaf065202626fdc3f50e0e1c9c45588b5101e209c7f9842904fa0bdc17f82c714b50aae15588789bf317b435886749a1714c46854df78e2e1ac4711881a9beb188c81f4dbb883236ea319c0170c6537ce3588f4e865f005c1974df1848219b2148c2911bbd37be1d8843a9bdb103c11e44038386199c7af82e109ee03942014deb8b6e27da6ecc017026e37624afc10902b52566709815a802f005c4af85b712b12cc62f08b309bd30fac3a881f09bcb177483588ab10e2143c2a2934891e30b7c4784ddd88d249226edc76707d611126ebc12720d10796298850e83bf1a048bd40a783ca029c0ef4899828a0c9c44c4dd58d1a377a309c3e50c25374627a84889b5709c46914da58e32168a6cfc2751a8536661fa8eed1fe536263ab8681253d3596381868d0ccd355639388ab0ffe351e79190589a870fc40528d3f8d120b2a4bcc6c50d1a1a444bc4d378eb23a9a695cf8d1dcd349e2ee85310e1211bc8424d178d06055a681c5ed0d623a0262bc1271019254637b8951052a0f725f0c05d1d312f7637c83d520dd2e3678681f095a30ec42624ac784ba44ba0ecc66d0ce60bbc837417983b2351406f817893e71a3c28a86c29337306c13f8b5c816713dc05947f18e661cec22242ab8fe20aaa4becd33185109a677885811719003e8de800f1cf507ee08585ad03f609a4405492790860052350c92723f613dc16a86c10d4101ae27b806a92f311244bac06909fa42ba4b4c7591e35259e37c89518a7e14f401a492f810e02247d2492789ee445248fc7271156220c33382a30cb10dc63818370921b1c0c33345f58cfa17d4146866e8ff305bc3fc44b987c60a3c887436782ce188208ac1c906ce12e408a48c9811e2322481c0df00c60b5427e909291e3035446743d787be0f5a462c38f07364942457c58d14b9229e09581b2913713dc3d04891807603740b88074911f021c16790b090fb03cc29640199fa63d9c7e78fc900323e22422c75b08163ca241bc3932479)) (q (ReplayFast.packedGroup 6 0x43c03f858d07de04cc18382050b862b640dd8b0f14e2024c38382af1bc21c92087c9770b761c5c39185a707de420c0878c2f006212542d5410f87de420c38b827104ca080c0198495021d080e1f790830e2e1bfc1a886f30dee0d6c6ec8203200a3e6c31d435187de420c6e983510b9a170c92a81b49ba70fbc37f8dd31e312d1e2c9810694272f8c50986cd17290cb65a3832d13b5156e40788c11cba156c5c84bcf973e2fac3668b6095b329c45ff827f16a12ac617f8a80883b107420d8ab095af0eac5e58bce908321044c9c5cb17c1263e77e810b2545031e0638ad88f7f093c56b4773823e0b720a0c3eb076205023b6c707159a263c4c98c1b1abe236c39480470a8e048c4558d9b101e17942f187730ed21efc3e68219054203245ae899b08c645b40e381988a672b346e08a1885bb201c0a2905706de07a416e82430fae1db42f185330ef52f3e5e7802f065d385e3ad8e1695cf2cbc0648a4704fe2b9a7a0c7591e813d0e1d2869a9e830e94594c5bd1dd51f560a2855e848f06443ea927c845b08b409a824695af0a2c1014a098b06164450440c79652289c0638bf49573160c55c4a9f8b062fd242dc7050e0e2c323eac193021206420cec7d510b606747d080d084531c1c3818b2483cb2b5c54a8abb153e17840f240a187e202841144b6b8e062daa799c591139d3cbe2c88a18985f3c84116821d185d16ae29c8988821f0fbc1838f2b06b604dc08785aa9e571bdc19c89889e430fbc8e0835d026e2f2a78ccdd906b530be1f78dd917960d62350c0e70d412ea6324807e96d71c143838b08955708ac6a14aa38c6a28e45558edf15452a266178b2915122dac76f8ba89e2f08bc1834f0d87ca3c1e37e868522813bfe2db8de49de703246128ba116422a0c76f8b629ddb30742db8c089dd713145c64edf84fe4142571ca9513a2049c5714edd864e1c1c79190669b831c1c19392be88ff0eac37f8335204e1cc410e822d025a11fc6e04edb8212494276ccebd1dfd23161f8858a80b723141c3405780ae016c0dd46af883e1abc7ad497d8e4616ec4be4ecd8ece401a762c22f214d3ae66ec88369d67160c5c14eb19b8a3a3c0b88f389d5714a429180d091bb160c46e4ea78d163d6a74fc2010ce13a661bc838a882f107c0684415882a105c068437986660de40ad810906b12ede2c18bb6937f16442c689be9d2f160c2c889c09cf707540684e738a2222321cdc39b1bd939c61cc831b087539b675e838e9cd310643094d818a22360219fc33f1d2937060878dc09b9714e46e54e61844e350a72ac4d10cd9394e09983ab031d375e2c88dd69c871d9c7944e3d8b22272a34dd2b70d3538860da81a9031d37c61138d9e926700f449945598ab2476a14ed29905390dde352867706ee097c37886ed1be20f62190c32120a929663668ff314b209fc5dd4e1fa1361d4a440c86f11023b3270bcad11719384e4ac83849c17384c70588ea9c27075471084229c171d4484d80cb1db53816184831301a1380e2e580d09bfb0ca475b4deb881e4a945f04de58b7e202a2a2c3eb0a89373e40592a28db71b6c9aa4d77841e123a449c27f0d1a399c4498dde92d3107c4b448998e1a2262411c4cf1c05161e2c38634903f0fc46fe43db85fe199a0a1ce690369026637986f7103d01fe04c807f02860f5e1d98e44863314c44114143813201fc20583df03e201fc1d88143013201fc20583df0eb61aec05886ff0dd61b941eb8ee90ea6232479480f3013a41b423281ba85070c6c6bb4143813201fc2dd840b07b61d6c0fb884507620c342d185d90b7e0f4a03fc07f02860a0c37d831892a31d5c9134017802e2542464c01711912e3600b8b8c92cf005c4b343c9802e0f2234dc0170d3535f600b8d7c849b005c126437b802e0dea087c017021d11fe00b847e9b97005c6e54395802e0e5212dc01704b5002e00b800a9b1b005c9274067802e019a6c0c0172249265e00b89969aef005c8984d63802e431a6a8c0171cd9345e00b8f2a97c3005c7864bcf802e3f02356c0170d591e9e00b87a6979b005c6bb4225802e08925e5c0171b9d2f1600b8eb89783005c6c6409b802e026a59fc01724bd2ac600b927693ef005c84e4963802e4632304c0172321134e00b913a87a7005c89940d1802e034201ac017006901fe04c828300fe050c00b86810e323b642e5875707ca1aec2e186eb0dce3b7c77480d10a52027483684eb08ae134c23c825f0c120f4c5f0431981321d5c35d407f802e050c1418757013239ac2ce89f715622efc4b183e50d763dac0d285c70b921ba476c8e0f240a034459f80250a52027418c807e967f0ee46704ab19b120a0a4fbc143179525e613686d692bb1bec3aa86ba923702940d281b6912b0cd41f08ee490eb17cc751428382862f2c04c83e5177e06942e38283238e0092141c283240a2f8429e84788287005c0a1875901320f9437187390dd61b9476f8ee91c563ae42ea857f10ea084405285b7112d21d600b8eb90b7a0344836809d037613ac26685ce8dc746542b38024828716dc5e040998286193404c887502861d5c34086a7253e16dc1a98bcb0b862f4c7358bb5179e2ac437185310e0a3ff2371c45317690d4e34086a5099e0d4c1b982010dda0bb412f4559a04a18ea1d7c01707d61d5c35286772342489c37286e70b8e) (ReplayFast.packedGroup 6 0x554050810f0dfe04847fc88a910c2201c458887f1156203c383868117523bbc8628a23053a29a20aac409014304847fc88ab0e0e1c8c2d183b919c2192432180a10d023bbc03f90c503ca37043ab815481431c8c2d183b90c92338405083f122ce4d548e580aa82bf05740af92431fb6044c01780cb0c710b765868b091baa28f211fce090bbe04f46e442179b561cc20aacff91156203c4da88c11cfe277a090ce4f0e4a22ac438812115d24b84578864115d22bac7278725116221fc57989d90c922bda090c7231c9e1c9445585a310e2048408783b90c8201fc0aa834125c22e120aad2e113d504863918e4f0e4a22ac2d188b10f0221fc438812116ea2e1c97085e1170a08fc1a3822f0c922e2c0aa868d042e186c7b384ab04f2362a090ce4f0e4a22a443088b110fe04844f689e5053b14c4092c5e100c2121430f83650abd04867278725115222ac30286ff0e46168c45987b710c2201c42c8145068209d413282710d2e193c2fc85310abe01a448f898316f60fbc6a18177023a04840928d2306b62ce452a86f7064a1bc419c869f05ba0a740ae8ebe82ef05dc2a8491f868e393c39288b10f0221fc45585e1090a143c5bf8b33042e348c7ee8ec88d2f19240a287251152218445588710abe1a5c5bd92e117491a5e242807e8c0b1c8c2d183b9068227b44de85310d2d0d065439021068108fe4f38dc11549085e2f0823f06e21a346b2815503d6247c07383030c0a085a543c3411fba3ac23b9c7730e4929a653488c1169526964d28a868d2f17846c944878bc21a5c243861a847f178434c823e951308ec5804a6b960e379c51e4a59827a4b7a52bcb1d0b6e2c4a4d6c8a9100e22ac4078edf14b226b2524ca491baa2d12517ca2f1baa2ad2522c78110fe2afc6ea861c938f22a440389c70d9a2a847868ace947322ac4078a6b11822d3478680c893f327241088d23045e30aa180c983156627e41808bb88abb0dc42ae8d64860322ac3ff88a91ae60c0482c4a2394462fc43668b6694630b0c1658ff11fc5289e6a3863493932fdc51486cd16dd27064e489d91381187651889d9147108ee2f083710d1a359413e861d05ee0b0411d8fe286431a041904a1f881637aa509c0e51fc912de06e84b68fc31d6c700477187021f8209fc065027d04160828770834f0e740d34a0589e6473a44dc2d511350da606e836882d300ec0b446cf8e7a1b3a1c8c4ab0721233e01e91d088c30bdc230466381c6198a16fc2df119d22be4578a8486f7241c1bd49f39cbe35424ecc709166108961128f20938b043c39185a30c823b7439588ab110621c439183b90c6a0dbc4e28abb209e0d024d2cd9916d10d3e39588a9100e379c1a78a5692fb1cac3b9c8ab110621c41b7c5df25be4aac09ec469040a11b208fcb271bce2912006c60f001a081c19388b5104e22a440388b10f0222ac40787eb1182047c09e8301144e277c38b897c8603011c403832710ce1dca09ed2131341047e502896d17ea27cc1808ddf057e1a440eb816520fe0dba006c9b514d2011c4548807064e219c4558883023e051416e836f001a196c986813d043111b640f846d1e9925f64d280c8869f26e41088a4514da1b34527434b8c6a1cac45587ff10e225f41a788db069608145938b2f0dbe08442fd84691a9a350a4d2c7590b5525f66ac863490b718d446d8f128d733f740ae8339241115262c8858d13c90a7e2c1859113b102663778098821f043c113829f0927367c81343798d12027c4d2429f821e08b61138d9f0413089c78e83370411074616581d10591082640f8d4303a30c2414f410f8c82190c0e888fb03a2043c183813307ce4adc1168ad700620eac249410f83a2043c104885b06f21c944558871101e3a8454483ef02660c1c10281b5255606545978b73102e2eba1bcca9f10b6160c2a48db317f10cb65f68ef28413043c2dd897d1de5074635c83330e3e0e4c12a8387071607441bc833307261bfc104832c940709b46ed48498bbe280a35cc10f0e461ae41f383a5256e39147a081f1082641f44708a1f185e00c40ac88490b42216c7cf8ae700fe0d045fa90c517f1212601885cb17c2212483846b9821e1ae45048ad1160a28242db8a12960b08447764ad194123bca509cc13172e2c5c5ac8edf14f11ae62dd807f021e2d1c77945a58bde3a8a1cbc397060d124e1398e24821f124c087839304aa23ec199855b8e2e14ee1c3842107160de61f7837889271bfc087833304120e4c196c3ef210630ba087c717065a0f9c1d292b70eb6043c1168ad115ae2e342f786b9092618ec12e8306821f043c19683a5256e0f9c3918f410b4a01fc5a3875b0a76171c775453b874a0f9c29d81f120fa3d0456c8f9e865b0cb419a8937021e0cb406483350e2e0f843ac8e2b22ca3b943918bc50b461762196c32d0ab616dc1f78937026606d419c8de48ab70cb408783ab0e4611fe2ce8133060e09cc0c9432d821e1c5c03f847f0bee16dc1968b1516222c1472790c4865b1c1c39288ab1152201c430832d142643142ad8a72960b1d641248a3f0e4a16ae45a882711621e04870447f80fe2d1c23f8b1f0e0e1c944548807179e041a23fc47f16362c14862447f8e0e1c94455887125c22e6c157ca7d1dbe2d72101d05116b9043e08782af04050d462e58e16855f459423f42038b76))) (q (q (ReplayFast.packedGroup 6 0x162c9708af0814304fc0a280a1001a031c2dd87070e4a22d441380c9184a2d841fa8ab10851098e0648b60818f031c006813f028a16ec11383f10e0e1c9445a88271156203c3448d6716c208ee1138492841311241c840c7828a031a09fc145001a16ec5cf40a19b12028438381450e4a22d441388ab101e1ffc31a83270692082411d8d751b3204fc37e867f1dde3b544f0423b9daa26e2104c6351daa27ba050c3151cc20fc438381450e4a22ac3ff87230c6a35cc1028643014105160068145053a082411d810f055e0fbc383872511621e042dd80c91de6098c76f85c314e1098e131860484770514320823b041200342dd80c906020b7654e8edf146908ee14e8145001a1c8c1dc83f10d0e08ac3208a3105ee1c1c39282a111621e0443f86fd0bf245042d38f6704ee09846e28f89007a07a410c87cd0b86211c3838c0104764c3436242098e0e0a7439288ab028a0034104810f055e16ec44180c91de6294c5ce8389166d0abe3918687233608bc1f786fd0e3245042d382af04ea486c112835708aa3caa157c22f1a850826383872511561ffc00685bb04122aa214ec6490289082676a89e8828b05140068209053a16ec06482ae853b170c5c842639baa293210ac32b15310826383872502f322ac43892e100fd05160bc8145040f043c0aa41ef8eb23c420bcc409028b05140068ff911561ffc6a381778b762b320afcff911521c1c0af40a1877202820afc3271091051638387728243173470140a1862a1a0c518400d8142003408fcf13163d0286050800d023e04841f78f0717d5048609080a1023e043c5b5800d0e4a22a4430815f028a0fbc7838a1c828b14c41178b6b0e4a22cc3db88a910c2201c45588590e460514366855f0b460d04324827502f212140bb811d13f105e652f8b4317b2348c17f8fdd1dc1057e08788f9175a157c2428b7c8243028408f822f021e2dac0068725116a209c455880f07da1a1c0908b891ace2d3c5f183350dfe1d2c7b44121801a02840878b6b023e08bc34383ed0dfe1c8c2d181210a620a8439288a910c20d1c0a2855f068209d413c8265228a057c6a98ec91dc23b4c06f803d05a207bc10a87cd0f9e211c3c58243090a01e208fc0a1021e2dac006811f02f2081c5b58725115622d441382091152218440381450abe098c1088c2b090a2f52131c07f090a2722104c80f17ee29b45f985dd121e36641088b4e82f31c944558bad17122e9c2ee85310a1e084459d411f8142043c006811f17ee2eec0bc8bf2823f0034050810f023e081e4fd8a29144a05e623780c4823f028439185a3028a047a090d1411439047e113881f1a86057c13a8ee68143003431a80a1023e04844e98b0b024e1c142988b1520ce41a43c18685064a2b9423483e5034a34446e64121801a18d405087070e4a22ac45487ff10c2190476a89fb140e28a42428f62823f003431a812113a6049c42d8b1e8143003431a80a1023e18d4383872511561ffc1a7813f9daa2892050c00d0c6a028409089d3024e0d2a090c00d018f1cac45587ff144d028600686350c862dac39288ab10b2028457f89d316162c9c093853108de1542050c7230772190c3418315001a18d41938d31040a0a72006c121001a02840878b6b0e4a22c43c080c7027e19241318b6b0e4a22c43c082dd02f20fbc7838b1c82f314c439288a910c2417a09fc0c704120282063c0a1021e2dac39288a910c222ac438800d00fe4b84583934116490286006872302420ee439588b10f020284320864916d6031c16e826302f22a5c4ea813f1b5105e639588b110fe276452b413f8a621cac45987b711522184458887f1156216454b89d512622cb452381270bc2121c3d28485040e08340bc85510d32157c235813e84c72bf451d8dd51601031e3208b6b0c9217e439588b110fe08ac34380c7161a08ec58440c78e5622c443f8b6b018e1c8c2d18f670542098c14ec3f11461098e13b82611b8a3e2401e81e904321f34423824511ea178434c87a4818f2a2457e40a182421cac45a882711561ffc438800d0142098c03f92e1018e2b8c4968b071256290c1dd8705057e0bfc201877e84c70034050872b11561ffc43887230b460ee4670807f25c20d8457140a18e5622ac44188710e46168c1dc800d00fe4b8454a89d1160e049c6f187051a5a3a3c36f820508ca11b2006c1211ff222c4050800d021e0a7411783650a66098c196868514721bfc3c08dd514ce0fbc8a0432d865a0fbc78342639ff222a443088b110fe22ac42c81250c360fbc13186048c373fe445488071dbe1b344db42638a6245941318d23023a04bc2a889971bb918167838b5e824b14c438381248a673fe44588781135a0fbc2998f07019114ce5248b4086cb003414e8209841208bc6cf4209845e409c104429d801a043c05081558e46193a006c7230b46048400686410142055414e83010e460ee47fc8365138e2af21b2cff9116221fc4e0834114890c067fc88ab0ffe0c9c82c8ed50a8e3a0c50d85b714210a767fc88b10f0222ac3ff8707060217845178d9b0a8e41620aac7230b4604841dc800d1ff222d441382a1045602946a1923505ee09dc7ee842d20f634f2006c723024202847fc88ab0ffe1c1c327807f218a055429981e51ae6003482c41e58b6e2b0a0aac0a10e46271432740a18c92) (ReplayFast.packedGroup 6 0x1cac45587ff15262b84537880d0a8e19040308b1c83732c3c0b1864907e202948c084cb041608d411181b90069082e3248b210e5622d441388b10f02350c17b87dd0d8a2bec28a85170d222bbc4948925085a10a40f7c1c3212105de8678ade825b04143918efb001a04140968b1b0bbe37ec487412d820a04b458d8a93235e363a096c1051a1a1cac455888310e22c6c2ef8a59121d04960878b6a82471c9c3828a6b151d041600681051e2e049408281230c6a05dc2fc812d1e1a16dc5ab4125824a0abc0824125824a048c31a81050bf22e7c5b0812d8e0e1c9c45587ff1ae622d4413880f1b3204b2092c12501910416082870702ee1c9c455880f0246003409983ef036a065440b81ef1d422da20f7c1770e0e1c9c455880f020a003409983ef036a065440b8871024a048c012810f060e3d845b7410582ee0494091800d0c6a058c08283270e0e419408e9327004a301a082d0b70e0e1c9c45a88271156203c4d287070e4e22ac40788a9100e0c9c83290b7008e219c6f3820b120a293c1fa88171fe60dac3bf836d1e8a0b3c142888b0fca17740828f5c82ef05dc09185b7172905de0918b9e825b1c1c39388b5104e22ac40790b7064e419402383f51fe61f8c214412582461c1c00687b5048a48d2091c1230b76048c096812501921c1c39381771155057e2d9815e82ef203c2e181ee825b05dc1f8800d025a048c0bb83f10b863c1c383872711561ffc6a38ac082ef048c00687b50e0e1c9c45587ff1a8e04f40bb41ef94e223045a84135811e022c1644125826a0abc0924135824a048c006813307de04d42cb85b31d42057e1d58e20826b003409287070e4e22ac4388397173504b6483815f026a04b41bd847515ad057e119868906b6057c37a8e6482bf08cc483835b049a1bd46834125824616ec092815f019208540f787070e4e22ac4418a5317422cdc3208389173907be38382110e4d057e0af81e51c6a048a0afc1230b761c1c0af41258c9207bc0918707001a04940648727042a08464548849173507be3248123001a1c1c092815f8e4e22ac5cd88830e4630d411f41258b2e4b92091c00d024604942bf813307de06d49218e52824b048c0068f17024a048c1f7800d026606d410887070e4e22ac4078195102e3a840f785b716a50496091800d1e2e04920a2c6f506720cdc306847508ee00d2092c00d0422048c3da80c90e0e1c9c455880f03de29a4087893706960c9429880608247048c09285830b1a2ab2092c7070e4e22ac3ff90590a96048e14e815f0e0e084439381230c9208ec09281450eb21c5c2d585b7146505167868aa2824b1c1c39388b10f0221fc455880f024a05146ea861d145d0496383872711522184458887f157e2ad40928ada8477057c14e81e587e23c1a091c00d02be17e438382110e4e22ac3ff8163064e41640f281230a8e366c03085e30bca1904383872711561ffc82c811d216e011c4548807064e219c4c187770fa6086476f823b181e4c9c5b8423b8e0e1c9c4548807064e219c45a882711621e0445587eb24260afc6ef82ff1fea0394348868f04761dfa14ec1e502be084414e834f01920b721a7cad30aba1904567429d82be1c1c108872711561ffc6a380c9053a19041a5ca7f1dbe2d7a14ec7070e4e22ac3ff9059115217842a38d9283cb19240afc15f03ca0a742c18aba853b1c1c50541e5853a16345db415f82be0d2c0f2834e86971c1c862807e82bf0d3c38382110e4e22ac3ff9059023a057c45887810fd60d846a385471b360d2c2db8a731dbe2d4a1a5c3e5264e06ec604834b14e50d861a787070e4e22ac3ff905902be0c9c2a380610c8616dc602434f8eda057c38387271156220c454823f004a2a7419588488697024c6ef82ff0ca60ab20a3c3fd028e0db21a4cd7d0dad030605a80c106450cb62ef9084842300341968f1704220cb43838ef10e4a22ac78682150b6e1c1c72e88a10bc20d063208b92865b08443838ef10e4a22ac438807f25c20c062db8b9084233acc1088b830e0e1c945bc88a910c222c443f81250c822e72157cf17001908463838eb30e4a22ac441887117062e6c29885df25be4aac2878469040a2cdc236821083df1c1c39288ab10e20e5a006c1ef13220032122c635023a18f20f7c24503de00342c689ca848b00342c98e3d03df0abc0f7800d048a0c042dd87070e4e22ac407872323aa032446089dc860317dc006429d8e0e1c9c45587ff065a41620f7c301053a1bfc0f743019d1a003214ec00d055e0c0414e85bb1d2d0cb62a68db286030a744e1413d8e4e22ac441813c855f1644006413d8bbe36cc09e9000853b1c1c6aa4215864e0852122c549001908ee1fe9090828b28dc46087591c2a2a8208fc5a71311031e9aa8bcd0155028636d8d42801b028408f800d0b76031c08780a1028a08ec577872b11621e045208b211baa2c7211dc0a1018e0fbc006822704762c3c05286890b820de42e28d18828b3624063c00d0b76028406380c9139e2b845498127268d031e1f880c7028a1bf43439140828b031c00680a112fa04fe2d98b10818f0284063872b11560fc41508723077204fc2fc822b0d0e190451885a705ee3d9c13b82611b8a3e2401e81e904321f34423824509021c0c3bf413f910621c41b78b1a818f0fc4050872b115621c4577875915d2)) (q (ReplayFast.packedGroup 6 0x106443a8ed88407080c0ac8333020a47041028023050a1c6c21b8bfb17221d64539872b0b56302221bc4370db2243a21bc7251c1222ac43892311819080e0ac8333020a470441b812f11f6170c2a1415982b2008c101442d8e2e1ac42f68d37085a16ec2df863b084640941768df882b30414011800d0e460564142411f80461c5c35885ed1cb610b4617863b0066117408f90431bed0a161f79083050910b62f686b10e2e239433783bd1c450f9e40b83e71fe5103613e85068813160c5a4434da0c61d4a156c67b0e2e1ac497b9025069904166c4839300460414101c75912b60032082c0230726003433d83ab0e46102494f81051e5e2fec5cd8b1b0c0e09f4101410580461c8c1c9800d08120eac156810511c23ccc7df8e6b0e0e3a142e183f516a10ab60118393001a19ec3918409253e0ab459087071ff222ac5b1840d20a209f43038c00855b003439588ab055a2cdc20687071c9e170c587440d8cf62bbc5c785c3099e2e0c40d8531173a177428742ad8e5622c43c088ab0fd6003420682ad0e0e10b2156c67b161e133c303827d14820bfc1568ff4885b41441fa827d1d0a181c538440d8cf62d4452684cf0c0e0bfc7fa827d055b144c88d82ac88131bfc1f083fd02b1100e8b28137025e18cc1aa83350dfe1c5c358824f08be099474043fd8cf645020acc3e10dfe254419a83e122ca1bfc774893707fa409c617821d02b221d473585a10805101e2f987170d62117c12e8e8088070c8c587856705721ac43a4862f1a550ff66d586ff22ca0f8419a8137025e18cc00b8b0f0e0e300437f916507c20cd409b812f0c66005c538835508060bfc1fe86671bb21a2c15c40179ed6069400b86f88807459409b812f0c660d5419a893700461bfc082872b11621e041fe8dd90cf6159c15c868b0d6a1d243a086c3033a1164289906c87fb09942ca43e784fa065428343bb8be21efa127d1651bb217b412743a9a446454c336424f849e16521d2cda10ed50dbe5b6827f15150d8e6ad84ec869746b42ec4323834a14f426885b0856b14e46d1429d845e03da135c0330062116c1358227018e18546a14285985e07362f98363039909ae33d91a7052e19b20acc74302b1077e19a8bcb06c6077a11fc0cb01720c8a108c6ff228d077e37a8bcb039b13348d3411f8be619d2011c3a50046047c1398d12823f4adc617802100460f9c0e640238fc2047c1d281f703aa0e9408f8ddb03ee0b9c01192b707ce08fc2dc80d0823f4adc1d2811f044a0f9c11782b4823f077c1f383a5023e0d6409b812f04224adc011834b0dfe193c6e58c2e823f0e94011811f02660dbc2b4818a823f0ce437886f704224adc1d28023185e0d2c08f421184da0c741d291c107ce008c95b8d131e420d7409782110636264c24642118de21bdc08fc11f092a193a103c62b04f504b64d7858f1375008e096802304ee0d2a011c3a5025a008c34d8ddb04d6344c2d14023874a04b41f3859d004604cc09b81cd81020c6c3ad844480470e9409683e700460d741ac826b0672111421d80ad24fa06060c7804c825b06041038761050a0ea42cf8a03075207dc95b8f21204e470437b86f508f6073495184e509ba191409641cd839a16dc92a4207830216743b382850b4506060c083a92039060610881df074a1a6c0c0860b08ea4604790418183be0e941b7864f053a1ae434d836f0302441433d820714410e9e6dc8fb709563ed21cbce110986389a1c8c685253d084610883a50d0a0f9c117921a86df04cc2f442118eb608421abc1f500fd08467a182850b0a4a7c0ef83a5256e01fc6178d250c9e17bc1d283e704220dbc28085050dde1bdc5638356850b04cc1424243a61a090c1688fb886cb189c13d423b84760d921bdd025250624221b0c3611b210a7612a829c86df084426b850108cd05be7c4816f1d9504f63f3813c86cb3f2421b8dc486c33e0c2558f86852f0bbc14b434f8cde19c4048863286970f9c1d4876108890cde6c58f7309563dc2142c3a707ce0a1421f430381ae4232153cf571c5a0a9c7bb42c985923672123c247087d0b76314843c85933e442538f94856b1a1423a921a855f037c16883030fee43043ec8f30853b0f9c199871f070e1034199871f1d310a161ac87710315093601d80390009091606e81e2847f1d9c26241e58e22079489e8dc2847708ec6e184a91b7d08ee25682b4846707a485590d8827b04f47e142158c9601fa108c87d0889079699d84a31b79057e2f0868d0e120cac298848510f504fe17486bc827b37142538fc8825b4904233412590e2220c96f8e9d080d048e6a1881f05c64a9a082c59113d1003600681051e26041458f800d825a16ec00682af02450036091812d020a00340f2812502c63c1c1f2813d0b6e2c0a09ec7050b061c9c45588b50fd6209c09e813f0b6e28fc5488adf05fe0afc7b6827f0efe0ab40e183c6827f16dc58b413d8b6e2bb2092c649024704b40828125027e00340968123024a165c09983ef0f6a00940af4125820a04b4092813c82f3138c8a04125824a048e0918105025a04f62db8b10824704b42dd8105027a05e4091420b88de01fa09ec12d020a003409e80a5246a0fc438281b702563bfc0d28b0283730bcc3a94125801a04942ef8dfb200104b6096800d1e2e04143918efb020a04b400681b90192) (q (ReplayFast.packedGroup 6 0x33da1aec5b7042f16f42df83191c86287c422809d042d0d6e1f583b108890ce619c87a6857b09dc692417d82fa0af40da435983e627d21a8c67b020e44da1a7c3191bdd0cfe3e484a086730a544f943358eb20cca128c41f04a24bf4174827a866716fc08392fd0b7a105a197c67725350c9638d86b104aa048a116cdf304590c862d58a328423103c38d8321111a0e6435b82510422384a190c39904aa195c546925086330c6c18692b701a10b9648588dd1bce3a5a15ac5ed0fb50a7e3b28320853b0ec41a842898eb62ca2142c44b140907ee0e781fa84df129c677426b903637e439c826e849f1a2c754422fa2d61222113c33b1cda0f6210eca8d24a20e1210bc98f1b9d08461cc86ed0dea103c1c38e1e83bf049c4ed415f8d4a3e5a09bc3f322d904ce16b910281971c6c06584211c3d04be8a78106824717b42ac411f91024aaa087d07101a1041e35b86b501a104163ad84111e3501b690286f30751005e036833522ca043c37f80170b4a041411383bb1bb2348a082c6ff021e01b419a80170b4a0414691824f12ed0416036916504e230ba00bc10f0e2e01b419a83e122ca1bfc0828395026e3ba40838f69002e259c20d821d077616d2083c6ff00da043c38b8335020a45941ca86f9025e080c2a08d711e9a047c03681070191047e0368335021e1bfc2018407204d041e37f806d066a043c38b8d7100663ba41f091650eb238ac08f8407020d047e036833507c2043c38b87591c56459477490270806041e1088dcc820b085c036c10f0c8a04142e1810700da300a083c5bb020b043c3228105066624dc0af81050666043c12a855a820b043c38b826b02be1bfc1f79083185e00cc01880210a7a041c11381050245041e0af822f08fe01b4011810f02be08bc08f8c270266307c2ef81df020d0416358867d020909ae0368c03045f08bc47d810f045e1c7c199815f04aa14ea117c5b7021e1d6417282ad0046190c0368318845b1ac41fd8d3705120cfa0afcdf1004601b40af8393075636240878641183e0ab4613829f0bbe077e5918bef16ca2e8c386832482bf0e4c6c483ef00da008c37f914107fa1a242db831882671904087c6ff021e0eb409988ff07de420c617815f066a0ad41be83a682bf043c1d6813307de057c2b983330e26407412e85690715057e08783ad004604cc47f83ef210630bc01080310e26193432586ff203a1d5403f85c30b324a7c8a385cd24820bac05d901b0102077c7614133821e0eb40998731204e087419a837d07c2459437f8eaf0eaa1c3c44a815f207a042c1978d8d1ae21aec108cbc5035613a20afc10f02661d541f082108267043c1d683ef02660ccc38a88fb106e15cc097839082670fbc08783ad0c9640743aa923f00fe4a7c0af8133026e04bc2cf85d11dfe41240db808103bf13940f2415f8046043c32686ff07de1d548a383ad203a0d741ac8273067209ac2cf8e0b14c605840c5415d88f23c120a2cbc509d5043e08783e10dfe465c327810f045e409c1f08f07028a367c0644145821e08bc81383e122ca051419a829d0bce11d413285951bb1043e087806d0b7639ba087c1df045a1bfc0ae833307de429c47d81df1d8a0e4c12e810e82bb01b40ef8d8900460574099815f050a0a7c18c85b718462fbc5b28ba31646177438583258d9a14c4195911686332e6460b8b5b163229ec8d28c1482bf01b40ef8d8907de3c1c6148c2317de2d945918c2702be2f4a0aec06d1b12077c01183ef257205140ae835906ba0c9419c820504d60a14611831917dd0a165d5834f255e0dba0aec271004601b46c481df07de0eac14f828506b60ce413c815c828b08bc342814506b50a161f78af507de0ce4135ceff0369077e1f786ff07fa077c1f79083044e0294135881e83bf0fbc37f83fd2106451c036828503be04dc09786330752300a1e6c5cf1d75077e1f78af507de3b5c0ef43a98e8e0dca1a4c6810eae1a948d08eab06910e9e2f980c88723097474a425fa332097a1b7cc31186630b4733836f18610d3e5958c3116da2304545434d8ce619b435b927e84af17346be41b984ae15d40dc433f8b7e108a19bd00520fa1d4a183c5a71cf234e2175c4231c3d05760ae8e6b1f1d0a7e4f18a2d1376275c4f891a5145509be330834c80db1bfc036802304de003433e83ed2282089c8cd80a5103e0bac135c28d037604dc6ec82b9099a09ac7a6406d80da1904036822f053e0e4c891429f80da008c006829d07220a7c26d874712110a7e036822f060e008c006914f053a11d423b8bcb07de0d6c6ec81e7044a099439186ff0cf2450473c85a7072209e413a85e7075217e43a3866d09aa0a7c19f83cd1eea3d646c5833711e23dc219fcfb91b723ed41d38f7d1c6e0b7a14fce4d1c7234747258e47242a38ba101c4590f1901b66c4806c82b316fc356410f8e3617f4826833e820b0d3c04786331caa00d2036c20302b2041403683e111d901b6087820300da0564199810500464704102829f0e4601b42dd8e78853f1c8c14f89ff11ba25544ce844d14110e1e38d841f04a20e1a101c159020a080c813871b0832097445f4203820a0a12087c8fb02b101b60ac8333020a1bfc47d88372382080c38f82551b0e043c1c385ed00da1f6a101c159066604148e0821d07de23ec37f820322ca3ae438d88ed1c1e) (ReplayFast.packedGroup 6 0x2f5c38187271156203c08c91f1032a085400b8ab517b60e9c5a283290e06419408e83ad160206d40d98737013a2f4410a8017156a0e9c5a2832917b625942dd85b706661fb40308bd88233085400b8ab517b6375c4fe8a6100fe259413f8bd917a216ec08c43b99dc61dfa1d6c3a7168a085400b83ab16fe2ad45ed8707216e20fc393811d115622d44078827246a366453043a7875601fc10a8bdb12ca0eb41d3800d00da2f1a1d3c3e51e0e10647078e0d1cd206841d483a7052a0a2c06443ad87ca01fc37e8215002e2ad45ed8205216e2c0438d8e0d06762f448a087590cf21a1c71591ee875701fc1a6c6fd0eb60d321d4c47701ee39f21d3c685132e39943d3439d873a37b21cbcbb50b6e2eca1cac5f900fd09661078259219d08d62de85bf12d20342111c235044600d2126c24d00e90e46084845907910e1e8918ef6814713ac27380a308f10e166c7858686fb15bc45e41f383e6005c11c437780da133c7a682e486c70fac1adc76723fd0d6627988b8868b0f441a2435787a249521a8c03f00ee3a2406e8f24843b1c6c10e434d87d643ea188c31115550cde4998c86805f228c31d401d805e007411c432f8d0e03dc0e843258d0e17ac111860c8647029434480371df24d541bc8362861f09cc30641198b6e1d6470a86850e361bf419985e7039a02742938d0520da2f0410186f90232229a174c5e110f50b9634285e701ee133c1a642d787e63a9a164c53702bb1bf42f3815c857b179c05b409984aa0c9468187350e72143404c42b58d160abe2f38372855b2e3c17f8a70853b11d423b8bc0851b0f8c707426b88d23aea12dc5bd0135027e04f80f4823f1a3408f41a7867610141ef81a684af1cd439e84448133095438d83251a061ac433e9025013209aa108c4cd1e9905f60e6817c804f3aec0138e41207d076681283cf09d9057626781d882b30cec20c8f5082471d9c2dd888d081e39cc2df8e7102b2084406840cf8a561a0404e8896805b1084755401b803600b40ae401980320294091801f001a0c5425c86a68033048c00c85290a46149400f800d0eae033c1f28e7f06ee1bac20e40cf82460064292801f001a0d4c00b80ce80330064091801f001a1d8c19785bf0b7a0c3c1a4414380a611e200cc143002e0e1400f87230286048c00685a70031076e23c85cf1dad006633d8757065e1a940ed82b912f2190c13a8261093a00620a1c01f001a005c33d85f904b60f940e6825708f2028c0a1425ba1060e44091801f001a005c33d85f904ae11e40e682b9099a1b2427586e3013a1bac772825a84af007c006903f019d076e3ab832f0b96468412b414389d6133c067413181463422091c123026100de05283f1246a00dc0db41318262005c0a189af1bce26fa0ddc28d103d04c60dd81238246007c006822d026106ee00f8723002e050c1dc81db19c2003409181bb0cf610b4123c3e52281076e3918123028615820ddc5f90c9d05f6267867b1be9055619181cc8287007c0068123026219ec8c585bb055a206c15a83e50286133414a8391006904c62fc81548247005c098801f02fa003439185f907e2420c052864f1df219ec40d84c90e2e1ac46a182611c0a17340914131803e003433d87230bf238640be83f1014a193c35885f5057206ec0958131006905f62fc801f0e46003433d80cf099e206c327406d8cf60f940368d6f240d01b60d2806c819f29c46f38ac0803f005c00f40278cf6033c26480271d3d050e0d0812b0369009e33d84c90a0a139a00fc3eb0eb6009c3448961255a346c37580b3003e049634492ad07d61d6c68d89610dd602cc82280a5246a4a8c085812505d21102092ce590ea20dca059c75b08163ba46c0875280970b1c1ac8d42803f0fac3ad8689014a48d4951810b003e0c441ad403782163bda013c02708261d6c1ae83eb0bf200dc21983190096172c0598277048d02ce391859c80970494209831908660fac21287230166050c27284e302fa357401783870b9616841728fc31e123ce415e8f6704ee06fc83d804b03b637120bec7230356172c2d082e51d1e3f0c79c8ee7009209dc24d8dc48287102c20983eb03764a8c08585c710150496209831909e20c6c219840b254a1d6c1f584250e7e411468d8c9906a20cdc130827704da330c65b8c47194e021c16b803d1176321c0598163216a06fc648829d248502ce8a58142806f009c3ad835d07d617e4222835b016600dc04e84e509c6287c39185f90b961684286827906ad00de205867b20fa1a041f5875b06b611140be8413084a1c8c0dd92a31df2353c08590231dee04e440580370b8e01fc2d38e8d0b8638a424c82650c9e1c74164860f1f5e0b441578971072d02ce1ae87231cf2009c20592a50eb641141be83eb1a360d74222817d0e7e0e5404e8a1f0a060cdc391872b115602cc34581250c6a142c54040b3884a2104284850d0b4233dc4978c8f194233fc6698d0100d20704059439587d6109439181bb2546042c8118139006e169c7468c53191e126c650437d8816104c1be809d06a2287a1bec3eb06fa06ea174cd1b0ea6073c17483d318f5009e1f5875b004d0e4e6a78ef709dd007e77c8139003e07421c8c1311dad0e2e04e83cd1df90e1e46f8ef8870b1c8c8ea8de70b22270a1bed2a302163bdc75d880a86df04246ae426f84de))))) (q (q (q (ReplayFast.packedGroup 6 0x1f400f834d14f901f601283991bda0092013c0250ec2009c95b83b30d560fac53880478b8e2e32013c589004b009c023807d004a00645d18b230276300c1f8891a804b009c023807d004a2e8c0508c271806029434483f11cd2005c38d8b6515aa0a0c19483f3259e081440f81d1028607e419e8127224e2882050cc0300fa02940368ebb16ca11a4050886f002e170c4118ad517de08f41948d0a8143300c9a48823047900960138047014201f419d8025002e031c13e828f07e239a46008bff06e22ff46dd8322804b0cec8188689004a031c143828b051a3ba418a81a11d5604c46a140c787e2207c1ee8205034a363c5604025a06202947198231031a031c1108025103d06362918529082a0672050c027008e01f4050818c8373005c54e418d927a2d441f886a7002e2d8c54e8d8f040a350c17b818d1c0a067c8e3418d96a2170426384091a9602aa050c027008e01f400b80a11582363c102818c8143009c02380170d4e01f40508f010b92171c0dd81b9040a36545678823070a076e2e18ab88373171c2e48f01037106ee6c78205037338146a140a1804e011c03e8537014239ac0dc40a18a6e14bc0528ab915a61cac45588b110e21e040dd820501423a4c91a41bb8c0609ac1c2407d806e307c03e81db16ba06ec00b8acc83b700dc7348bfa837700dc5fd81b90b862fa20dccf23268d01f601b8c1f17362fec0068b1b00da2d7400b807d159906367918143901a1ff485d832907e2207c13e83c5032a471a09dcb6500fa032e00b8ad480fb0fd41414047804e2a145298a7104462934457872b1156203c03e802714e2088c5428a53019629f400b8a35149a0ca44578d31040a190453f872b1156203c4549347008e1a1437e871b0c92460409d860d08ee0a744b381e7043e086413e87cd077e0f143dc83f925fd04ee38185db0a8e1dea065ca85002e28d453880cb14fe208c54088af0e5622ac43892df0bf2082a065ca71044629341948d790e0617741a180c480fb29041f3800c804f19340dd82ab14a6191453f807d1482009c3aa80ca804f1c2c00b8a35044629341fa832902aa0f9c408880f10022024410905906da10ac08e8165027626cc1db864b0316050c01340cb8556032c3258a7c81970aac54081bb04461914326807d0e1e172417581bb0556088c526864d1506005c51a864500fa290438780bb2036170c91f85f900fe06e41948a7f1fb20814346870b0df6032c1db859f04f207d4234904b0b9e4d8419681db0a5e1b3a065c645037648fc1558a530c9a01f45208223149a0fd453f86fb01963eec2428a668197005c93082f504f607ec029904b08f101f653f8223149a005c51a832915060e843aa85c3203a192c2cf8a7d1fb20814065822302aa133c013846908f201f4128867b0146144c0c6868b1d3d032e1118a4d002e28d41948a7f15061d543258a7d1fb2081410985dd00fe0e8496185c3247e2a04065813f0d1a0fcc20f837f0502092c0ca83c110e62042125c5c70d7a03447858fcb1e76027403484831cee38fa115c1a30a7e4812111c06d019107ee7e881fb1f9506e612581b8826304c4063421d897e06da0fdc4a31f8904fe1d087150eaa1d4c322901d1d6a19ac09f85c31a1e08720ddc2ab14e106a66a186a9058d06462c1858d072d05462c09340828b059c1e540378dfa3c440fd81a9246a0fc48e3810b0376023405286fd006e088c23a84cb1e9a35c41ea8d3524a900de324923507e2471c08581bb011a350c01b8e7d132e054423a8277006a0a2c0c840379a860b8c1f891c7011a48d408581a90376029434382a10dfa06940cf92a70a6e16bc13b814504ea005c32580370b3a39ac0b18d3c83530fc48e3808d03f608ac6a182e30352067c10884c71c09084626980aa835319240fd83f1238e023491a810b0dda341c115815108ea00d41458d4304ee06ec0c8c80b035202e40668d35002e09d405582df006e175c0c841bb8422179c683914f044606ec01a421188ea084201bd23507e2471c08580a50d0e00dc1c98325034a0cba16fc52d01550096145829500490a0e91a811d101a1ff43ff90bb10421b1c8b641fb8456207a056d2fd0e6a1cdc056867103f606da11ecc230b6e304211dc0170c6907de2818e7a8283061c77b412b95522b4c17f8a34814f09dc18e830d076207dc141839b014e0ec418e830d063607dc11d81e5047a10d40ea83eb002e4adc0a089630316450c09590fb0862173c2728033036e0d1480b845883ef140c16f81f710f9029e1d8831b061a0c7405382df03ee406a16fc1d506661822053c0a705be0ec413b8d6a814f0b7c1d880a704ee36fc141d2b70505029e16f83b11bd2029c1d3c2771b8e185c1308d90814f0e9c0b1842520ba20d43e480a685070eb41d883eb0a1a0a0c0ea81d3087e064439a88c709cd05062b48140874f0b7c1d683b123750b7e1d88163084a0eec87a878f0f92029c0b183b1074e0eec87a878b0f2e46cc16f83cd0a220a0c0458e1c879b0ec479d42df82c60ec41d383bb21ea1e2c3cb91b305be3cd470e850d01160a0a16fc3b105be098478f4141a30a050211ec3b104790e9e1d883a6877703740708f36875b0ec4048850905060e9e0ea823c8667023406189f6823301fc08c83f11e0e2f4208cc21517b601fc1d68b01002e2ad41d38b450c82) (ReplayFast.packedGroup 6 0x29e004802715dd028e0048b1c814300243248b1b003219345914071804e2e7202dc027173d0026004805b0c96016c038807d8c8208f2038cc0300fa00941508223004e2e8c02d86491852460417f8071104a10a41f980a11126309a050c6490d0a1c6c1bb82c90456028414e88e5224e49441c74071980601f40138ba3004a221c3c083891bbe0ad4613405b804a016c05380711806307c12c807c80e3193437d87550d76183c0138025054202cc5cd8bfb16ba30742e182ff00e2081410683a1203a48fc961859f02c602b4409882508520fcc1fb83f911d604fc2e4867b039a133c08380a301a603c40798dad1f523eac27c88cb21d902b65ae8bfb004e2e6c01282a1110e1e041c48ff51836144c0be4071804a009c5cd82ff219e01c440187ff18361fbc3c088211fde0ac46ef842904fa024c34583f3015902ce37d87550d76009c012820f246221e440290cf166e16a45b140a7802e032c02d8acd008e009c01282a10c9a2b4c095807f1d4a18c202dc05b014e191406540a7802e2b3a02dc02500b6083c0538bfd047a1bec3aa80b10652433c247880308d21fbc0598eb7184102ce8a38ebb012606bc20688c2816300941508bfd04462d7a053c0250542029c05880c90446106435888eb180502c63228b64814f00941948eb70c8a300c4118c2680b7307c3228c188013016c0538643004a00246f386491831029e02d8025054202c411183530012379c00b80270e061c9c45587ff101e02cc5cd8b5d219e029c16b83b88167192402d40b1804a00246f3864917f5016e01280091bce016c393872b0e06381c2e180b317f5016e01280091bce009c15088ab0ffe203c05886510192031c07d805b166e09fc05b40fb804a0a8432880c90e462d8c19490cf101a09fc23183bf023a06540e380fb07e6171c2e181991a6616743de87d909020414802866b1ef1041697e87370369016e01282a10ca2032445887810012379c38d8dd500b609fc4cd864116bd031e013802505422fec60082ad1aca02ce3208bfc816322d441388b10f0222ac3f580250012379c38d8027054202c45c78bfb18022ffc37e9181055a16ac6ef8ff50bce10a439b868b0a260fcc92e82b91a0a09f419c8bc123f21be4049821c816322ac40780250012379c38d82a1044602c405b805b16c6307461280b322da1a148c0822b0b860b940ae88e507e60a742ab85c9224e056a05bc8b10f0222ac40787ff004e2cdc5d0880d23e245b40e380fb03321f04221840105c20b4c36240b1804a0a8411188b10f0222ac3ff8de7004e09f405980b1166e2e6c86782a30d8a1a2c1578b9e8167307415e8c24816309f404388b5104e22c43c088ab0ffe009417f85ab1bbe3fd415f84290c0e0b8407284f70386012c4cc8c572121002600b871b004a0a8456080470446002431a83530b862b4c55c872b0b56016c13e86068013005c01282a11582088c54e80470e3609fc0048ad300b6076c395405b915622c42d587eb0f021cd439b91f91fea024c28989ab036d002600b805b115622d4441800880b7005c39387030c862b3a004c815104e00941508ac104462a7413f804700b60fcc214842b077e0f0c17c81bf0dbe0cc432c865d09f60bf4004405b804a0a845608223153a09fc3c28f5b049e2b3a023caa9004f016c01380250542088c023834d002e02c408285c701664adc00f8b5d1636306c383832b04fe4aec2e38105101e0f142e48195021d02ce3ad83eb0b92103c446839b123a0344838809d1e52068c2d68efd00ce3bdc274405b804e00941508223008e0fac1a6875b016202cc37486ef0dee14dc29f9197016e007c207888d00b60bcc70f40b7804a2d7460d8c1d04fe0dc460c40b3808e009c0128545003e2d7458d822918360cac393827f1156203c44183c5032a16c425e865d0bc23062058c75b069a055433d84cf07164114804866d0ce62ef446440a7804a1c0c39388ab11063bd40128c1b1b2e18d2047c0171525011e02380cb07661514047875d02ae011c00b863515a62a4c19580a7011e009413f83bf1026221c0238e670c8a2b3a053c76107d60fcc21f408f808e009c01282a1044606e203ec0250542088c5b24047869a011c60f83b3004e0094150822316ba055c60d827f07d601f409b81f080fb0fac68a839d163601f440888011daa286203ec3b5014e095a023c3eb004e011c68a80250542088c5b2807d1bfa309a03ec07d004e0094150804702aa0e2c01383eb1a2a028404781ed06e502860f680b6811f009c04785c9020d01f61f58027008e345401282a104462d946fe83af184d011e012820f004e0a8402382230cf62d943f48c26809700941508262808f1cd401383eb07661aac9618046804f009415080171582009c33d86810d0a02c45ff8ad918022fec107804b1806191408f8bfc8097379c0124027802e2b0401280271806012c5fe86411bce2fea025c0171582009c60180251b2e0d345fd402787d63452012c017004e012c601802500fa0c445fd80a50d122b041f48d8e8097012c03e80251ada028400b839b111a06a4052868907d60c5c18591c71df2067c10884c71a310286012812500f9012e03e80250142049402540a1804a01f418880271806007c5fd404b80fa1a2401289610eb64ab437586e50b8e17240598d17009501f60138025150a)) (q (ReplayFast.packedGroup 6 0x3e1c0138e2d01423e0400084f30195000602d8f89000e364478f80471f0e00c4069800122ea4b6a000c0010aa602847c08f1f000e36440238f87016a32dc001803b007a39d47ab80af1f0612dc76585790ae20e42057c0010aa63c7c0038d9100b63e2401880d30aee3b2c0e087f88003016c7c480071b22009c7168f1f02ea011c7c380eb1ef6018c01880d3015e3e0c27a80b11f160b5436090c30a3e212c000803b10da39d40df81ab1e0502c602d8f89000e364478f8175006243dc0138e2d00b63e240038d911e3e05d40758f7b01a61e3c3e4875102363dfa057c0a11f0202f48ef40a180b63e240038d91004e38b478f8175008e3e1c0758f7b00620d443c787930f9221548618f8b016202bc12284270141009e0138f1e81f713cc7c24027800e364401c805b1f1200c496d878b0f2e009a003c0e91c5a011c7c380fb1f02001c7c1805b1f123c7c0778f7b0062034c4a5879b0f3e1f2442a8519218602bc7c588cd02da094c2bb8eca81f7001c7c180bd196e11541be8498800f011c7c384f51e3e03a4716805b1f1200c405c8a13109e213485687970e5a39d405980070912154c2aa8ecb02f6257a059c0e9004e38b202dc0b31f0603ec7168107008e3e1c0778f7b0062047c7c590c3109a1e5c02d411f80d2011c7c384f501423c7c0778f7b0106198c3ca805a821f0e5423940a381463e2a083c0fb1c5a364401880d30f5600e485440259c5a36440238f8709ea00c40698025109e146207dc03101d2364478f804b21ee011c7c380b31f0613d401880d30f121e4c42a80fb0a3504162a98569096e3b2a07dc0b31e3e03ac7bd80471f0e3e0c27a806900621b047c580c70141032e26d8f84818f0fcc21386630876250a037c06f1efe02de3a88f8a80973c7c0258d90816702f465b856505ba48fa012c03900e600c40238f87017202d465b90ad21821ecc96d81630af605c40128f891cea04244af85530e42158c3e88dd11f02111c1e48386816300c40238f8701a61462018c0471f0e00c47c484b51b2203bc7bd84a91f0612bc7c080a91f160b5427b8f1f01d238b404186c101a64724765806503821de2018c0b125ba3e2c0238f8709ee02c406980bd0172231c1c685651f023e1424c84b1011200c46c880ef01d24c3c78f8f7b1c5a3b2c02d82d500ca07043be40b1808e3e1c06983611f0603bc074806909ea3dec7168f1f0106016c3cb80a31f160b54056d0e5014f06fc0e08f031d96060c27f40a381de3dec03480471f0e13d478f80e91c5a020c02d87950cc602863a88f7e80b743541398f56808f03b40788e2d1b22016c023408f896612b47c0807181523e0a02dc0f100af364478f80b902c605d42bd81711f1239d42b4895e8097058c2bd81710ad23b6c73a4047a33e1e2c3cb80f11b2203b47168039004f034c04b40259e3e36442bd8171229239d2004c025008e0024326801715a50026004835f004e015c00680ca804b011c004835f004e015c006802501423092012c05b00e2012c023802500ae00241af8027001a230440888011aea023c60e405b80e20024025832b004e015c012805b1d6e2e6a050c64d184d023e3268c1e80e31924023800906be009c02b800d0c9630a2025c047004a0a8402b80c900120d7c013800d16c62d94025864716b9012e00480250542015c064804716c61a041af8027001a2d9468f83ef153a0c9c75b804a808f009415080570192011c0dc8025004e0a8402b80c9008e00241af800d16ca192c0048327004a0a8402b80c9008e012c75b8b5c808f00241af802700ae0034012832b008e023c02d8ba304fe01c41df83f311d61a2c0508b9b0d6635d2050c02700120d7c02b800d011e192c5d14071804a015c047805b04fe009c004835f001a2e8c0238811102620044438d751cce2e6c31f8070811f011c012805700120d7c013800d05fe0fd484b8d5704fe306c3258c26808f023c00b8046811f002402b802505fe425c13f823a80af028432580a300ae170c01282a104460d4c0048e6b014e30a40478b64814f028c0508057004a0a8411184cf22ee09f4157868b06a60024383905107b62d8a051c0a100ae0094150867b0446133c157868b004e0d4c2e1800906be2e843258ba31cd6394445887810d86144c27585c9013a04ba050c057104619ec004835f004e009405080a30656023c0388b9b003244345d180470eaa4a7a051c05710460094150822306a619ec004835f01622d7400c8b650eaa02cc94f8a9c81430094150805704460d4c33d800906be009c5b18ba1183a0f9c00c8811185220043aa8d75253e2b4a02bc67b00120d7c0138025171e015c5a883f501422fec00c8c030eaa4a7c5608d570c9a3002050c009004e2e3c02b8b5107ea009415080a102be3e5c600868b055a0a4421440a180ae2d440138b8f0012009413e80a080af009c004835f12ba300c00c8bfb0146015c7cb40a3804e009415083e500120d7c4ae8c0300322fec70d8c01055a1c1c345866680af0a5470a85e7229e1bf41f282b900ae0ce401a923b0e8a2ec40da405780ae0ea2050d09705fe1924600408f85fe0fd43c383e6801300240478025014e00240508b2105fe2c3c01380ad1646003400c84cf16362424320868b121a028a056c0ad0c8a028a056c009161e0094150822315c20ca4886864b1635) (ReplayFast.packedGroup 6 0x60c05740b38c86488a018cd911eae002c018401388ae488c0098d9100a617fa009c38d1f1212d400940b1800639d400580af9d9607041e340a3800639d479f90cd0f5d028626c80a11c5a1e643cd87b10f9202bc0518f02815f002c15940a3800639d40e785ad029a154c2b48f3f1d9501ee0018e7500f63e22050c0031cea1364046c72d1c5901ee2a684d51f0101c62a68f8080df038c89540578016434c2138e2d03c6136c05187c280ab012c22a9170809f002c0e9806f1d95012e7c080030a9e39d2022ce8921fe0d62009c4d51f0d000e02280090baa002c0098f81008a3e1c0018e2d1e3e06ac78181bf01ca07743e390c11d12364400087ba808b000c71681b1001232dc0bc4013800638b427080031c5a3c7c0d58f03037e002c7c380e503ba1f1c8608045002636441b090f680273e1c0228f8309ea3c7c00580e50002015c7c484a9002501160018e2d00aa115474880278c8244e2012c4db01f61462001c009012601147c080031b223c7c0138f03011a042c0258f87009e00941b084b50e6a11547c485cf044a3bdc2cb83ce8097009c78181ad008a3e040048cb709be4052013cf1f0006364401c80d5001645f415940258bb2231c1b040039e3e000c7c38009008a3e04038800100ae3e24049800b0bb21cdc0db804b1f0612a427a80138026001c7654013838212842aa80130f85000e0228f8100e2002c0138ecb1e3e12843e387b100063e0c22a804b008e0092001c0451f02009c765800b00e23c7c25087c50f2e1f1c3d881c10002015c7c485550296000c04b4045808a01c606b8f1e808b01140388eca808b01147c4810902fe43a2022c0711d9601140038d90808b011400584b300b501c6022926700161f24037c4a11e3d016e3d980d52151004e41787ad0912004c0a5404f81ca002c01c91aa800f0424027817b000d015e0c381028097017489c84550d0a06ac3209160808f154c8b8403188e23dea013c17b20e900960808f0280173c7c0128ecb02c6059473a800b1b22013c0008080804b002c6c881630002009473a81731f12402c8744025801636440b18109002e408a005c07302ea012c7c44007802e04e2000c00b1f02011c7c380011b22015c4a2809d1c5900060058f810002001c78f80510062011c7c380d301de03a47bd8e2d12961e6c3cf87c910aa430c7c587511efe109c0f0400b8002001c78f80510062011c7c380d30016364407780e91ef638b404180251f12231c7c1806909ea016c73a81b3008201c404a8795018e21b47bf82d5016d0096012800b1b2200040038f1f00a2011c7c388cd0f962154037802708aa284c7c1406f808e3e1c0128f1f0002001c02888cd0f8a1e5c00580b31b2101460e181c11efe1dc4765402781d238b400086f10dee02d465b804300823d5c73a810d00a1009678f800700021bd437880b9196e058c0b689591d95002e78f8007008e3e1c05e80a11d96002c7c4802523be3e0a012c555096d002e78f80a11d960704039805700c600040238f8701a6231c7c184f5004a03ac7bd80272182223c7bb81ff00de02240428f851e06045c005406f80e63c7c4638f83004a03ac7bd806301423b2c0e080471f0e13d402b8027218201bc0398f1f118e3e0c01280eb1ef6011c7c384f500ae018c331878900f50286039805700c63c7c00380010062011c7c380d301721dc4089925102c23dfc19e80a11cea064c01d88c700ee3e0c3c484f5004a03ac0058f7b01473e1404486628143000400381130ee23dfc9288f1f02fe3e240e18047132a3e1a038c0010dea1bc437b80bb196e0a8415280a2800f011c7c38553000e3e0403880af1b223a243c4878f105e1eb43e487d11f0615942bb8f891d9602847bf81c912d63c7a057c071000e3e0406980e9015e38b478f8f830aee3b2c058833f0f3502c6023894b1f0d01c60388f1f015e3e0c2b285771f1205b476540af800e3e040748e2d008a011c7c385530fa220c43cb80b280e3154c0038f81008e3e1c6c880711f0600fc10440718aca15dc0b74007808e3e1c00384f709ea01c47c540a397ba3dda03dcd91004f00c487b40078aa600040238f870172001c0578f890aca15a47c18ecb00f6028c6c8896f2056009a051c07b1f0600c406980ef1ef63c7c0e0800f05aa028a03dc001009601ec78f40af800e02c46c880af02ea3c7a058c57f00021bc437b8031008e3e1c0778f7b016215f422a8e910c1e1d443508f8a816303a471680ef1ef6014c2a980010de21bdc01880471f0e02d465b8381022615dc4c48f8302f639d40208f151f0a115c5e6805103fe118416085d514b902be00385530002011c7c380b91b223c7c0578ecb0702044c2bb8f8312de1f2446681bf1e064c041ab40af9e3e00c4050902b0f1e43da050c553000204044a98f02804f040492c8f02800f3c7c7bf8553000200c406981c3000e364407780531ef610ec16980271f1215942b48f831d96003c03dc1651cea016e00b810d0281009e0038d9101de3dec21382d30386009c71680830aa6000401880471f0e02e405a805b02c605cc0b68e751d9615dc8a48f83178201a4223822e80b7020c4a08302800f070c0138e2d0062011c7c38039000e3e2496d878f0f9225aa013c0471f0e03a40758d911ef63c7c21381c3000e01ec7c440078aca04147c14001808e))) (q (q (ReplayFast.packedGroup 6 0x15c7c080451efe0b840e180311f12003c7c28089004e364403184ad21623e0c0b491c91d95009e0128e2d000639d406b80571f0201147bf82e1038600c40078f85011200040298081031e47247c1806921ca1e5c13980270589009602b8f8100623e2401280771b2201440354077896a01aa012c0451efe0b840e180311f12003c7c28089000639d40128d9100c600ec06e805fa0e64b6a012c0571f0201147bf82e10062000c02f8f8300d20094035c4e11f0d00960078f8501120394012909e80bf47240c04057806202ba02acf7f00623e24001804d04ee36dc7bd843b0aee45e4213864504d1012e071805a808b00c47c480031cea01c4022804b1b2207540008503167e3ddc13982771eae3dec05b81eb001e3e140018e750caa1e742708e2c8097075400080450a062cfc7bb80311f12003c7c28089000639d400580dd009612b40478f831f1611f48e482db0aa6395c765404b81ba000c73a803b03aa00040228503167e3ddc0188f8925b61e2c3cb84e11c5a02548ac82a704da3dea022c0311f12003c7c280031cea002c7c3801301ca38b40258d910076011425a92db1f021e4c012c8550049012e13b8031002638b47c380e51f1201440258f830002022c4b18f8b001e3e147bd86c100d60464856864d0536154c96c8e6a8097000404589631f1607540078f850a1a012c0688b3f059a0b9c7bb8f7b21861b04429828510d63e0434e8455230501467c48003095e12a40268f811f0600d68e4818e8063003c7c28089000639d400580551f0601a427c803500623e1c009836101ca128c71680a71f02013413b827303063dec7ab8ecb01f201447bf84bb1f160b5436088d9090a3d22028c0e500ad012e00780010976075459f92d2809322dc33187f2806300d40078f8500aa3e0c22784f900d202240018e75000232dc28185d10a5a1afc01892d5014e1b543658f7b1f16038c16a90e50f52210c3cb87fb09821cb432892d31c5a459c15d88b7019241f47bf40318a061744000852d001e3e1402a8f83089e13e40018e7509c238b4396879510521304018804b020500c60078cb70daa1b2c8b3803125a6017c30582b703e500d60018e750016012404b8d910076037403b878b0f2e00d4270808c806b002c0018e75012e364401d80dd00ee1e4c42a87890f721eb40078f8500aa3e0c27c806901123e1c0098e2d006a3b2c07c81c1029221b405081cf03aa3c0c7bf83ff032d00d602480131c5a01640458f8701220e5c02a8f83001e3e1427c844f0016000c73a80971b2200ec06e80770f1220bc24587090f262154034857f0112000465b81d3014206fc02881c31e063dfc088924312c60e0c7c584590c2200d40f3876901fa03fc44f85348143022c0078f8509f2113c417848b00d20224000886d059a03442888f8b0d2a146a04bc097002638b47c380e50092029c048800f1f0a01547c184f900d202240508f03039e02ac2888f8b00b60b543d040ab811603940078f85089e13e403480890002034416687a281430004081818309ca06547c38073001e3e1422784f900d2022400180ab036a0f940568f8b014225d416682db04023dda056c0031cea3b2c07c8001196e12ec7bf87751eee1d3417788c9052e41bc2e48ece8143003c7c2806901123e2c1d3889b1ef5025e00080490206060c27080b11c5901260078f8500aa3e0c22784f91f02028424580b9015a012406e80e31ef618541d34049815a140c0078f8500aa3e0c27c844f01223e0404b87c50f5e1e2c0018e75009201a4044800b000201dc6c880a721ca0b340638ecb01f20524065808b03ee43ac7bf40cb800202b4281800f01724b12063c1d30306487a056c00f1f0a01547c184f9089e3e0404b884d0f16028424580690112002c7c3835101ca3f5c6c880ad0d7e183c0018e750092003c7c282cd0d2a3e2c28886bd0ca201fc2fc882c81733e040078f8500aa3e0c27c80031cea002c2e88f8701ca011428c8d91109a21443cb87c90e5a38b4026818309423b2a050c00f1f0a01547c1844f1062025e41580031cea0124087409180aa3e0c0078f85000639d42a98569053602e476540558aca015203dc5650b39003e0078e2d1e3e004c050807a801f003c7c1838d00f5003e0018f1f001e3c0c0df80850a1213647c380970122002c0009355036a0f9406382cd01a207547bf82e105b23e2c3349004818f13d403480e52121003e28484d91f0e025c7c084a309ea3c7c07284dd00f602440058001196e073c06882cd035e1cfc2e982410aa615a476581c1001d02e68168f3e812f136c04b8e2c816b3e04057c0031cea15347c4407b9f1201ec71684db1f02000c2a68e7480f701ec009409789aa004a02dc2771ef5009e7ab82a9004e3dea025c1830161009e0018e750082002c13b8d291b21004e0258f87000639d4020800b015e3e2405a8013004e016c6c84027809602d40298097004e488a04bcf871f0613d402580af1f1202d400980db000639d402080970f3e215428c40138952004c7c140b5815e3e240258f8701b6000c73a804100163e1404b879f10aa02d46c880b909523e0c80f827701523dec3608f8a8173000c73a80411f0e3e1406d80970f3e21542798518816b12d402d40af9f0e036c0018e750082002c057916f1b2102be02580031cea002c00081031e3e) (ReplayFast.packedGroup 6 0x2a9c3aa86fb091e1b8c59a4025812e017c2bf80030df611bc012809b0dbe1b842fd887710ba154400480a10652049c0ef81a71399028600b891702462a4204bc01701360c9c19580968137000c00b80250136028400486450b762b146938ab68143017c2bf80030142180204dc003141a16ec322809a8143000c1078a710c8a16ec53a8d2714c9026e5008d271421025e1eb8a9a8007000c03f8649023102565648a791bce3022001c003006e01fa048cd7302ed02361f187590e3610640ac822725fa16f43354087817602f404d4003842a2f241d5800314b62ddc17f807f01221a2c04387270efe0fcc5df808d0eb200342d586791b5d021e381808681230bfc0a78666811b1c6c3a98759177d022600482491bfd000e52d8b77167a020c10a8bc900fe0bfc4ab8003010f19045e14003803e0ca438190650efe199c7af854b07f20fdc34980031a89021686790b715bd020e00b8aae8103007c17f8ff5057e0bec36980e50a2a07ba03bc54b18ed01b6399873b0882454202ac6250c9d00ae87783551da1009e86b8890804b017c2cd80088047009c50b401f8046007c45587270e06260c32080250046007c45587270e0a005c046896d1bce2442012c023003e22ac3938705004a23dc2dd8900804b008c00f88ab004a1c9c3818983010205640468098804b007c45580231a82021200fc01f0102020c0438027002e01dc14780a5058e09d4718401f803e02243f58083010e00944618054804b00ac47e880f0102232c03688f2803f203c0118017004a020c00f87eb010e47e43248027130d0226013897e8103020404491ed110a22b40484089804e2612040c081012a260c04888ab11061fac011801f0106021c04491f906e200dc48240898c92022404389a90bc21972040c095130602444558883101e005c011801f084a00340448087133e02041b885e108322684753865e812b0244455880f0046007c212800d002e19044cf80810832220c32d868b1a6e0022048c00900462274395401f8046007c047c72b032202362dd8008810b009c491408191ae246203bc80f122a232c49d401f80ee021400f402591de232c479802511f9007e00f8055802e020200fc023003e22ac40788cb004e25fc02a893a810b151403b4081804e245202ac3df06b60022015c01711dd008e04680090df61d7c7888023002e02542dd805501021d7c37d808500561b8c2db897e810b01540408d490ebe0214048808e810b1d7c57c80a1010a232c408881310ca1fbc04380830d0218dc4c1809702a2251c8fc8972812f020c043894323f20462042c089010624d449c858109ae138c72440818106021c1f28081038a028404b893512721604042863f127e11bc76340978106021c4658811102621943f788c3012e251c4a7894302a218fc4c140978106021c46588130fde47e404180871196204c3f788c3012d02862db88fc810b0f9449a8939010a020c4c1923f090a391c0d78f0e812f193432589a080ab166c02a808187ca020404ac5b7122902060478127010216dc49d408f8106021c46a88d111a6232c40987ef118647e4471864911d101562cd875f0df635244528055012223448ff9147011d0246093808111e647fc048408f811e02460418087024e34bc040893e80ab166c3af86fb23fe451c371843912fd008e0048767011a1bec02f859b0046025402a88ef11a2049c04088f30dc6024204ac0230df602544528ecc812b017c2cd8767012a0fac6a4867b23fe023e473808f11c502561508083010e049c69781270102024602f80230b360fac6a48363127e25fc33d8438811f020c0438888811b00242db898a8103480c4654077929216dc4a640718b4e39e4670406f8d024342035cc770e7d017e1d9805e80cb11e402c8d3e80bf1a6c004405b8d5a03443a982e70dad015e01982b91c75015637d8f10804b01b4012405182c60c1a027c1e90485012e3868146808f20ec2a840458e1e3692020ca170b1e2f2201ac17f21c500c62928008805b2b24013c5b70011009634286fd006e088c766800d0676215c30940218a4e41b2009c7590011003e35787570d021b5c01692fc801700cc01082388007039480c40019e3e003c7c280031cea00c47c4800b09f213ec7c18f8b0002004c6c8803b25b61e243d680571f02472422a8ecb008e3cfa009c031001e3e1400584f91f0613cc7c38003002602d2000cf89000600040478d9104a611442bb8021031e0202009c03520e9002e0188f89004a3e2c005808f1b22009c7c3801300a238b2013c0251f1600c47c4800b011e364402580451efe070c0078f850112000c00080271f0241d40c781d3239223247c18f7705b201a43d487fb04e609dc7ab86d11ef5009e0128f8b00623e24005808f1b2201142528f8300aa094c71685530aee028c765400b804a3e2c0228f7f038600c47c4800f1f0a02240018e750002002c6c8803b01ba4b6c02f878f05b21f2402788c8801701147bf804b004e002c169805a804f00c40348f8300ca3b2c7c480031cea4724038400b808a3dfc0e1800f1f0a02240059090804b01147bf81c300623e240078f850112000c73a800b0d160b8402b8f81004a38b402080d70026009c02f8d9120ea063c8e48f8300d2113c4ba91e1074e1f0c0378f7a80bf018c02f4027800639d40128e2d01ae)) (q (ReplayFast.packedGroup 6 0x1160418c86805f098413b8045061a020401680870186033424b802f04ea0182043c045063202fc13b804506360c3439d873304da09d46538c47087e32648d8833680cf152c63840458102190c0408733008a030411f826100ce03cc01791c51e35019e13a8cdf00ce058c040802d04ee098413a826d00e3183c6238001194e038425590f319b61e243128847261a338a033c2750df616ec038404586120c4c090826d008900be37386e500ce00ba040c081010b1bf437d864e8107311c0b58c98810309dc03f4007800e15ac03b407f84ea1ce462386d519be00b425884ab19b2336c91191cd09d50186623804b99be12ac66d40458e761ce409a80c0805b01fc3258019001216dc5e440198012006402580450e4600b2025c0190eb2231402280d70e4603ac116864e805b00b400c8045009616ec046404b808a1d6400c88c50e460fc484185b70b7e021c11a864e805b0e7c1f890830b7e1d6446285b70c9e20cc6b4825a803316dc06b803700c2092401687270102020c0258085003229ca042c0d70b6e092439387591bce16ac5c840838eb216dc00b808281031d642db8aed0b5628fa025c5b700061634075808101ae092439388ab0ffe02142fc88b5104e22a4403880f0ca220fc09480891496012c5284089810222a443085b700061d642d585bb085a03a2016c04500c2035c00b85b7000609240758651005a2c5c04a8b9714f242dc6bf85f90102163410688ab115222d45ac880f100e209c02540818dfa19e41234061806e01841f28759067610643a9868b1c1e16ec04788a910c222c43c085b701021b0c28985d90afe02240018a650a62417c0648a748113022403083e5008a1d642db80371bce47fc048408180c20f9402287590b6e005c8ff809480c3023c45587ff008a16dc0408089013202745ac8c13101a0ca42a3864100c2303a04ec0810132022404788ab0ffe16dc06b809d101a0ca4062800314ee16342a38e830c8229d2062c8ab11061d642db80370b562e541c48340813b1d642db8037149616ac59a409981021c8c010c6850dfa16fc2db80370bce453c19a8527013a00842dd85d5053a168c0718202810301143ac85b7006e02240408091811e035c00b8b91012a16ac5394089811e01143ac85b701ae00dc00b802d01070c845534081811e22ac3ff85b70a16292c406854f011203142dd8a77013229d2022c037010216f407591a1008902067aa86af0b7e16f406880478d5e16fc2db8349019d011633d87590d4a149403785bf063e016a01bc045001200dc2db80170e1e2b2a01bc009008a16dc38d8017006e006456140378e021c5c38c8009032201143248729116a209c454886111621e042db871b002e035c0168037156e2a445628913154e020c51984850faa0202022c0e50ca200243ac85b70e361c5c38c87010dca011406b80470bf2192406585670322024439288ab116222a445a880f0f02201c43088270006036c06e80e9972605445c040dd81ba2c4c51f8adf1242375c04040dd864e370446d88670252012c5aa80811495036e53c8b59162e36645cb40918e4a22ac3ff8090819700dc023c009008a16dc38d871900322f7c022871b001216dc00c8b11008a160c372871b0012039438085b70eb200640238453116a209c45488071156203c3288d5f0196159c5a9804ba0a23664099836a808f035c1804045801203a4072870f0e3216dc6d8871b0e2e1bb41bd804b004616140228127008e03dc234855110be201476a8b18808f0814023846901b609c409e800280971d3400480e901ca19e42db871b0e321bb4484804b09aa183406d82710b7e05341d2404b801216dc38c870f17ce03a407286ed24ba09f400480370cf2192438785b70e36012c760829305da37bc58c8c1714f62e648ce8b5a8097058c07280e912121324376925d04fa002401b914f0c921c3c2db8717047a1c6c2df80d10e9e034c06e804b02a2000a025c86310d21fac41381fd1632305c53d8b99064e3fbc02582bf23f208348bf40e981ca00243ac86ed202e1a9433b866d0a4a132439785bf0691039638787190e2e1c6c00485b701d636c407480ef047a0394380807f181611bc8428327163103be07585b7002e2b2a075c0d7001903a600486490b6e1c3c60b80090b6e1c3c00b8acb001216dc387871b163200242db870f0e322f9c004870f0e2e08f42db80e90d1a3052074c3270e1e1c5c11e80090b6e1c646d887010006305424282e881cb17742f08c3081c7229c92a8adc816303e405840dd8eb6176402285bd069d036e33c830e81af0d7400440659b4e019206ac75b0ea60a7c5f040cb8252236a007c6d50d96003a064c2551af63af440e40498dce1bf4897401f803e0122063c01f120502f600f8db48173007c0cd40b7803e198a05ac01f26a102c600f88d8815f007c85840ad803e41fa055c01f20ed029e00f88ba80ef01dc67040a38c9a0092050c5d10011026e0338d62812f192c507405f804a192c60440258006005c0128ac9001216ec1558be514f2160410786010d462852012c0250556005c02f8a3305fe005c001846f1d4a4d243228ac480bf000c237805f012e21dc43c885d100a026c4d8858f024e268c2a8409b8d46002204bc00308de4d243228a7480bf360c00140258556000c00b8025154e2944237820f002e) (q (ReplayFast.packedGroup 6 0x1b94375873b0e661bec00c80d5001e1d4c20e83bd0c8632fc30b823c806b3a1c137402b85520512013cceb19da12ac625401185a200d4620400b805244b40738c44800b00b40088027001600a437e86e50df600146288c4101ce0b440158c4b007609ec61f864f03d2183c86c82330fbe420461b8839239a136c6268049189e13d4254844f0922314c2a985a30ea2061462480b9187500ee0028f3c8057001479e800b000a31442518c4d0dfa1bec327862518aa13dc30784af18a600440738027188200a413d8c3f008600fc05a40058022009c00580290dfa1bec8968005197a00ac67690f9094e33fc67a864f0c1e337c13880431962323486e88470f1243cc0b58c9e8057002c002802b19ea12b467f803b04e2337a01dc6fd0df6002c327860f005633d40138cbd005244b40088cb121ba08cc3ef884718d620e43c484db21e633ec0b1844f09f2168c2a9849080571bf40058027197a004439c8455239a369c8b08c6b1962183c11940058022009c25884ab000a32e465d91cd103202a462f8ca319820b549314005895612c4002827119b2206466d4005802212d4258800b0dfa1bec3278005007232ac4638cb2800b183c25584b5096200a489686fb21ba1f5c42387970f1243cc0b18005043633bc2b285a2800b058c37e86fb0dfe119486a800518fa33dc0b385a30ad2322a002c1630dfe1bf42328739239a07640028c6d0ad6059c62c4011804e002c01486fd0df633446228cb5225a00443c48847005a12c42558ccd199e2064054864f194a43c4820401180521bf400890a10f5601e487a8ca518c200ec0b18c751992029401540118052004466686fd0e7212d42558cd3199e11548e685cf03b231d4126856b02ce321201fcc3b038230f201ec26519bd009e0428035001618ac1328026807344fc6584027809600b200ac669085d002e013800b00521bf437d802d0142193c3078039188a314c61f803d1896129462686250c56315462090dd04661f5c61b8843011603b426c8c4f002a310c17681f6807b30fc0148c450dfa1ce4270801b186e002486a85210a4e1e640ea87d901a243741788c4080731bf437d800b0142193c307802d007200f465984b31956269c02e8066807b1bf437d800b014200a4327860f007218ac3128027007a00fc4d391cd00ba152c0228c74807f00b401380a10dfa1bec005864f0c1e00e4312862b007a12cc0308cb921ba211c3c4858f21b500f628080630052334c6808cbf01be0b5402782330fae1f64636884301da13648e68cfd19de005427d8cc7015e06f459f4039805a00a4035807100e5009e01f8027001630fc6248029188a02143078c3d038600d46208233017a30dc27880ed02a500d61328c46804f009c01f80850c1e002c01a806d0ba21bec2d3859d00a2062c2a982650072406c01e802901a603b403a87890f161eb4423879700fe332c74d8c8480ff437486a8c5e80db047401486e50dd601fc3158207071e00e4036407f805200b403f816303120d9404184a719b5020e0148087199e020c67540878052021c6658c9719aa321427e82e1014d021e03190db0f12020c6728c9b19e213f405b408389c2436c3c58797007a435463291d118b501fe37d807e810300a46678ce7193a434c6344035807e1bec01a807f8ba2169a01ac02d004e00f401f8085001600a40b1818502fe081c1b2803519b6129c6728ccd19e2326c0e180c6806b1cec30c4027807e021400586ff195200b403f8cad094e32ac26a84e1195e317427c8081190600d46388027192902060148ca505a61bf437f81c906ce18843328c7080ff00a465280df0c56081c6518043190634840b58c9480871bec0c2928e807f00fc042860f001600a4016806b0086314c039ccd319ee129c67784e118da33841198265197d010e016800b005201c46228c49189a0b4c03484a5189613542708c4f186e13e402180d9055242540e18c3c80e300b4014873b0df61ce425984ad19d6333c27082cb18d20aa41e58163025901ae61f8cad095a32ca030c029188a12cc666404598e608cc002403f810a1b9439986250ea500e60b180290312061461c8c7518e631e436e8c6e801709c412e803f19b2311c03180291992037c37e86ff00020b4440c8da719b6135402b800b19ba00e415084f90796425464c81d712e100fe623803f0df6011401684b319c201562b285d10b39011637e86e70dca1bec563403f805e311c66d84a7005900be37e86fb00a900a60308029005e1ce40ec91cd204a3d34014802f0e7240940ec91cd09ce403437e86ff001600fa014c27519b609d401684ab19be00b4253827500e600a402283cb00af33642708c62808b00bc0b18044805309b4150802f00d609dc014900d204a11f424f860f007e30fc6258c4f04c2094c6208c5500ae4c3462189270fad00fe017802908fa00fc01786fb04ea1b54129807102c616147934071993203cc372873306d210948e28752807f00fc01e8caa8053020439d82750daa450c041802880d701ac13a8cde80d709dc0358163005a1bf437d827504c201c403f864e81070a2430a40818dfa1ce400d406b805e1bec13a82770032008c022c0450101018613a8060808b311c64c873b0e661ce437f804502e2072c1b7806a8103326439d87330e72311c022817112be01aa030c277188d) (ReplayFast.packedGroup 6 0x90b6e0004325800b000600140038b96800b002c0018b910d7e0012005c2170011001601280008007005c001800500162b0a002c0a30001000e00080a30006000432586a317f5000e00080a3000a000c3258b108007002c00080a3001a000c00485bb024e163c5ef8d611131003600080a3012d002e3258000800b0004325800514e60aac0004005800e00041a3800300be0bfc32583a10c8a260460280090b7e0e8c2dd8005141e48fc09384851d163ea4232809b04ee0792003c64d0003006400080171596000c0068023008200243ac8f1114f6001c60b86491d5a302a003c001000e00243ac8f1114f6005c565800d0046049c5ad880d1006221c001800f18160d345cc800b1632008460a838900f9001e0098006801b00240008037131a1d64003800d182e1a0429285bd1d9a16fc02d80bb019e011c12f400d80021d640038b5b1e2229ec2dd8db117ce005c5658003001a2c641cd8b99001e302c0108c150c82224c11e400f88de35da006c0010eb2001c5ad8f1114f6005c565870d00162e641f5834d07fa302c4bd8c1480170bfc1fa9193212e355c2148c1504fa302c412856d1f2d001e00086e31c2a302a002cbdf11fe2fea000c011005a005400580050052338c66482d5003e337c0008cdb094a006c13986bf194e1dbc02b4001800a007c66f80f1005233240058ce3003a00b4007850119b209cc1338ca70002001c24f90250932183c66e844721ba13ec3fa87d6800f00a46648ca7000a099c00081e902c6002c37e86e70dd61cec37d87390aa636140038c87022a1fc466b81d5167e19bc1618cc3001a0a8c2378a8a803f00b400a84a9095e336c0078cd8803b00542bf80050e661bec73c834b00ed005600a801d001600a439987390036028436b401b8016001437286fb0035007639c801d118e0e342e884e68037099c0244015800a09e4670400b8016004613c80048017002c004400f800a1bf469d400b805a00a4664800f19be039c00580050dfa1bec327826704e6183c3128001194e336c168823303d213d42548c63015a3384026818319320704643400f800a002c0148cc90dfa1bec0168273005e193c6538cdb04ce183c000823300ae12942e88ce080171494005800f25ba336a007c029000a00b46648cdf01ce1afc37e873900d213d42518cd900a611e464c84570a3a13ac42584bb016e335a005ccdf19c2003c0058cda801f02a466c84af0059002e2548ba8800b0044004800b005a003c25684b5000a149467a4011801600b40078009000a149401487330e721b5c05490f8801f0014018800b005a001401487330e721b5c62884a9095e31340548c4a8017003c623800f18a61bec00f8c4d005a002c62584a318a217442ce8569187600143658c5509fa00a462282d50b4e058c2a98189187a02c461c400b801e314c37e883d001630ec8e990e880171bf40078c53003e31340348029188a00143998739002a138402c84db0dae314423c800b1e7a004461f8c4f09e600a462280050d7e006c0138c43060a1d443fd80b91891009e019800505de1a9414c401b800a1afc014873b0e720a841bc82c3015606f44644015801e00a462280050d7e30dc00a8c5505aa1dbc79e8c3e802b30dc37e8029188a001435f873b0e721b2c27584571b4e019461f876f05a20b3c62080151885003e01486fd001e006c00f8cd319de473422a91c918da173c6d38c8f190200ac659401f800a00a439987390aca00742e882530dad006e007802d00521bec258801b003e0154669401f801e0014059800f005a12c400d80050a4a00743658d0119fa13ec00f8577191e0b5467082711966029c650401f800a190c91f401d8df601ea00dc00500521ccc39c86d725ba33fa007c02d000a1afc01486fb001e00d400d84b1094e33d466785d10d96167467c856905aa322c00e8cad0ede31a426c8cf309f6029c64e401d894e09c466d401b805a00d400280290df6009c6668ceb0ba2037c365859d0b4e33c42a9856902c60b5427e8c891e5a324c6448029199a00143658cf105aa006c65580a71935006e64480050d96058c29485030036319c0d58e62803700a46668cf105aa1bf4375873b0e721bfc04983cb0c4213b415081c90b5a0074672841d046d003e01486fd0df61bfc0078cf7199e006c2e884e10b4e31a40b183cb05420aa43168cac8037001401487330e721b5c37e801b005a007c679845709b6369c07a803912c6020200fccf5000a00a439c8ccf01be1bf435f84bd09e6407c311884d088e1fd2007c6fd107a1ce400d8063005a001401487330956003c01d852500de327c01e862319f600cc22384f9003e32c401f816302d643a4646401f8066327c0148cd1000a1afc37e86ff1faa027c00f896319d100fe64f802919a244b403180050d7e436c00f87890f2233a441487fb12c60bd42608305013e194414c8cc4807b327c0148cd10dfa115c26d85cf1b4e03d463f8cb112c605c44678ce880771bf439c801b005a12ac00786fb0b3a169c2b4803b191a00b42558029000a1ccc39c86d7005244b40b1803d197a34843a88ce88077138400285290a061bec37e8739003620f401684ab001e1674375873b0d960dd42e1841d046e06da007ccff000a1b2c68085290a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34088 : (runProg 6 (evenMask 217) (s34088,get4 s34088 0) p34088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4868 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1578 u63 63),(R (R Z5820 u45 45) u48 48),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6896,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),Z3801,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1038,(R Z5294 u48 48),Z1038,Z1038⟩,⟨Z1770,Z6154,Z1770,Z1770⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7110,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4227 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5451 u100 100),Z1202,Z1202⟩,⟨(R u71 Z2010 71),Z6698,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7299 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4628 u45 45),Z580,Z580⟩,⟨Z1379,(R Z5617 u45 45),Z1379,Z1379⟩,⟨(R u42 Z2244 42),(R Z6796 u28 28),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3335,(R Z7589 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z4887 u48 48),Z895,Z895⟩,⟨(R u127 Z1598 127),(R Z5843 u48 48),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2642 116),(R Z6939 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3835,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,Z5335,Z1076,Z1076⟩,⟨Z1817,(R Z6334 u80 80),Z1817,Z1817⟩,⟨(R Z2850 u63 63),Z7162,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u42 Z444 42),(R Z4337 u45 45),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1228,(R Z5491 u48 48),Z1228,Z1228⟩,⟨(R u102 Z2058 102),Z6731,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3060 121),(R Z7415 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4683,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),(R Z5635 u48 48),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2291 u106 106),Z6818,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3382,Z7660,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z5215 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1656 u80 80),Z5978,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7002,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3907,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5390 u45 45) u48 48),Z1123,Z1123⟩,⟨(R Z1894 u38 38),Z6446,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,Z7204,Z2888,Z2888⟩⟩,⟨⟨Z499,(R Z4421 u100 100),Z499,Z499⟩,⟨(R u121 Z1279 121),(R Z5527 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6750,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3242 127),(R Z7461 u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4790,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5681 u45 45) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2438 111),(R Z6842 u28 28),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3447,(R Z7743 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5255 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1701 65),Z6058,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2749,(R (R Z7072 u28 28) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),(R Z4023 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5424 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1963 102),(R Z6554 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,(R (R Z4487 u48 48) u100 100),Z545,Z545⟩,⟨Z1352,(R Z5568 u48 48),Z1352,Z1352⟩,⟨(R u111 Z2216 111),Z6773,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u126 Z3303 126),Z7518,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4822,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u126 Z1533 126),(R Z5791 u45 45),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2518 57),Z6869,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7799,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z871,Z4873,Z871,Z871⟩,⟨Z1582,(R Z5825 u45 45),Z1582,Z1582⟩,⟨(R u116 Z2598 116),Z6903,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5300,Z1053,Z1053⟩,⟨Z1787,Z6202,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7127,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4262,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z5476,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6716 u80 80),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3032 57),(R Z7358 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z588,(R Z4642 u45 45),Z588,Z588⟩,⟨Z1390,Z5621,Z1390,Z1390⟩,⟨Z2251,Z6800,Z2251,Z2251⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),Z4894,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5850 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6955,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5345 u48 48),Z1088,Z1088⟩,⟨Z1823,Z6366,Z1823,Z1823⟩,⟨Z2855,Z7183,Z2855,Z2855⟩⟩,⟨⟨(R u42 Z460 42),(R Z4343 u48 48),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1242 57),Z5496,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2072 102),Z6735,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7427 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4711,Z651,Z651⟩,⟨Z1433,Z5640,Z1433,Z1433⟩,⟨(R u111 Z2332 111),Z6823,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3388,(R Z7690 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5223 u100 100),Z943,Z943⟩,⟨(R u1 Z1663 1),Z5994,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7023,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3947 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R Z5394 u45 45),Z1127,Z1127⟩,⟨(R u102 Z1900 102),(R Z6494 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2909 116),Z7211,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z514,(R Z4439 u45 45),Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5552 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6754 u28 28),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u127 Z3246 127),(R Z7467 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4796,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,(R (R Z5685 u45 45) u100 100),Z1475,Z1475⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6848,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3724,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5279,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1712,Z6074,Z1712,Z1712⟩,⟨Z2761,(R Z7078 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5431 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6582,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2952 121),Z7257,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z550,(R Z4592 u45 45),Z550,Z550⟩,⟨Z1361,Z5573,Z1361,Z1361⟩,⟨(R u111 Z2222 111),(R Z6782 u80 80),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3317,Z7534,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4831 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),(R Z5796 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7814,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z4878 u45 45),Z883,Z883⟩,⟨(R u127 Z1588 127),(R Z5830 u45 45),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2625,Z6913,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5319 u45 45),Z1060,Z1060⟩,⟨Z1791,(R Z6254 u28 28),Z1791,Z1791⟩,⟨Z2829,Z7140,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),Z4279,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5482 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6720,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3046 121),(R Z7398 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z597 u80 80),(R Z4650 u48 48),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1421,(R Z5626 u45 45),Z1421,Z1421⟩,⟨(R u42 Z2258 42),(R Z6808 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5199,Z907,Z907⟩,⟨Z1634,Z5858,Z1634,Z1634⟩,⟨Z2655,(R Z6972 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5356 u48 48) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,⟨(R u127 Z2862 127),(R Z7191 u80 80),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z477 78),Z4359,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1254 57),Z5504,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6740,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3120,(R Z7440 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u78 Z695 78),(R Z4776 u45 45),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1437 84),Z5648,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6831,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,Z7707,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R Z5239 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1674 1),Z6010,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,(R Z7043 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z3983,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5399 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1914,Z6514,Z1914,Z1914⟩,⟨(R u116 Z2916 116),Z7222,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z519,Z4450,Z519,Z519⟩,⟨Z1317,(R (R Z5559 u45 45) u48 48),Z1317,Z1317⟩,⟨(R (R u42 Z2160 42) u58 58),Z6759,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7474 u80 80),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4807,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,(R (R Z5690 u48 48) u100 100),Z1485,Z1485⟩,⟨(R u111 Z2485 111),Z6856,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3491,(R Z7762 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5285 u45 45) u48 48),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u42 Z1732 42),Z6114,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2769 u125 125),Z7095,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4194,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,Z4610,Z557,Z557⟩,⟨Z1368,Z5578,Z1368,Z1368⟩,⟨(R u111 Z2228 111),(R Z6786 u80 80),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3321,Z7548,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z827 1),Z4836,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5802,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z4883 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1592 127),(R Z5838 u48 48),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2633,(R Z6933 u80 80),Z2633,Z2633⟩⟩,⟨⟨(R Z270 u38 38),Z3829,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1072,Z5327,Z1072,Z1072⟩,⟨(R Z1813 u100 100),(R (R Z6310 u28 28) u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2838,Z7148,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),Z4291,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5486 u45 45),Z1224,Z1224⟩,⟨(R (R Z2052 u38 38) u48 48),Z6725,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7406 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4657 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u84 Z1425 84),(R Z5630 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2278,Z6812,Z2278,Z2278⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z5205,Z915,Z915⟩,⟨Z1650,Z5958,Z1650,Z1650⟩,⟨Z2659,Z6988,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5383 u48 48),Z1108,Z1108⟩,⟨(R Z1842 u52 52),Z6418,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u127 Z2868 127),(R Z7197 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z490 u106 106),Z4387,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),Z5516,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6744,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4780,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1443,(R Z5675 u100 100),Z1443,Z1443⟩,⟨(R u111 Z2432 111),Z6835,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3441,Z7729,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5249 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1694 65),Z6034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7049,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5405,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1954 102),(R Z6538 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2939 57),Z7234,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z540,(R (R Z4482 u45 45) u100 100),Z540,Z540⟩,⟨Z1337,(R Z5563 u45 45),Z1337,Z1337⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7497,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z775,Z4817,Z775,Z775⟩,⟨(R Z1496 u125 125),(R Z5702 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6863,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3501,Z7787,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5289 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6134,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 Z2803 126),Z7101,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4221 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R (R Z5446 u45 45) u100 100),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7274,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4622 u45 45) u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1373,(R (R Z5591 u48 48) u100 100),Z1373,Z1373⟩,⟨(R u111 Z2234 111),(R Z6792 u80 80),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3326,Z7574,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),(R Z4844 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1556,Z5811,Z1556,Z1556⟩,⟨Z2560,Z6892,Z2560,Z2560⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4869 u48 48),Z859,Z859⟩,⟨(R Z1579 u63 63),(R (R Z5821 u45 45) u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5295 u48 48),Z1044,Z1044⟩,⟨Z1771,Z6178,Z1771,Z1771⟩,⟨(R u126 Z2813 126),Z7120,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4238,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u20 20),(R Z5473 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6713,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,(R Z4631 u45 45),Z581,Z581⟩,⟨Z1386,(R Z5618 u48 48),Z1386,Z1386⟩,⟨(R u42 Z2245 42),Z6797,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4889,Z897,Z897⟩,⟨Z1600,(R Z5845 u48 48),Z1600,Z1600⟩,⟨(R u116 Z2643 116),(R Z6940 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3840,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1077,Z5337,Z1077,Z1077⟩,⟨Z1819,Z6350,Z1819,Z1819⟩,⟨(R Z2851 u63 63),Z7163,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4339 u45 45),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1232,(R Z5492 u48 48),Z1232,Z1232⟩,⟨(R u102 Z2059 102),Z6732,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3071,(R Z7416 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z632 78),Z4686,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R Z5636 u48 48),Z1430,Z1430⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6819 u28 28),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3384,Z7663,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5216,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1657 u80 80),Z5982,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7009,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3923,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5391 u45 45),Z1124,Z1124⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6454 u28 28),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7207,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4423 u100 100),Z500,Z500⟩,⟨(R u121 Z1280 121),(R Z5528 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6751,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u127 (R u111 Z3243 111) 127),(R Z7462 u80 80),(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4792 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5682 u45 45) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z6843 u28 28),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3469,(R Z7744 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5256 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1703 65),(R Z6062 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2755,(R Z7075 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5425,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1966 102),(R Z6566 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7250 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z546,(R (R Z4488 u48 48) u100 100),Z546,Z546⟩,⟨Z1353,(R Z5569 u48 48),Z1353,Z1353⟩,⟨Z2219,Z6774,Z2219,Z2219⟩,⟨(R u126 Z3304 126),(R Z7524 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z783 u48 48),Z4824,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 Z1535 126),(R Z5792 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),Z6870,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z7802,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z4874,Z873,Z873⟩,⟨(R u127 Z1583 127),(R Z5826 u45 45),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2602 116),Z6904,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5301,Z1054,Z1054⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5477,Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z6717,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7361 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4643 u45 45),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1391,Z5622,Z1391,Z1391⟩,⟨Z2252,Z6802,Z2252,Z2252⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z4899,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5853,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6959,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3859,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5349,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1825,Z6370,Z1825,Z1825⟩,⟨(R u127 Z2856 127),Z7184,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4345,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z6737,Z2076,Z2076⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7436 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4722,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),Z5641,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u111 Z2334 111),Z6824,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3390,(R Z7691 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z5227 u45 45),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7027,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5395 u45 45),Z1128,Z1128⟩,⟨(R u102 Z1902 102),Z6498,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u116 Z2910 116),(R Z7217 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z515,(R Z4442 u48 48),Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5553,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6756,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u127 (R u111 Z3247 111) 127),(R Z7468 u80 80),(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4801 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1476,(R (R Z5687 u48 48) u100 100),Z1476,Z1476⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6849,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3475,(R Z7753 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5280,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u42 Z1714 42),Z6082,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2764,(R Z7081 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5434,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6602,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2953 121),Z7260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z551,(R Z4594 u48 48),Z551,Z551⟩,⟨(R Z1363 u28 28),Z5574,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,(R (R Z6783 u28 28) u80 80),Z2224,Z2224⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4832,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5798 u48 48),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z7823,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R Z4879 u45 45),Z884,Z884⟩,⟨(R u127 Z1589 127),(R Z5832 u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2626,Z6916,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z1064,(R Z5320 u48 48),Z1064,Z1064⟩,⟨Z1803,Z6262,Z1803,Z1803⟩,⟨Z2831,Z7145,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),(R Z4281 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z5483 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,(R Z6721 u28 28),Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R Z7400 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z598 u80 80),(R Z4651 u48 48),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1422 84),(R Z5627 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,Z6809,Z2262,Z2262⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5200 u45 45),Z908,Z908⟩,⟨Z1637,Z5860,Z1637,Z1637⟩,⟨Z2656,Z6978,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5358 u100 100),Z1103,Z1103⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨Z2864,(R (R Z7192 u28 28) u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u78 Z478 78),Z4370,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1265 121),(R Z5509 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),Z6741,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4777 u48 48),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u84 Z1438 84),(R (R Z5672 u45 45) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u111 Z2428 111),Z6832,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3427,Z7708,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R Z5240 u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1675 1),Z6014,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2732,Z7046,Z2732,Z2732⟩⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5400 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z6518,Z1923,Z1923⟩,⟨(R u116 Z2921 116),Z7223,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨Z1326,(R Z5560 u45 45),Z1326,Z1326⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7479 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4809,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1487,(R (R Z5691 u48 48) u100 100),Z1487,Z1487⟩,⟨(R u111 Z2486 111),Z6857,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3495,(R Z7765 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5286 u45 45),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1735 u38 38),Z6118,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2770 u125 125),Z7096,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4199,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z6630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,Z4611,Z559,Z559⟩,⟨Z1369,Z5581,Z1369,Z1369⟩,⟨Z2230,(R Z6787 u80 80),Z2230,Z2230⟩,⟨Z3323,Z7557,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),(R Z4840 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5803,Z1553,Z1553⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R Z4884 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1594 127),(R Z5839 u48 48),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2634 u52 52),(R Z6935 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3830,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1073,(R Z5332 u45 45),Z1073,Z1073⟩,⟨(R Z1814 u100 100),(R Z6318 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2847 u63 63),Z7151,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z436,Z4299,Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5488 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2053 u38 38),Z6726,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7407 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4662 u48 48),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1426,(R Z5632 u48 48),Z1426,Z1426⟩,⟨Z2287,Z6813,Z2287,Z2287⟩,⟨Z3376,Z7639,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5210 u100 100),Z917,Z917⟩,⟨(R Z1653 u80 80),Z5962,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2665,(R Z6994 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,Z5384,Z1110,Z1110⟩,⟨(R Z1844 u52 52),Z6422,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u127 Z2869 127),(R Z7198 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z493,(R Z4391 u45 45),Z493,Z493⟩,⟨(R u121 Z1274 121),Z5517,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R (R Z7452 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4782,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1447,(R Z5676 u100 100),Z1447,Z1447⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6839 u28 28),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z5250 u45 45) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1695 65),(R Z6042 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7052,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4018 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5409,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1957 102),(R Z6542 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z541,(R (R Z4484 u45 45) u100 100),Z541,Z541⟩,⟨Z1339,(R Z5564 u45 45),Z1339,Z1339⟩,⟨(R Z2210 u47 47),(R Z6769 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7502 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4818 u45 45),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1497 u125 125),(R Z5705 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,⟨Z3503,Z7793,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3786,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5290 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7102,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4222 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R (R Z5447 u48 48) u100 100),Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6654,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7278,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,(R (R Z4623 u45 45) u48 48),Z574,Z574⟩,⟨Z1375,(R Z5593 u100 100),Z1375,Z1375⟩,⟨Z2235,Z6793,Z2235,Z2235⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),(R Z4845 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1558,(R (R Z5817 u45 45) u48 48),Z1558,Z1558⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z4870,Z864,Z864⟩,⟨Z1580,(R Z5823 u45 45),Z1580,Z1580⟩,⟨(R u116 Z2587 116),Z6900,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5296 u48 48),Z1046,Z1046⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7122,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4239,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),(R Z5474 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),Z6714,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R Z7355 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z582,(R Z4635 u45 45),Z582,Z582⟩,⟨Z1388,Z5619,Z1388,Z1388⟩,⟨(R u42 Z2246 42),Z6798,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4890,Z899,Z899⟩,⟨Z1606,(R Z5847 u48 48),Z1606,Z1606⟩,⟨(R u116 Z2645 116),(R Z6941 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3841,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1079,Z5343,Z1079,Z1079⟩,⟨Z1820,Z6358,Z1820,Z1820⟩,⟨(R u127 Z2853 127),Z7166,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4341 u48 48),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨(R u102 Z2070 102),(R Z6733 u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7418 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4698,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5638,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2293 u100 100),Z6821,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3385,Z7674,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5218,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1658 u80 80),Z5986,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7012,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3927 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R Z5392 u45 45),Z1125,Z1125⟩,⟨(R Z1897 u45 45),Z6474,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7208,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,Z4434,Z503,Z503⟩,⟨Z1282,(R Z5529 u100 100),Z1282,Z1282⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6752,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u127 Z3244 127),(R Z7463 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4793,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5683 u45 45) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2440 111),(R Z6844 u28 28),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3470,(R Z7747 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5277 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1704 65),Z6066,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,(R Z7076 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),Z4030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5427,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1969 102),Z6570,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2949 121),(R Z7252 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,(R Z4504 u100 100),Z547,Z547⟩,⟨Z1355,(R Z5570 u48 48),Z1355,Z1355⟩,⟨(R u111 Z2220 111),(R Z6779 u80 80),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3305 126),(R Z7526 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4826 u100 100),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5793 u45 45),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2525 57),Z6874,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z7804,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,(R (R Z4876 u45 45) u48 48),Z881,Z881⟩,⟨Z1585,(R Z5828 u45 45),Z1585,Z1585⟩,⟨Z2611,Z6910,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z5308,Z1056,Z1056⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),(R Z4267 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z5478,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6718,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3034 57),Z7373,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4644 u45 45),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1392,Z5623,Z1392,Z1392⟩,⟨(R u42 Z2256 42),Z6806,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z4901,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z6961 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5354 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1827,Z6374,Z1827,Z1827⟩,⟨(R u127 Z2859 127),(R Z7188 u80 80),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z469,Z4347,Z469,Z469⟩,⟨(R u57 Z1250 57),Z5500,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2081 u100 100),(R Z6738 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z3115 116),(R Z7437 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4772 u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1435 84),Z5643,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2336 111),(R Z6829 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3422,(R Z7693 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5228 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1668 1),Z6002,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7033,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3967,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5397 u48 48),Z1129,Z1129⟩,⟨(R u102 Z1903 102),Z6502,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u116 Z2911 116),Z7219,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z517,(R Z4443 u48 48),Z517,Z517⟩,⟨(R (R Z1312 u28 28) u58 58),Z5554,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2151 42),Z6757,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7469 u80 80),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4805 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1481,(R (R Z5688 u48 48) u100 100),Z1481,Z1481⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6850,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3488,(R Z7755 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5281,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u42 Z1720 42),Z6086,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2766 u125 125),Z7088,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4190,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5435 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6610,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2955 121),Z7261,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z553,Z4599,Z553,Z553⟩,⟨(R Z1364 u28 28),Z5575,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2225,(R Z6784 u80 80),Z2225,Z2225⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4833,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1544 126),(R Z5799 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),(R Z6886 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3530,Z7845,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z4880 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1590,(R Z5833 u45 45),Z1590,Z1590⟩,⟨Z2629,Z6925,Z2629,Z2629⟩⟩,⟨⟨(R Z268 u14 14),Z3827,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1067,Z5321,Z1067,Z1067⟩,⟨Z1805,(R Z6294 u80 80),Z1805,Z1805⟩,⟨Z2832,Z7146,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R Z5484 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2036,Z6723,Z2036,Z2036⟩,⟨(R u121 Z3048 121),(R Z7403 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4654 u48 48),Z599,Z599⟩,⟨Z1423,(R Z5628 u45 45),Z1423,Z1423⟩,⟨Z2274,Z6810,Z2274,Z2274⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z5201 u48 48),Z909,Z909⟩,⟨Z1641,Z5869,Z1641,Z1641⟩,⟨Z2657,Z6985,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,(R Z5360 u100 100),Z1104,Z1104⟩,⟨Z1836,Z6406,Z1836,Z1836⟩,⟨(R u127 Z2865 127),(R Z7194 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z480,(R Z4375 u100 100),Z480,Z480⟩,⟨(R u121 Z1268 121),(R Z5513 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),Z6742,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3201 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4778,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1439,(R (R Z5673 u48 48) u100 100),Z1439,Z1439⟩,⟨(R u111 Z2429 111),Z6833,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3428,Z7714,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z5242,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1689 65),Z6026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7047,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3999,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5401 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1951 102),Z6530,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2923 116),Z7230,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z525,(R Z4478 u100 100),Z525,Z525⟩,⟨Z1328,(R Z5561 u45 45),Z1328,Z1328⟩,⟨Z2198,Z6763,Z2198,Z2198⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7489,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4810,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1490,(R Z5694 u100 100),Z1490,Z1490⟩,⟨(R u111 Z2488 111),Z6858,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3498,Z7769,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3780,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5287 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u102 Z1744 102),Z6126,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2771 u125 125),(R Z7097 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4218,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),Z5439,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z6634,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7271,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4614,Z564,Z564⟩,⟨Z1370,(R Z5589 u100 100),Z1370,Z1370⟩,⟨(R u111 Z2232 111),(R Z6788 u80 80),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3324,Z7563,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4841 u45 45) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1554,Z5804,Z1554,Z1554⟩,⟨(R u121 Z2551 121),Z6890,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z4885 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u127 Z1595 127),(R Z5840 u48 48),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2635 u52 52),(R (R Z6936 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3832,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1074,(R Z5333 u48 48),Z1074,Z1074⟩,⟨(R Z1815 u100 100),(R Z6322 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2848,Z7153,Z2848,Z2848⟩⟩,⟨⟨Z440,(R Z4322 u100 100),Z440,Z440⟩,⟨(R u84 Z1226 84),(R Z5489 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6727,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3058 121),(R Z7412 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4666 u48 48),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1427,(R Z5633 u48 48),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),Z6814,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3378,(R Z7644 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,Z5213,Z928,Z928⟩,⟨Z1654,(R Z5970 u80 80),Z1654,Z1654⟩,⟨(R u116 Z2693 116),(R Z6997 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5385,Z1112,Z1112⟩,⟨Z1871,Z6430,Z1871,Z1871⟩,⟨Z2874,Z7202,Z2874,Z2874⟩⟩,⟨⟨Z496,(R Z4396 u48 48),Z496,Z496⟩,⟨(R u121 Z1276 121),(R (R Z5524 u45 45) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z7454 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,Z4786,Z705,Z705⟩,⟨Z1461,(R Z5678 u100 100),Z1461,Z1461⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6840 u28 28),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3445,(R Z7737 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5251 u48 48) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1698 65),Z6046,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7063,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4021 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5413,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1960 102),(R Z6546 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z543,(R (R Z4485 u48 48) u100 100),Z543,Z543⟩,⟨Z1340,(R Z5566 u48 48),Z1340,Z1340⟩,⟨(R Z2212 u47 47),Z6771,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3301 126),Z7508,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4819 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1498 u125 125),(R (R Z5789 u45 45) u48 48),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),Z6865,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7797,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3787,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,(R Z5292 u48 48),Z1023,Z1023⟩,⟨Z1767,Z6142,Z1767,Z1767⟩,⟨(R u126 Z2807 126),Z7106,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4223 u45 45),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1196,(R Z5449 u100 100),Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z6658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7283,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z575,(R (R Z4624 u45 45) u48 48),Z575,Z575⟩,⟨Z1376,(R Z5594 u100 100),Z1376,Z1376⟩,⟨Z2239,Z6794,Z2239,Z2239⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z853 65),(R Z4846 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1559,(R (R Z5818 u45 45) u48 48),Z1559,Z1559⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z869,Z4872,Z869,Z869⟩,⟨Z1581,(R Z5824 u45 45),Z1581,Z1581⟩,⟨(R u116 Z2589 116),(R Z6902 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5299,Z1051,Z1051⟩,⟨Z1782,(R Z6194 u28 28),Z1782,Z1782⟩,⟨(R u126 Z2816 126),Z7123,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4246,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1207 u20 20),Z5475,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z7357 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4639 u45 45),Z587,Z587⟩,⟨Z1389,Z5620,Z1389,Z1389⟩,⟨Z2250,Z6799,Z2250,Z2250⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),Z4891,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,(R Z5848 u48 48),Z1614,Z1614⟩,⟨(R u116 Z2646 116),(R Z6942 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5344 u45 45),Z1082,Z1082⟩,⟨Z1822,(R Z6362 u28 28),Z1822,Z1822⟩,⟨Z2854,Z7181,Z2854,Z2854⟩⟩,⟨⟨(R u42 Z456 42),(R Z4342 u48 48),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2071 102),Z6734,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7419 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1432,Z5639,Z1432,Z1432⟩,⟨(R (R Z2294 u100 100) u106 106),Z6822,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3386,(R Z7689 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5219,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1659,(R Z5990 u28 28),Z1659,Z1659⟩,⟨(R u116 Z2703 116),Z7018,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R Z5393 u45 45),Z1126,Z1126⟩,⟨(R u102 Z1899 102),Z6478,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7210,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z512,Z4435,Z512,Z512⟩,⟨Z1288,(R Z5551 u45 45),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6753,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u127 (R u111 Z3245 111) 127),(R Z7464 u80 80),(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4794,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1474,(R (R Z5684 u45 45) u100 100),Z1474,Z1474⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6847 u28 28),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5278 u48 48),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1706,Z6070,Z1706,Z1706⟩,⟨Z2758,(R Z7077 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5428,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6574,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2951 121),(R Z7253 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z548,(R Z4590 u45 45),Z548,Z548⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨(R u111 Z2221 111),(R Z6780 u80 80),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 Z3306 126),(R Z7527 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,Z4829,Z811,Z811⟩,⟨(R u126 Z1539 126),(R Z5794 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2538 121),Z6880,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7808,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z4877 u45 45),Z882,Z882⟩,⟨(R u127 Z1586 127),(R Z5829 u45 45),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2613,Z6912,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z5318,Z1058,Z1058⟩,⟨Z1790,Z6218,Z1790,Z1790⟩,⟨Z2828,(R Z7133 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),Z4278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),(R (R Z5481 u45 45) u48 48),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),Z6719,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7379,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4649 u48 48),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1393,(R (R Z5625 u45 45) u48 48),Z1393,Z1393⟩,⟨(R u42 Z2257 42),Z6807,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5196 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1633,Z5857,Z1633,Z1633⟩,⟨Z2652,Z6967,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5355 u45 45) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1829,Z6378,Z1829,Z1829⟩,⟨(R u127 Z2860 127),(R Z7189 u80 80),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z472 78),Z4358,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1251 57),Z5503,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨(R u116 Z3117 116),(R Z7439 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z686 78),Z4775,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1436,Z5647,Z1436,Z1436⟩,⟨Z2339,Z6830,Z2339,Z2339⟩,⟨Z3424,Z7705,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),Z5231,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7041,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3982,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5398 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1905 102),Z6506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2914,Z7220,Z2914,Z2914⟩⟩,⟨⟨Z518,Z4447,Z518,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5555,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6758,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7470 u80 80),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4806 u48 48),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1484,(R (R Z5689 u48 48) u100 100),Z1484,Z1484⟩,⟨(R u111 Z2449 111),Z6851,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3489,(R Z7759 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5283,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u42 Z1726 42),Z6102,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2767 u125 125),Z7090,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4191,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5436 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6614,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2956 121),Z7265,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,Z4602,Z555,Z555⟩,⟨(R Z1365 u28 28),Z5577,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2226 111),(R Z6785 u80 80),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3320,Z7547,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z825 1),Z4834,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5800 u48 48),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u20 20),(R Z4881 u45 45),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1591,(R Z5835 u45 45),Z1591,Z1591⟩,⟨Z2632,(R Z6932 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3828,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1070,Z5324,Z1070,Z1070⟩,⟨Z1808,(R Z6306 u80 80),Z1808,Z1808⟩,⟨Z2837,Z7147,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5485 u45 45),Z1222,Z1222⟩,⟨Z2049,Z6724,Z2049,Z2049⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7404 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4655 u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1424,(R Z5629 u45 45),Z1424,Z1424⟩,⟨Z2275,Z6811,Z2275,Z2275⟩,⟨Z3373,Z7623,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z910,Z5203,Z910,Z910⟩,⟨Z1643,Z5954,Z1643,Z1643⟩,⟨Z2658,Z6987,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z5382 u45 45),Z1107,Z1107⟩,⟨(R Z1839 u52 52),(R Z6410 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 Z2866 127),(R Z7195 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u78 Z483 78),Z4386,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1270 121),(R Z5514 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R (R Z7448 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4779,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u84 Z1440 84),(R Z5674 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6834,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3437,Z7723,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5243,Z969,Z969⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7048,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4002 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5403,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1953 102),(R Z6534 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2928,Z7233,Z2928,Z2928⟩⟩,⟨⟨Z529,(R (R Z4481 u45 45) u100 100),Z529,Z529⟩,⟨Z1336,(R Z5562 u45 45),Z1336,Z1336⟩,⟨Z2204,(R Z6764 u80 80),Z2204,Z2204⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7491 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z764,Z4811,Z764,Z764⟩,⟨(R Z1495 u125 125),(R Z5699 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2497,Z6859,Z2497,Z2497⟩,⟨Z3500,Z7772,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5288 u45 45),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1757 102),(R Z6130 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2800 126),Z7099,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,Z4219,Z387,Z387⟩,⟨Z1182,Z5440,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4621 u45 45) u48 48),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1372,(R (R Z5590 u45 45) u100 100),Z1372,Z1372⟩,⟨(R u111 Z2233 111),(R Z6789 u80 80),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4842 u48 48) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1555,Z5807,Z1555,Z1555⟩,⟨Z2556,(R Z6891 u28 28),Z2556,Z2556⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4886 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u127 Z1597 127),(R Z5841 u48 48),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2637 u52 52),(R Z6938 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3833,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1075,Z5334,Z1075,Z1075⟩,⟨(R Z1816 u100 100),(R Z6330 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2849 u63 63),Z7154,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z443,Z4334,Z443,Z443⟩,⟨(R u84 Z1227 84),(R Z5490 u48 48),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2055 u48 48),Z6730,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3059 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4679,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),(R Z5634 u48 48),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6817,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3380,(R Z7648 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z5214 u45 45),Z935,Z935⟩,⟨(R Z1655 u80 80),Z5974,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2694 116),(R Z7000 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3895,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,Z5387,Z1116,Z1116⟩,⟨(R (R Z1893 u38 38) u45 45),Z6434,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2878,Z7203,Z2878,Z2878⟩⟩,⟨⟨Z497,Z4399,Z497,Z497⟩,⟨(R u121 Z1277 121),(R (R Z5525 u48 48) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6749 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7456 u80 80),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4787 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5680 u45 45) u48 48) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6841 u28 28),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5254 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1700 65),Z6050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),(R Z7070 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4022 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5423 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1962 102),(R Z6550 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z544,(R (R Z4486 u48 48) u100 100),Z544,Z544⟩,⟨Z1341,(R Z5567 u48 48),Z1341,Z1341⟩,⟨Z2213,Z6772,Z2213,Z2213⟩,⟨(R u126 Z3302 126),Z7515,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4820,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u126 Z1530 126),(R Z5790 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2512 57),Z6868,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7798,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3789,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,(R Z5293 u48 48),Z1032,Z1032⟩,⟨Z1768,Z6150,Z1768,Z1768⟩,⟨(R u126 Z2809 126),Z7107,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4226 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R Z5450 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2007 71),Z6674,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7289,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z576,(R Z4627 u45 45),Z576,Z576⟩,⟨Z1377,(R Z5595 u100 100),Z1377,Z1377⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),(R Z4847 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,(R (R Z5819 u45 45) u48 48),Z1564,Z1564⟩,⟨(R (R Z2584 u52 52) u58 58),Z6895,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34088 ok34088)
