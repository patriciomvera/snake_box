import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s15894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150611975841031946284) (lf 155653) (lf 155653)) (node (lf 62125695672337) (lf 720658409657204758) (lf 62125695672337) (lf 62125695672337)) (lf 61029808136231) (lf 819754091852234763)) (node (node (lf 1302663) (lf 9150666023434607001652) (lf 1302663) (lf 1302663)) (node (lf 11946770586) (lf 891817192172601406) (lf 11946770586) (lf 11946770586)) (lf 811091) (lf 819749693805658136)) (node (node (lf 10330573015638421438472) (lf 139646433181780) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 5973352517) (lf 3162391) (lf 819749693805658140)) (node (node (lf 12148056197) (lf 675614716802023432) (lf 12148056197) (lf 12148056197)) (lf 103367511405016791359471638) (lf 3457387) (lf 128649974726684))) (node (node (node (lf 7158066364012550996100) (lf 864790090139303988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 7305703371390492999706) (lf 3691421747) (lf 3691421747)) (lf 1925227) (lf 100061329932299)) (node (node (lf 10805715085) (lf 1116992771199778870) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117047) (lf 7674737351848366751806) (lf 140200686117047) (lf 140200686117047)) (lf 7986798679) (lf 1026919677798285336)) (node (node (lf 4228112407) (lf 1144050653250650196) (lf 4228112407) (lf 4228112407)) (lf 13624713357) (lf 3195179) (lf 98962086723612)) (node (node (lf 1515687) (lf 855758701897170952) (lf 1515687) (lf 1515687)) (lf 8120901717) (lf 3408249) (lf 1144040757645852700))) (node (node (node (lf 1105927) (lf 1080962874132299828) (lf 1105927) (lf 1105927)) (node (lf 101167217918116) (lf 7674728328156437577760) (lf 101167217918116) (lf 101167217918116)) (lf 69826572574799) (lf 131950455947350)) (node (node (lf 1220629) (lf 1053947873035190336) (lf 1220629) (lf 1220629)) (lf 869299194036617376) (lf 2089087) (lf 1053947873035026456)) (node (node (lf 53330676293661) (lf 1117021358502264918) (lf 53330676293661) (lf 53330676293661)) (lf 14027448523) (lf 3391829) (lf 1080963973643681820)) (node (node (lf 15771984035) (lf 765688908372852748) (lf 15771984035) (lf 15771984035)) (lf 69825498701855) (lf 98965375057944) (lf 8855247897879028072492))) (node (node (node (lf 1155211) (lf 1144013269855060020) (lf 1155211) (lf 1155211)) (node (lf 106115288719541) (lf 855775194571587622) (lf 106115288719541) (lf 106115288719541)) (lf 140203773485263) (lf 1080990361923141643)) (node (node (lf 84023517438318590189256710) (lf 8634112159970596012096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 125357547602052) (lf 3482023) (lf 136347495612440)) (node (node (lf 1351717) (lf 9371981942711529554020) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3408225) (lf 125351037141020)) (node (node (lf 96768634421388) (lf 7231916391796985692180) (lf 96768634421388) (lf 96768634421388)) (lf 6778806307) (lf 6442680327) (lf 8855301941074556616748)))) (node (node (node (node (lf 1106053) (lf 9150638997438796218412) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 891813891356016662) (lf 132503030849709) (lf 132503030849709)) (lf 13208400242012120989734) (lf 98962086723595)) (node (node (lf 1695903) (lf 8633941017687197483062) (lf 1695903) (lf 1695903)) (node (lf 434221) (lf 107764488273988) (lf 434221) (lf 434221)) (lf 2023651) (lf 94564442800152)) (node (node (lf 86871821664394) (lf 1053967664244621396) (lf 86871821664394) (lf 86871821664394)) (lf 1477229061658427460) (lf 3162395) (lf 94564040146972)) (node (node (lf 8412526040113556504708) (lf 7305631303900850290696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5973401685) (lf 3309935) (lf 125351037239324))) (node (node (node (lf 2483134469) (lf 8412580087702768582708) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 7674737332057157451802) (lf 12148170915) (lf 12148170915)) (lf 1630363545428901930) (lf 1116998268757737479)) (node (node (lf 14027071633) (lf 1116992771199860790) (lf 14027071633) (lf 14027071633)) (node (lf 12819292319) (lf 936856480538820676) (lf 12819292319) (lf 12819292319)) (lf 16712130791) (lf 1116991671687872536)) (node (node (lf 10805829783) (lf 136347495645270) (lf 10805829783) (lf 10805829783)) (lf 1712269) (lf 3211569) (lf 1053941275965161500)) (node (node (lf 1515685) (lf 7674737322161552801800) (lf 1515685) (lf 1515685)) (lf 6510288921) (lf 3506553) (lf 1117024657037197340))) (node (node (node (lf 581639) (lf 98962489655348) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 891800693055733792) (lf 1499191) (lf 1499191)) (lf 110620845065368920025317422) (lf 126450683035659)) (node (node (lf 46732801155093) (lf 1026926274868330560) (lf 46732801155093) (lf 46732801155093)) (lf 106115221553312) (lf 1720444884563509310) (lf 6040485912)) (node (node (lf 10805821584) (lf 131948912312410) (lf 10805821584) (lf 10805821584)) (lf 13893198023) (lf 3539285) (lf 105558888153116)) (node (node (lf 3288703019) (lf 855760900920426508) (lf 3288703019) (lf 3288703019)) (lf 17047478430) (lf 131950455947288) (lf 819749695819005996))) (node (node (node (lf 9887580933094851559428) (lf 1080962874132398132) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16711622839) (lf 936839987864404006) (lf 16711622839) (lf 16711622839)) (lf 9372026984762365821102) (lf 1117024658043895920)) (node (node (lf 100066162565254) (lf 9372062987713613070400) (lf 100066162565254) (lf 100066162565254)) (lf 6912860231) (lf 3211529) (lf 139646433181720)) (node (node (lf 55528357404677) (lf 9150666050922397696102) (lf 55528357404677) (lf 55528357404677)) (lf 14161559698) (lf 3514795) (lf 136347495596060)) (node (node (lf 7449468971) (lf 101165002588180) (lf 7449468971) (lf 7449468971)) (lf 15369789635) (lf 126450682527755) (lf 1026915279752036396)))) (node (node (node (node (lf 1597573) (lf 819754093865517108) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 882787996242837526) (lf 16174686381) (lf 16174686381)) (lf 16712081639) (lf 1053941277911760948)) (node (node (lf 2214731789) (lf 1035927976699134006) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956087) (lf 999907981276201030) (lf 69823350956087) (lf 69823350956087)) (lf 2023543) (lf 1116987273641295896)) (node (node (lf 1946378261) (lf 1053968763756265556) (lf 1946378261) (lf 1946378261)) (lf 12175256455500754599946) (lf 3178789) (lf 1053936877918584860)) (node (node (lf 10846928735012479320070) (lf 828759097586614280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 66526963769431) (lf 3457393) (lf 136347495694364))) (node (node (node (lf 10000343173) (lf 9150449850652492824628) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 747685504979615776) (lf 12282388627) (lf 12282388627)) (lf 130857656139978) (lf 125351037141003)) (node (node (lf 10134659219) (lf 9371972910223507357750) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833775) (lf 1071965570348023878) (lf 140200551833775) (lf 140200551833775)) (lf 16577781943) (lf 1026920777309929496)) (node (node (lf 12819095707) (lf 139646433230934) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 3359031) (lf 864791188308672540)) (node (node (lf 1515657) (lf 8191291192222633558024) (lf 1515657) (lf 1515657)) (lf 1558297154224275482) (lf 3359103) (lf 7084360466799689891884))) (node (node (node (lf 1630343) (lf 1080962874132316212) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 792723700276658212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 132507192090831) (lf 126452897726560)) (node (node (lf 83418980840616371454885892) (lf 1116998268757917760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 13624729795) (lf 140204243271902) (lf 128649974677528)) (node (node (lf 2617548835) (lf 1117024657037197402) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3490135) (lf 1035933474257109020)) (node (node (lf 26941055082509) (lf 7674521155976508391444) (lf 26941055082509) (lf 26941055082509)) (lf 53332287299617) (lf 98965106622492) (lf 9371765739143089799212))) (node (node (node (lf 774698310208405636) (lf 9150611980239078457396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711688377) (lf 855785096081817648) (lf 16711688377) (lf 16711688377)) (lf 202317723713616) (lf 5637373976)) (node (node (lf 48929945346069) (lf 126450683002964) (lf 48929945346069) (lf 48929945346069)) (lf 126457663250566) (lf 3195149) (lf 131948912312344)) (node (node (lf 10773348923200854310916) (lf 9372063010803357253738) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12544182333624451366932) (lf 3457381) (lf 126450683002908)) (node (node (lf 16040468655) (lf 882786896731209748) (lf 16040468655) (lf 16040468655)) (lf 1876069) (lf 131948911755275) (lf 1116987273641623596)))) (node (node (node (node (lf 1204363) (lf 8486322028001467220020) (lf 1204363) (lf 1204363)) (node (lf 12953460881) (lf 1071939182068957206) (lf 12953460881) (lf 12953460881)) (lf 1974501) (lf 1116991672963498036)) (node (node (lf 3288473609) (lf 1026920777310191670) (lf 3288473609) (lf 3288473609)) (node (lf 12953575607) (lf 1071971072872398928) (lf 12953575607) (lf 12953575607)) (lf 8121147447) (lf 98961684070424)) (node (node (lf 2214846491) (lf 1080992560946430036) (lf 2214846491) (lf 2214846491)) (lf 14027415749) (lf 3211559) (lf 819754091852234780)) (node (node (lf 15503646887) (lf 936849886690279432) (lf 15503646887) (lf 15503646887)) (lf 66526426882073) (lf 3473779) (lf 1144039658134208540))) (node (node (node (lf 13221601413) (lf 98962489638964) (lf 13221601413) (lf 13221601413)) (node (lf 3557187605) (lf 936849888300892192) (lf 3557187605) (lf 3557187605)) (lf 1957999) (lf 9060483158)) (node (node (lf 10403111059) (lf 105558888316992) (lf 10403111059) (lf 10403111059)) (lf 4362592305) (lf 25233924214) (lf 105558888153112)) (node (node (lf 14966841503) (lf 1144039658134208598) (lf 14966841503) (lf 14966841503)) (lf 7449731147) (lf 3457353) (lf 100062001020956)) (node (node (lf 11745468587) (lf 7305604284502109274124) (lf 11745468587) (lf 11745468587)) (lf 53332690034775) (lf 3473791) (lf 810742497369554988))) (node (node (node (lf 106507) (lf 1026919677798596660) (lf 106507) (lf 106507)) (node (lf 9076653869361651925158) (lf 936838888352776228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140203907735727) (lf 1035953265466703883)) (node (node (lf 12080816260) (lf 1053947873035288640) (lf 12080816260) (lf 12080816260)) (lf 55531042021443) (lf 3162371) (lf 6040502296)) (node (node (lf 6644097059) (lf 1144040757645852768) (lf 6644097059) (lf 6644097059)) (lf 16174948497) (lf 3473755) (lf 1144019866924613660)) (node (node (lf 792728653582860428) (lf 720657310145576980) (lf 792728653582860428) (lf 792728653582860428)) (lf 1859683) (lf 105557411463179) (lf 864785692898099244))) (node (node (node (lf 1187975) (lf 9371981916323250487348) (lf 1187975) (lf 1187975)) (node (lf 12013887643) (lf 882802289893998640) (lf 12013887643) (lf 12013887643)) (lf 16174948529) (lf 128649974218776)) (node (node (lf 18143619751945) (lf 139646433149012) (lf 18143619751945) (lf 18143619751945)) (lf 4765294601) (lf 3244303) (lf 1144040757645852696)) (node (node (lf 125906229436579) (lf 666607517547266056) (lf 125906229436579) (lf 125906229436579)) (lf 48934106488855) (lf 3424615) (lf 139646433148956)) (node (node (lf 12819226791) (lf 936830092259754004) (lf 12819226791) (lf 12819226791)) (lf 15369543845) (lf 94563637493771) (lf 1053936877918928940))))) (node (node (node (node (node (lf 286725) (lf 8855473077860397006892) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 738672808166719510) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13208400242012121219142) (lf 864790093561856052)) (node (node (lf 1433735) (lf 864791189650931766) (lf 1433735) (lf 1433735)) (node (lf 532533) (lf 936853188446388286) (lf 532533) (lf 532533)) (lf 811059) (lf 864785690750451736)) (node (node (lf 1269787) (lf 128649974775892) (lf 1269787) (lf 1269787)) (lf 5436383241) (lf 3227927) (lf 864785690750451740)) (node (node (lf 15369412773) (lf 8191029983444245594120) (lf 15369412773) (lf 15369412773)) (lf 103367511432038939215052822) (lf 3506539) (lf 131948912263196))) (node (node (node (lf 872488965) (lf 864790090273521716) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 891813891624452122) (lf 3691405331) (lf 3691405331)) (lf 61030076604459) (lf 100064618610742)) (node (node (lf 11879456909) (lf 1116992771199811638) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117039) (lf 936853182003937342) (lf 140200686117039) (lf 140200686117039)) (lf 7986798647) (lf 1035926877187244056)) (node (node (lf 6375596055) (lf 125351037190230) (lf 6375596055) (lf 6375596055)) (lf 1663117) (lf 3244331) (lf 98962489376796)) (node (node (lf 11879620745) (lf 7305793433487435923464) (lf 11879620745) (lf 11879620745)) (lf 5973385241) (lf 3424633) (lf 1080992560946429980))) (node (node (node (lf 73735) (lf 1116991671688134708) (lf 73735) (lf 73735)) (node (lf 101167217918100) (lf 882793493800976416) (lf 101167217918100) (lf 101167217918100)) (lf 69826572574767) (lf 136348502523990)) (node (node (lf 46732801122323) (lf 1080969471202066496) (lf 46732801122323) (lf 46732801122323)) (lf 106115624272048) (lf 69826438225983) (lf 1080969471201902616)) (node (node (lf 53330676293657) (lf 1117024657037197398) (lf 53330676293657) (lf 53330676293657)) (lf 14027448519) (lf 3424597) (lf 1116992771199516700)) (node (node (lf 8633859947400709554314) (lf 828759097855049740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 69825364451415) (lf 9060401176) (lf 9150395803058917769260))) (node (node (node (lf 1269899) (lf 1026919677798645812) (lf 1269899) (lf 1269899)) (node (lf 12416639157) (lf 882796792335859750) (lf 12416639157) (lf 12416639157)) (lf 140203773485231) (lf 1117019160485757030)) (node (node (lf 819742003734659206) (lf 9150620994035402981440) (lf 819742003734659206) (lf 819742003734659206)) (lf 1630279) (lf 3514795) (lf 139646433148952)) (node (node (lf 55528357404707) (lf 9150639028225121796196) (lf 55528357404707) (lf 55528357404707)) (lf 5704933395) (lf 3440993) (lf 126450682986524)) (node (node (lf 3288719403) (lf 882806691967041556) (lf 3288719403) (lf 3288719403)) (lf 7181492323) (lf 6442680331) (lf 9150449846254446313516)))) (node (node (node (node (lf 1138821) (lf 9150666019036560490540) (lf 1138821) (lf 1138821)) (node (lf 16174686383) (lf 936849887629803542) (lf 16174686383) (lf 16174686383)) (lf 16040911047) (lf 98965375418420)) (node (node (lf 1695919) (lf 9150449851752004452406) (lf 1695919) (lf 1695919)) (node (lf 434205) (lf 1071964475802632260) (lf 434205) (lf 434205)) (lf 2023603) (lf 1026915279751708696)) (node (node (lf 18143888236565) (lf 1080989262411497556) (lf 18143888236565) (lf 18143888236565)) (lf 1477229061658427400) (lf 3244315) (lf 94564442800156)) (node (node (lf 1368103) (lf 720650713075810312) (lf 1368103) (lf 1368103)) (lf 66526426882133) (lf 3375473) (lf 126450683084828))) (node (node (node (lf 4630683653) (lf 8486367063997741006900) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 7305649331493499338784) (lf 12148170899) (lf 12148170899)) (lf 1630361895557480490) (lf 1116998268757737483)) (node (node (lf 1543675923) (lf 8486529194683838267446) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 1071964470836396100) (lf 17114325175) (lf 17114325175)) (lf 16712130743) (lf 1144013269854748696)) (node (node (lf 12819112095) (lf 125351037239382) (lf 12819112095) (lf 12819112095)) (lf 1613965) (lf 3244337) (lf 1080962874132037660)) (node (node (lf 1351817) (lf 891787498916200456) (lf 1351817) (lf 1351817)) (lf 66526963769369) (lf 3187075) (lf 1144046255204073500))) (node (node (node (lf 1122439) (lf 1026919677798563892) (lf 1122439) (lf 1122439)) (node (lf 30239992635415) (lf 936836689329520672) (lf 30239992635415) (lf 30239992635415)) (lf 110621361578709332299202606) (lf 136347495645195)) (node (node (lf 46732801187861) (lf 1035933474257289280) (lf 46732801187861) (lf 46732801187861)) (lf 5033730115) (lf 140204310388959) (lf 6443139096)) (node (node (lf 12886220958) (lf 1117018059967332442) (lf 12886220958) (lf 12886220958)) (lf 14966972619) (lf 3359063) (lf 105559156588572)) (node (node (lf 26941055131661) (lf 7305793435686459179020) (lf 26941055131661) (lf 26941055131661)) (lf 139652943691934) (lf 136348502523928) (lf 819749695953223724))) (node (node (node (lf 9887652990688889487364) (lf 1116991671688233012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953526453) (lf 7305703380186586021930) (lf 12953526453) (lf 12953526453)) (lf 9372026984762097385646) (lf 94560953008152)) (node (node (lf 819742003734659206) (lf 6040502356) (lf 819742003734659206) (lf 819742003734659206)) (lf 6912925767) (lf 3227913) (lf 125351037239320)) (node (node (lf 55528894275589) (lf 9372026979807314968678) (lf 55528894275589) (lf 55528894275589)) (lf 46734814781461) (lf 3375461) (lf 139646433132572)) (node (node (lf 4228243495) (lf 1071957876316946452) (lf 4228243495) (lf 4228243495)) (lf 15772475619) (lf 128649974218759) (lf 1035922479140995116)))) (node (node (node (node (lf 1204359) (lf 819754093999734836) (lf 1204359) (lf 1204359)) (node (lf 106114751766673) (lf 7674737329858134196246) (lf 106114751766673) (lf 106114751766673)) (lf 1974503) (lf 1053941278180196404)) (node (node (lf 3288473613) (lf 1053942375477051446) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956079) (lf 1071965575314260038) (lf 69823350956079) (lf 69823350956079)) (lf 8523817079) (lf 1144008871808172056)) (node (node (lf 18143888187405) (lf 1080990361923141716) (lf 18143888187405) (lf 18143888187405)) (lf 12175328513094792527882) (lf 3195173) (lf 1080958476085461020)) (node (node (lf 10847144907794593103878) (lf 792708307113869320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332287348761) (lf 3482023) (lf 139646433230876))) (node (node (node (lf 11074084997) (lf 9371810779537410097204) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 7305676353091263610912) (lf 1466531) (lf 1466531)) (lf 130857656139946) (lf 126450682986507)) (node (node (lf 10403094675) (lf 9371981917422762115126) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833759) (lf 999913472794493008) (lf 140200551833759) (lf 140200551833759)) (lf 1144050661371723958) (lf 1035927976698888216)) (node (node (lf 14966579355) (lf 1035953265466703958) (lf 14966579355) (lf 14966579355)) (lf 6376005711) (lf 3522881) (lf 100061195714588)) (node (node (lf 828759099600830600) (lf 999873890375893000) (lf 828759099600830600) (lf 828759099600830600)) (lf 1558295504352788506) (lf 3383707) (lf 810742496564248620))) (node (node (node (lf 9739988966106397196292) (lf 1116991671688151092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512780695877238806) (lf 101166076330020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 132507192090799) (lf 126450683084811)) (node (node (lf 10000416900) (lf 1080969471202115648) (lf 10000416900) (lf 10000416900)) (lf 1613893) (lf 140204243271870) (lf 131948912214040)) (node (node (lf 2885984291) (lf 1144046255204073562) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 3359067) (lf 1053947873035026460)) (node (node (lf 11068262641749675245580) (lf 7231817312605183361044) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1585320401457315920) (lf 98959536390155) (lf 864785692092792876))) (node (node (node (lf 385041) (lf 9371972909123995729972) (lf 385041) (lf 385041)) (node (lf 1116998273120780468) (lf 936849889374634032) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 202317723713584) (lf 6040027160)) (node (node (lf 18143619768329) (lf 128649974693972) (lf 18143619768329) (lf 18143619768329)) (lf 1035941177349128326) (lf 3244301) (lf 139646433230872)) (node (node (lf 10773348927598900822020) (lf 9372063014101892137072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1531272257522401300) (lf 3506533) (lf 128649974693916)) (node (node (lf 11745452199) (lf 8781532965983954173972) (lf 11745452199) (lf 11745452199)) (lf 195719848542276) (lf 136348770959388) (lf 1144008871808499756)))) (node (node (node (node (lf 1335435) (lf 8633895980591412068404) (lf 1335435) (lf 1335435)) (node (lf 16174817457) (lf 7305631313796454940698) (lf 16174817457) (lf 16174817457)) (lf 2040037) (lf 864791193073483830)) (node (node (lf 3288604689) (lf 1035927976699150390) (lf 3288604689) (lf 3288604689)) (node (lf 12953575599) (lf 122058139484248) (lf 12953575599) (lf 12953575599)) (lf 8523800679) (lf 98961818288152)) (node (node (lf 2214846487) (lf 1117021358502264916) (lf 2214846487) (lf 2214846487)) (lf 1712331) (lf 3227943) (lf 864790088797028380)) (node (node (lf 8486322024707295297670) (lf 101164197281800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510288981) (lf 3506547) (lf 1053968763756265500))) (node (node (node (lf 11074183301) (lf 1026919677798547508) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 101165807894560) (lf 3557072917) (lf 3557072917)) (lf 62129856929895) (lf 125351037157387)) (node (node (lf 12013723795) (lf 105559559405632) (lf 12013723795) (lf 12013723795)) (lf 4362477601) (lf 206716307161176) (lf 105559559241752)) (node (node (lf 1318945) (lf 1053968763756265558) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 3244363) (lf 1026920777309929500)) (node (node (lf 11611234467) (lf 7305631306099873546252) (lf 11611234467) (lf 11611234467)) (lf 69825498701915) (lf 3506559) (lf 8412526040109193527340))) (node (node (node (lf 221195) (lf 1053941275965472820) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 891813892429758502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140203773485287) (lf 1080989262411497483)) (node (node (lf 47830433718291) (lf 1116998268757999680) (lf 47830433718291) (lf 47830433718291)) (lf 6778691653) (lf 3195139) (lf 6443155480)) (node (node (lf 11476967587) (lf 1117021358502264928) (lf 11476967587) (lf 11476967587)) (lf 131955422773392) (lf 3490139) (lf 5772050460)) (node (node (lf 96768634470564) (lf 7231871355800711905300) (lf 96768634470564) (lf 96768634470564)) (lf 6913040483) (lf 9060384796) (lf 8412580083304722071596))) (node (node (node (lf 1302673) (lf 8855491096656953032756) (lf 1302673) (lf 1302673)) (node (lf 12752142506) (lf 7674737344151785357360) (lf 12752142506) (lf 12752142506)) (lf 132507124760752) (lf 131948911755288)) (node (node (lf 48930482233353) (lf 6443188308) (lf 48930482233353) (lf 48930482233353)) (lf 5973352519) (lf 3293455) (lf 1117024657037197336)) (node (node (lf 12148121765) (lf 828744803935240200) (lf 12148121765) (lf 12148121765)) (lf 52232641372183) (lf 3457383) (lf 6443188252)) (node (node (lf 16040583343) (lf 7305604289999667413014) (lf 16040583343) (lf 16040583343)) (lf 125909249589412) (lf 94563771711499) (lf 1080958476085805100))))) (node (node (node (node (node (lf 286739) (lf 9150620983040286703660) (lf 286739) (lf 286739)) (node (lf 11216124826914795126800) (lf 747680007421476886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13208400242012121219110) (lf 864790088797028363)) (node (node (lf 1695879) (lf 864791189785149494) (lf 1695879) (lf 1695879)) (node (lf 532525) (lf 891820490707484740) (lf 532525) (lf 532525)) (lf 679987) (lf 94563637493784)) (node (node (lf 10404098780955983101962) (lf 136347495694420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 5973254153) (lf 3293463) (lf 94563637493788)) (node (node (lf 125906229502117) (lf 5903651732698609958920) (lf 125906229502117) (lf 125906229502117)) (lf 103367511432038389123694614) (lf 3539307) (lf 136347495645212))) (node (node (node (lf 1409359877) (lf 864790090541957172) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 7305793443383040573466) (lf 12282405043) (lf 12282405043)) (lf 1630363545429098570) (lf 1035927976698888203)) (node (node (lf 10805715081) (lf 1026920777310273590) (lf 10805715081) (lf 10805715081)) (node (lf 140200686117023) (lf 7674737355146901635140) (lf 140200686117023) (lf 140200686117023)) (lf 7986667575) (lf 1053941275965161496)) (node (node (lf 6375858207) (lf 128649974726742) (lf 6375858207) (lf 6375858207)) (lf 1712325) (lf 3391789) (lf 1026919677798285340)) (node (node (lf 1450149) (lf 7674728314962298044424) (lf 1450149) (lf 1450149)) (lf 66526426865689) (lf 3449251) (lf 1117021358502264860))) (node (node (node (lf 188423) (lf 1144013269855010868) (lf 188423) (lf 188423)) (node (lf 99517749035156) (lf 7453376406470775062560) (lf 99517749035156) (lf 99517749035156)) (lf 69826438324327) (lf 139646433148939)) (node (node (lf 29139004497941) (lf 1116998268757901376) (lf 29139004497941) (lf 29139004497941)) (lf 106115624272032) (lf 1720444884563640414) (lf 1116998268757737496)) (node (node (lf 87045020344130017658339344) (lf 1144046255204073558) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14966989007) (lf 3473749) (lf 1144014369366392860)) (node (node (lf 1417261) (lf 792710506137124876) (lf 1417261) (lf 1417261)) (lf 17047478478) (lf 9060483096) (lf 9371756731943835041836))) (node (node (node (lf 1400971) (lf 1035926877187604532) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 7674737338654227218470) (lf 12953526455) (lf 12953526455)) (lf 9372026984762366017742) (lf 1117019159478976523)) (node (node (lf 86871553228934) (lf 9150639008433912496192) (lf 86871553228934) (lf 86871553228934)) (lf 5839052867) (lf 3383707) (lf 6443188248)) (node (node (lf 55528894275619) (lf 9150666049822886068324) (lf 55528894275619) (lf 55528894275619)) (lf 6107619411) (lf 3473761) (lf 128649974677532)) (node (node (lf 3288719399) (lf 891813891221798932) (lf 3288719399) (lf 3288719399)) (lf 15504023779) (lf 125353386082332) (lf 9371810775139363586092)))) (node (node (node (node (lf 1204357) (lf 9372062976718496792620) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 101165136805910) (lf 12953460909) (lf 12953460909)) (lf 16577781959) (lf 1026919677798285323)) (node (node (lf 7600842271574581133446) (lf 100061330178102) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 368669) (lf 936857586492899398) (lf 368669) (lf 368669)) (lf 1859763) (lf 1053936877918584856)) (node (node (lf 2214830107) (lf 1117018059967332436) (lf 2214830107) (lf 2214830107)) (lf 1477229061658411016) (lf 3522845) (lf 1026915279751708700)) (node (node (lf 30239724199971) (lf 738665111585325064) (lf 30239724199971) (lf 30239724199971)) (lf 48934106603545) (lf 3408241) (lf 128649974775836))) (node (node (node (lf 4630814725) (lf 8633941016587685855284) (lf 4630814725) (lf 4630814725)) (node (lf 1499315) (lf 738678305724858400) (lf 1499315) (lf 1499315)) (lf 13355938164155175485482) (lf 9060401236)) (node (node (lf 1812111379) (lf 8634103147273783115830) (lf 1812111379) (lf 1812111379)) (node (lf 17114325167) (lf 936857580050448454) (lf 17114325167) (lf 17114325167)) (lf 17114783975) (lf 864791188308672536)) (node (node (lf 14966595743) (lf 131948912312406) (lf 14966595743) (lf 14966595743)) (lf 114362766885004) (lf 3309873) (lf 1116991671687872540)) (node (node (lf 1515697) (lf 8191246156226359771144) (lf 1515697) (lf 1515697)) (lf 8120901657) (lf 3219847) (lf 1144050653250650140))) (node (node (node (lf 1237127) (lf 1035926877187522612) (lf 1237127) (lf 1237127)) (node (lf 34638307581975) (lf 1071944679627096096) (lf 34638307581975) (lf 34638307581975)) (lf 132507192090855) (lf 139646433181707)) (node (node (lf 46732801122309) (lf 1053947873035206720) (lf 46732801122309) (lf 46732801122309)) (lf 5033746499) (lf 140204310388927) (lf 125351037141016)) (node (node (lf 105563922088080) (lf 1144039658134208602) (lf 105563922088080) (lf 105563922088080)) (lf 16040714443) (lf 3408215) (lf 105559559241756)) (node (node (lf 24741897609229) (lf 7674737324360576057356) (lf 24741897609229) (lf 24741897609229)) (lf 53332690018337) (lf 136347495104523) (lf 8412535047308448284716))) (node (node (node (lf 11611021453) (lf 1144013269855109172) (lf 11611021453) (lf 11611021453)) (node (lf 136902151184565) (lf 792726998811541546) (lf 136902151184565) (lf 136902151184565)) (lf 1974385) (lf 98959536390168)) (node (node (lf 18143619768341) (lf 6443155540) (lf 18143619768341) (lf 18143619768341)) (lf 113263053914246) (lf 3293449) (lf 126450683084824)) (node (node (lf 10773132750418740527108) (lf 9372063008604333998182) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1531272257522516036) (lf 3391845) (lf 6443155484)) (node (node (lf 7449468967) (lf 7674701299961603538964) (lf 7449468967) (lf 7449468967)) (lf 15772442819) (lf 128649974218763) (lf 1053936877918912556)))) (node (node (node (node (lf 1335431) (lf 819754094670823476) (lf 1335431) (lf 1335431)) (node (lf 132504104607917) (lf 891795195497594902) (lf 132504104607917) (lf 132504104607917)) (lf 2040039) (lf 1080962874132037643)) (node (node (lf 5435957261) (lf 1080963973643927606) (lf 5435957261) (lf 5435957261)) (node (lf 69823216672815) (lf 111063023157322) (lf 69823216672815) (lf 69823216672815)) (lf 8121147495) (lf 819754091852234776)) (node (node (lf 2214830101) (lf 1117019159478976596) (lf 2214830101) (lf 2214830101)) (lf 15772278987) (lf 3227941) (lf 1116987273641295900)) (node (node (lf 10847144912192639614982) (lf 882806691161735176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8120901719) (lf 3359091) (lf 1080989262411497500))) (node (node (node (lf 10000375941) (lf 98961818550324) (lf 10000375941) (lf 10000375941)) (node (lf 1466515) (lf 7305703374689027883040) (lf 1466515) (lf 1466515)) (lf 130857655943338) (lf 131950455947348)) (node (node (lf 12013707411) (lf 9150666024534118629430) (lf 12013707411) (lf 12013707411)) (node (lf 9371810785588483047582) (lf 1071978764487606360) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2039929) (lf 1053942375476805656)) (node (node (lf 12819095703) (lf 1053967664244621398) (lf 12819095703) (lf 12819095703)) (lf 7449747535) (lf 3547567) (lf 100061329932316)) (node (node (lf 1400875) (lf 1071931485487562760) (lf 1400875) (lf 1400875)) (lf 12765570287405265141786) (lf 3408255) (lf 810742496698466348))) (node (node (node (lf 79174032212100) (lf 1144013269855027252) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015777091735) (lf 855774095059959844) (lf 105015777091735) (lf 105015777091735)) (lf 140203907735783) (lf 136348502524000)) (node (node (lf 12080816274) (lf 1116998268757950528) (lf 12080816274) (lf 12080816274)) (lf 5704818755) (lf 140204243140798) (lf 136347495596056)) (node (node (lf 2886000675) (lf 1117018059967332448) (lf 2886000675) (lf 2886000675)) (lf 7584096337) (lf 3391835) (lf 1080969471201902620)) (node (node (lf 97318390292621) (lf 7305631310497920057364) (lf 97318390292621) (lf 97318390292621)) (lf 1585320401457315872) (lf 98965375057948) (lf 864785692227010604))) (node (node (node (lf 647215) (lf 8634112153373526245428) (lf 647215) (lf 647215)) (node (lf 12819259547) (lf 7305766433879904206896) (lf 12819259547) (lf 12819259547)) (lf 202317723467824) (lf 125351036682264)) (node (node (lf 48930482233367) (lf 131948912230484) (lf 48930482233367) (lf 48930482233367)) (lf 5436399685) (lf 3293453) (lf 1080989262411497496)) (node (node (lf 10773348927599370608644) (lf 828743704423596040) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 52232775721031) (lf 3359079) (lf 131948912230428)) (node (node (lf 12819226795) (lf 7674737328758622568468) (lf 12819226795) (lf 12819226795)) (lf 195719848542244) (lf 139646432673799) (lf 1026915279752052780)))) (node (node (node (node (lf 1335443) (lf 8855256909476329340980) (lf 1335443) (lf 1335443)) (node (lf 16174686353) (lf 720660608680460314) (lf 16174686353) (lf 16174686353)) (lf 2040049) (lf 100061195714567)) (node (node (lf 5436219409) (lf 1053942375477067830) (lf 5436219409) (lf 5436219409)) (node (lf 12953575583) (lf 1071978769453793374) (lf 12953575583) (lf 12953575583)) (lf 8523800663) (lf 98962086723608)) (node (node (lf 6375612447) (lf 1144042956669141076) (lf 6375612447) (lf 6375612447)) (lf 14027415693) (lf 3309863) (lf 98961684070428)) (node (node (lf 1368229) (lf 999900281473581064) (lf 1368229) (lf 1368229)) (lf 66526963769429) (lf 3252619) (lf 1080990361923141660))) (node (node (node (lf 13221666949) (lf 1035926877187506228) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 7305766425083811184672) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69826572574827) (lf 126452897726550)) (node (node (lf 12013756563) (lf 1026926274868314176) (lf 12013756563) (lf 12013756563)) (lf 1441187619047604256) (lf 25233924184) (lf 1026926274868150296)) (node (node (lf 35736342732825) (lf 1080990361923141718) (lf 35736342732825) (lf 35736342732825)) (lf 7449731143) (lf 3293515) (lf 1035927976698888220)) (node (node (lf 15772000427) (lf 720652912099065868) (lf 15772000427) (lf 15772000427)) (lf 69825498701911) (lf 9059893259) (lf 8486313016404165951532))) (node (node (node (lf 352267) (lf 1080962874132348980) (lf 352267) (lf 352267)) (node (lf 9076653869361651826838) (lf 936849888703545382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407411994831) (lf 1144039658134208523)) (node (node (lf 47832447000599) (lf 8486529200181396406336) (lf 47832447000599) (lf 47832447000599)) (lf 15369543875) (lf 3227907) (lf 125351037157400)) (node (node (lf 11476983971) (lf 1117024657037197408) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 3318163) (lf 6040485916)) (node (node (lf 96768634470540) (lf 7674593213570546450452) (lf 96768634470540) (lf 96768634470540)) (lf 7181475939) (lf 6040027143) (lf 8486367059599694495788))) (node (node (node (lf 1433745) (lf 9150639001836842729524) (lf 1433745) (lf 1433745)) (node (lf 12752142490) (lf 936845485422542896) (lf 12752142490) (lf 12752142490)) (lf 974947) (lf 136347495137304)) (node (node (lf 10330573015638421454868) (lf 131948912263252) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 5436399625) (lf 3195157) (lf 1144050653250650136)) (node (node (lf 11611185285) (lf 7305586267904576503816) (lf 11611185285) (lf 11611185285)) (lf 103367511432038939215151174) (lf 3391851) (lf 125351037190172)) (node (node (lf 1450033) (lf 828750302432985110) (lf 1450033) (lf 1450033)) (lf 1892455) (lf 94564040146955) (lf 1116987273641639980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371981911925203976236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 792716003695263766) (lf 11879702701) (lf 11879702701)) (lf 13208400238163494748198) (lf 98961684070411)) (node (node (lf 1433759) (lf 8412580088802280210486) (lf 1433759) (lf 1433759)) (node (lf 532509) (lf 936856486981271620) (lf 532509) (lf 532509)) (lf 1666396739890462770) (lf 94563771711512)) (node (node (lf 10671579283) (lf 139646433230932) (lf 10671579283) (lf 10671579283)) (lf 5973352457) (lf 3490073) (lf 94563771711516)) (node (node (lf 125905692565637) (lf 828750301493461000) (lf 125905692565637) (lf 125905692565637)) (lf 53332287348821) (lf 3162479) (lf 139646433181724))) (node (node (node (lf 2483101701) (lf 864790090944610356) (lf 2483101701) (lf 2483101701)) (node (lf 1482931) (lf 7453376403172240179226) (lf 1482931) (lf 1482931)) (lf 1630363545429098538) (lf 1035933474257109003)) (node (node (lf 11879587985) (lf 1080963973644025910) (lf 11879587985) (lf 11879587985)) (node (lf 12819292335) (lf 891820484265033796) (lf 12819292335) (lf 12819292335)) (lf 17114800375) (lf 1080962874132037656)) (node (node (lf 10805829787) (lf 131948912263254) (lf 10805829787) (lf 10805829787)) (lf 14027366541) (lf 3178801) (lf 1035926877187244060)) (node (node (lf 12416491657) (lf 882780299661443080) (lf 12416491657) (lf 12416491657)) (lf 8120967257) (lf 3473785) (lf 1144042956669141020))) (node (node (node (lf 319495) (lf 98962087002164) (lf 319495) (lf 319495)) (node (lf 101167217803412) (lf 7674737335355692335136) (lf 101167217803412) (lf 101167217803412)) (lf 61030076833839) (lf 125351037190155)) (node (node (lf 46731190542357) (lf 1144019866924777536) (lf 46731190542357) (lf 46731190542357)) (lf 106115624206496) (lf 1720444884563640382) (lf 5772050456)) (node (node (lf 87046200935750735069642768) (lf 125351037239386) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16040730831) (lf 3490133) (lf 105558753935388)) (node (node (lf 26941055131685) (lf 936849886958714892) (lf 26941055131685) (lf 26941055131685)) (lf 14966964382) (lf 126452897726488) (lf 7084369473998944649260))) (node (node (node (lf 1663115) (lf 1053941275965521972) (lf 1663115) (lf 1663115)) (node (lf 136902151184567) (lf 891803991590617126) (lf 136902151184567) (lf 136902151184567)) (lf 9372026984762366017710) (lf 1144040757645852683)) (node (node (lf 100065692762246) (lf 9150666030031676768320) (lf 100065692762246) (lf 100065692762246)) (lf 5839118407) (lf 3178761) (lf 136347495645208)) (node (node (lf 55528894341157) (lf 9150639029324633423974) (lf 55528894341157) (lf 55528894341157)) (lf 5839151123) (lf 3490145) (lf 131948912214044)) (node (node (lf 3154468903) (lf 936849887495585812) (lf 3154468903) (lf 3154468903)) (lf 15772459235) (lf 125351036682251) (lf 94563772039212)))) (node (node (node (node (lf 1335429) (lf 7084369478396991160372) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 7305793441184017317910) (lf 11879686289) (lf 11879686289)) (lf 1892581) (lf 1035926877187244043)) (node (node (lf 1140957193) (lf 1026920777310175286) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 108863999901766) (lf 1564735) (lf 1564735)) (lf 135255098540210) (lf 1080958476085461016)) (node (node (lf 15944730714125) (lf 1144039658134208596) (lf 15944730714125) (lf 15944730714125)) (lf 1663051) (lf 3244321) (lf 1035922479140667420)) (node (node (lf 56628540203047) (lf 747672310840082440) (lf 56628540203047) (lf 56628540203047)) (lf 6510288983) (lf 3441009) (lf 131948912312348))) (node (node (node (lf 9463472261) (lf 8855301945472603127860) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 7305658338692754096160) (lf 12282388643) (lf 12282388643)) (lf 131407411962059) (lf 9060483156)) (node (node (lf 1812127763) (lf 8855464076158700388406) (lf 1812127763) (lf 1812127763)) (node (lf 17114325151) (lf 999907975236354118) (lf 17114325151) (lf 17114325151)) (lf 17114783927) (lf 100061195714584)) (node (node (lf 10671579287) (lf 136347495694422) (lf 10671579287) (lf 10671579287)) (lf 1695823) (lf 3391797) (lf 1144013269854748700)) (node (node (lf 1450121) (lf 936823495189987336) (lf 1450121) (lf 1450121)) (lf 1558297154224275530) (lf 3416479) (lf 6715425585324827770924))) (node (node (node (lf 1368199) (lf 1053941275965440052) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578662) (lf 765702102512386084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140203907735787) (lf 125353386082400)) (node (node (lf 83418980732527781374738436) (lf 1080969471202082880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13356277955) (lf 140203773386943) (lf 126450682986520)) (node (node (lf 12886220944) (lf 1117021358502264922) (lf 12886220944) (lf 12886220944)) (lf 16040714439) (lf 3424599) (lf 1026926274868150300)) (node (node (lf 3288703013) (lf 7231799298206673846292) (lf 3288703013) (lf 3288703013)) (lf 53332689952801) (lf 98959536390151) (lf 9150404810258172526636))) (node (node (node (lf 11610988677) (lf 8855464075059188760628) (lf 11610988677) (lf 11610988677)) (node (lf 16711622837) (lf 7674737340853250474026) (lf 16711622837) (lf 16711622837)) (lf 62129856716849) (lf 105557411463192)) (node (node (lf 13745439023113) (lf 125351037157460) (lf 13745439023113) (lf 13745439023113)) (lf 126457193447558) (lf 3178765) (lf 128649974775832)) (node (node (lf 10773348927599370608674) (lf 9150666053121420951658) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1531272257522515988) (lf 3424613) (lf 125351037157404)) (node (node (lf 11879702699) (lf 7453367392674450538516) (lf 11879702699) (lf 11879702699)) (lf 8634112179769926238370) (lf 131948911755271) (lf 1080958476085788716)))) (node (node (node (node (lf 1597575) (lf 8412535051706494795828) (lf 1597575) (lf 1597575)) (node (lf 132503030833297) (lf 936831191771381782) (lf 132503030833297) (lf 132503030833297)) (lf 16712081637) (lf 1116991671687872523)) (node (node (lf 2214731785) (lf 1116992771199762486) (lf 2214731785) (lf 2214731785)) (node (lf 69823216672799) (lf 114361558040656) (lf 69823216672799) (lf 69823216672799)) (lf 8121147479) (lf 864790088797028376)) (node (node (lf 10477894764999764770828) (lf 1144040757645852756) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 15772246211) (lf 3162407) (lf 1144008871808172060)) (node (node (lf 11745419427) (lf 891813890416492552) (lf 11745419427) (lf 11745419427)) (lf 5973401625) (lf 3391859) (lf 1117018059967332380))) (node (node (node (lf 11074117765) (lf 98962086985780) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 891813892027105312) (lf 1482805) (lf 1482805)) (lf 129207784521898) (lf 136347495596043)) (node (node (lf 14161191059) (lf 9372026953419035902006) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 206716307161176) (lf 105558753935384)) (node (node (lf 14966579351) (lf 1117018059967332438) (lf 14966579351) (lf 14966579351)) (lf 5302214727) (lf 3408201) (lf 100061598367772)) (node (node (lf 10994466657705893576714) (lf 675616915825278988) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1826911) (lf 3441023) (lf 810742496966901804))) (node (node (node (lf 1138699) (lf 98962489688116) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 7674737337554715590692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140203907735759) (lf 136347495694347)) (node (node (lf 98966046916740) (lf 1026926274868412480) (lf 98966046916740) (lf 98966046916740)) (lf 6778560579) (lf 140203706269886) (lf 139646433132568)) (node (node (lf 3422871587) (lf 1144039658134208608) (lf 3422871587) (lf 3422871587)) (lf 16174948559) (lf 3440987) (lf 1116998268757737500)) (node (node (lf 97318390243469) (lf 7674566191972782178324) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401054597152) (lf 105562176487452) (lf 864785692495446060))) (node (node (node (lf 81605370723245044590002182) (lf 9150620987438333214772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819194011) (lf 855780692129726512) (lf 12819194011) (lf 12819194011)) (lf 16175194321) (lf 126450682527768)) (node (node (lf 48929945346057) (lf 136347495612500) (lf 48929945346057) (lf 48929945346057)) (lf 5973270597) (lf 3162383) (lf 1144039658134208536)) (node (node (lf 11611185315) (lf 7305577260705321746440) (lf 11611185315) (lf 11611185315)) (lf 52232775720983) (lf 3408231) (lf 136347495612444)) (node (node (lf 16040452267) (lf 891794095985967124) (lf 16040452267) (lf 16040452267)) (lf 15369789637) (lf 139646432673803) (lf 1035922479141011500)))) (node (node (node (node (lf 1597587) (lf 9371765743541136310324) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 7305658335394219212826) (lf 1466419) (lf 1466419)) (lf 136355549855972) (lf 100061195714571)) (node (node (lf 9731940489) (lf 1080963973643943990) (lf 9731940489) (lf 9731940489)) (node (lf 17114341567) (lf 882809986475393086) (lf 17114341567) (lf 17114341567)) (lf 8523800631) (lf 98962489376792)) (node (node (lf 2080595991) (lf 1144046255204073556) (lf 2080595991) (lf 2080595991)) (lf 1663173) (lf 3162411) (lf 98961818288156)) (node (node (lf 1450151) (lf 1071957875511640072) (lf 1450151) (lf 1450151)) (lf 53332287332377) (lf 3375481) (lf 1117019159478976540))) (node (node (node (lf 13221798021) (lf 1053941275965423668) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 7305793446681575456800) (lf 101716973740181) (lf 101716973740181)) (lf 69826572574823) (lf 126450683002891)) (node (node (lf 14161240211) (lf 1035933474257272896) (lf 14161240211) (lf 14161240211)) (lf 106115691389089) (lf 16712122552) (lf 1035933474257109016)) (node (node (lf 53328528777241) (lf 1144040757645852758) (lf 53328528777241) (lf 53328528777241)) (lf 7449862223) (lf 3375445) (lf 1053942375476805660)) (node (node (lf 15772016811) (lf 738667310608580620) (lf 15772016811) (lf 15772016811)) (lf 69825498701903) (lf 9060401163) (lf 8633886968994110799916))) (node (node (node (lf 614411) (lf 1116991671688183860) (lf 614411) (lf 614411)) (node (lf 9076653868811560468630) (lf 101166210547750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407411994799) (lf 1053968763756265483)) (node (node (lf 84022336846697872777953286) (lf 9150611986836148224064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 15369543813) (lf 3318163) (lf 131948912230424)) (node (node (lf 8338730055520019054755) (lf 1144046255204073568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5839167571) (lf 3375457) (lf 6443139100)) (node (node (lf 95119165653132) (lf 7231889370199221420052) (lf 95119165653132) (lf 95119165653132)) (lf 6778806339) (lf 6040027147) (lf 8633941012189639344172))) (node (node (node (lf 1695889) (lf 9371999930721760002100) (lf 1695889) (lf 1695889)) (node (lf 12752076954) (lf 1071953475720118320) (lf 12752076954) (lf 12752076954)) (lf 974931) (lf 810742494416699416)) (node (node (lf 10330573011789929414664) (lf 136347495645268) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 5973270537) (lf 3227925) (lf 810742494416699420)) (node (node (lf 15369347237) (lf 7674521149379438624776) (lf 15369347237) (lf 15369347237)) (lf 103367511432038939215151126) (lf 3441003) (lf 126450683035676)) (node (node (lf 62126769446957) (lf 7305631311597431685142) (lf 62126769446957) (lf 62126769446957)) (lf 61029808365607) (lf 1035922479140667403) (lf 8486529189186280128556))))))
set_option maxRecDepth 524288 in
private def p15894 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb14164828f05320854312829d0cc2127c32f8b35887a131a32cc5e90c661994143828d05160a7431385ff0c1e197c1368227163609040c28658853b17a43198665050e0a3414586270bfe183c1368b35044e06f4121829d05022d3e0598108969b07d415a42d185a20bca5a5c48d07f52d261dd83d4968f089c1404b45896a107a5a1c5410ada0fcc240836c96830f0c1da4b3f830a091231fc227048918ce02f863f0b42155402d86328c7f156c333849309760e5431f4b3d837a0a02214c43d08512cee1f38430966f15841e94ae395c612ea2a1c05b00be16941b085430aad194e10d82c88ab7156c329464980be017421442178412085a2d9c4590119160e0de84328ab7016c02f85b30b06156c319c6490b4a18ca2d9cb370cbe16cc02f805d085210e4269829f0c4e0a1c2f44b39837a09ea59bc5e9166e0a1c3134b37853e17a459ac28d051617fc30781bd044e09ea599c21508f52c6e02f805d0b552c662d1857e8fc3083416145b38c7e129c33283910922016c32485af9656155c2d184ba8b5b0a7c26945ab87ba10aa2d2c361076513fe03080a1011905ce1f5843082430be417f8a7881bf048412680de81a313fc28a800702e603422cec2250481166e22784348b330ad411682808b2f0a74046459581a6036405a824088a311440464593813e1652267c351099d143e1f3843682e70b640b941478a1e051a267c4cf0b1307ec23544ef826a03a2019c0331595038e09a80e28233133c0fd82b4820b154424340af815e046408284ee8a1302a40a4425d8ace0f4a082c5090209095e12b848b04b914b6023852c8b0f046c58d457982362c62029c11b0b2d008e02c80228087010c029410580b604120c8c047032101ae02c806a8627017c1894195808e0652070c04501c1037e02280de8623017c188406980b201a20f9c7e103e515be2d285788a9f16942a745698b4a15ba292c5af0a49001e2ce80068a2b167428a44ff8b3a13fa27bc5ab09ed13662d584d88a6b16ac2c345338a6a14ca286c5350a19159e2b485668ab715a42ad45518ad215422a3c5690a8d16062c985808af7164c2bd45398b2614e22b8c5930ae113762d984dc8aeb16cc2ba455d8aba162226dc5ad09b5144e2d68512890f166c24345958b32121a26ec595090d001e26e800689b7136c00344d989b2001a0a2c0970086051258fc119163d066e027819a838701940e140eb809a03aa038c06100e1039602680e4817f018c05f410980c60422177c05105dd0bc602882f095a30b44568415d809e05720a2c14500a5038e02680e2963f016c056810b0209148605880e7809a039a281c099163d03a602680e880ab140c290402f805e012c02a42f380a20bca598c0a906b52cbe22784d68a1316ac2844b19815603b406f4193808e064a105c20b011915de201851d0aed085e10b808c89f3029c0a4407780ee13e40704b1582da0a0c1014005849a0012011c02300d513ae27585228b2f010c07980e089ef13dc03b452d962a064a28ec5af0b2e121a27ac4f50a391416021802700a5001602185050aba14740c8800500062c62282c04309da14142964b2d809a04dc07241458a1e0512595c36507720ec2594c3b912ad06de02e81b689eb157427a41d787762c3a01bc0610146075c01b4b27964e03140648764964f1b440658678874b0d841d28b0a89c7138c2a34b25892612e2591c5b50aab16bc2aa45a38b4a168a27dc4fb00ed2c862a885690b7515062d78540960712741de84c889c3028427045b18b6616c4581451f8b56147a28dc59d0a35143e28784eb8b3a13aa58fc047004a014a278c5ad09e1149e2938204963b2afc2b54b1787ea121c58b856a806f00dc03847a1887a1e82566c031159914b6029800101bd140e2d6852886830d0404644f98a06167427c44df89be14b2270c06109c114062d5850096370114013809701e6014c2c8c0770b22139a28bc5ab0a2d038e05880e29633037c02985010b56139a27ec5ad09f92c5e2d985948afb16bc2be4b158a3a01dc26f84fa9627080c293c0770a4e16462d584f689c300d4038409f89c2164202ac09f00a92b062498ac0962311542694b0f874e0d545734b0d86aa0f4a585c36f1613151c25d84e389c616a2272c4e50b612c1e09f83d4960b125425b4b0389261322297c5af0a5d1396272859f09752c0625082eb06f92bfe2558267097d2bde57b83d495fb124c25d4afb87aa0d7c2b185438a860dba57cc49f099114c62d9853095ef15042d7856095eb0e3c1758ab095e7037412845438b4a150a578c4a709a5141e27185068aa716cc2a94aef86fa2bb629f854b8b66152a575c4a507262ba606e837e95cf12dc572c3d315c7168c2d2856295c30e2456fc35f06d9056e13e828100ca056c0fa81c295bb0a7c13e4adb8296052409582c295b309ac1204ad780f601fc1e34ad580fe02240a442ed80a20bb2569c22704812b46028834905d90da605b8368959f04b41e34acd814a2b2e0258054829f02c4069414b829e01ec0a54ac9894e12fa563c34506b50f260f8846a878b0f2404483c4958b12e41fa8ac38b4215b62d7856c958312e4263859f157f16cc2d84abd892e0e6425d40bf817e042255dc49909752ae646182850fdd1f86143828d0fc107ce3aa82850e2505760ae81f303352ade1dc8365075d) (q (ReplayFast.packedGroup 6 0x147c13b834914dd02be00086430606161c05741eb80a207940f581e714ea09dc53540af821603e404b8051009e0134020810f143e288c4fd8a2502360c8451381ad00be0cc4510850303ca1642048c11b0c71004e3218001004a0214040807900a2004c1ad8329064a042408785db01220b6c20c85e48123014402689cb141e28940578090879f0f3c30d409182260244034437786ee193e1c7839504d21952321c04b00a22e044d546418cca11c231cc0f3028f051c021406b83a201aa317c5a7097918b61bd85c28b8f05440c845bf887e100a293c4e30979108e21f829116ad0f360f68997060a2a120f6c2ff05ee265200ac49709750006000832503da2e04028804b12f227dc17c89f0800300540288159067600041e68423155a29244ce83cf0b89108e028804d0b8e0c1c50983770c59000619d80010b8e0dd43164001809e013429382fd14d2285c52580f30002108a19dc08100f20522000c33b0082048c1bd85bf0132079427b807709ce000402145c9810a01e41ad863908da0e9c2e486428b630bf44fc415980a205642d882ff0c470bf454b45b1951e14a61838a8c8a4f0134025898b135e26041e7837b0c710f361db8051009a012c4c489ab079a25f41bb8638857f16c4592415980a2012c4cb899b05f626620a6c5130a51020e51f82fd148100560f6801500a2012c4bb808313ea0c1c4fb4083810600541a9808500f209a432a835b0832104c3278651029a0e5431c414d84d2195424a84b70b4e14e418482db0c5d00560ac82f90106005417e808100f2013c02689d113ce27742e280f313ae053415f826513da0934311415980962e044bc415782b2055c26e4449896e108626e859e86f30de42e140838096020c4dc897903db004c00480d28107186c0f682ff01061082211c1ad14f910860f682ff0c3609a4042807908420d6c2e5804d142e020403c80f30292292a210c1ed04d2104c33182eb0c850c6e5548477155507b613486410c3609a4040807900a2020c0f68149149107b6028804d142a03cc2e5408395ca12f200ac08500f20d6c23c8477064a27cc4f08099002a0c6c4f74015809e276c20081ed067a01344e7808500f20d6c236808301020104009801500be0b3422484210846277c0e181c50a4e047c08489d2937309a4320410f9372286c08789ba9373044c08589b88c6b12f42718ae08c3718d4183808501020f1c30d49d580a201344ff80ef13a919a624984c48c6b09a431a8641874e0e3c321463580a218d402589aa8c6b0d5413482fb05ea2dfc33484bd0b42150431a8ae10c812dee0a88b7a96ff0bd417e82fb0096005c4d345878102004c0844017802e002420c82e089f7013c025898f008226d42c381ed09f529660d6847a9367159c1ea49ad87b60fca31ec2270485172620e864085d303241b9426997020ba430d8b7f04e209a42e4461b80a2012c4d982fd155d17260408079029a01340258415083a17245c1899d1302262c30d80dd049a268408c85870c792676028804d05fa28540798a488b9317141aa85c88b8f0e6c1c486388b0f014402589b5080226aa174c9ad133a0214040807900a2013c026804b029a06b40d48415083a0d6c5c089af142e29a45568a59149629f407981e50b7a171c17485869707013c026804b131e28140798a3097032e041cb83a90c712e062e2838f0b8526b6138899c93070144026804b1366260c1bc89ac933b012c5bf899d16fe014454d82ff15212dfe0428081097e129c1e540f5933603d44bd4adb80f202141ad847915b52df6264825d84ba16ea30dc6230286186a5a5c29f058d2cde0c28b4b04812a1e54682f9150d2c065b78b36820b12840828b008abf0d7c58083d30a96157a23bc08500f211da5bdc1e50a5920ee116827c825f04bc072455d82a207b40c9453d895e134a224c3130892157429e46cd90761b3433a80c90ec11b3606280cb0d9920ee3508725018e20ea5bcc5a10ada0fca5bbc4ad09a12dd616d8b7387ba0fca5b8c4af054213525b7c39b16db0b6c5a14b6b8b1a11d25b4c3bb075d2a2e16181fd08e5267e545899f05f22a4a2b4c5690b1d2c462568b1088ef11dc1ad4b67957e131a5b2c48716c7151c1b644fb8896157427d4b6187ba0fd25afc39f16bb0d841b74af3894a2bca5adc35f071a0dba576c4a501ba0e34063837f15da0dba5acc06700ca166a4d8c17b03bd0ec61dd83b089b3113c23d43d1808e054426c43cd879a0f444d8416d82a205b25abc49b098d029e053812d01192d564f3830313c50d3e1a782f096a7238c142880496a3239c405c285101516c62d8859e96470d841d84b17958612e2406c80d050a23a232cc659011a018c14047ed91820a143f64afb9632109a333c4730ccb027c2d3466196460ec232fc3070606284232cc06503ea023203bc04500ed13ae27581b68c67072c1a4c155036d084e258848e83c7084c03681dc80ab078c1018055036d03ae09780b901d50b461a482d08c4f109c1478625836a09ea307c299045a09ea2ffc55b077a14fc55f84c48bd30e1c57d458587b60fd22adc35f070e0dba286c3db162d0a761ea826d8ace16ea08bc20d059103660bd824081ab036400680d480b3016402d855b0cce18cc33285e90cb216142c0850d0b720a1c146828b0c4e17fc307826d044e090c06081170276) (ReplayFast.packedGroup 6 0xa243e44913856a09ea475cb1716e520ee14287b290670b6c5ba8b630ae5186e1b0860386be24a22e1c5c305060a2c30d45d1851617422e1c5c30c0520c6144828b0e2120b6141874e8f870a2438447bf844211222e5c1990b951ec63d8828305121f923d8c7c5050a20ca3cac1c304f51646084859104fd1d563d9828d0e3916fe2df85728e070ef42624679851a1c9a331c28d0e49195617583950976169c2bd84028ca30f6c24a8ac48c9f088425184dc8aa3086c161433d8ace15442a3849d06be0ef419e46438962096a31cc2830e4918ce14487da843b0a143dd41f783ee09ea105c21d041518b625384d08c370a2438146038dfe0a1438d45ff892a12e22f6c353087211ea2f2c2890e29170e14385c28bb70a2438245d785060a243e945d185121c322e5c4b100f1172614687be8b8b0d741b745c3851a1ec22dfc54706e516f614187508b5b12bc26a459982fe076a2c8c1090b31025e04b84d48b0f08b4154827a8af301bc0ee45358ba60a1c302451f8506176226fc141027a1baa23cc4df08f105660ac874e8a0b0e9c1d686ea8a07022415a4501828219e227ecae307a913ee1de892284af099412b44f786aa0f5a27ac221047913c624f8291098d13b624c84b889d70f0c424400587c6125400244e78a8e15ca272c727050e20aa0f5c1eb0b6d138e242836e89bf0a2c141875688f31cb4143883087970f2c166447785161d9a233cb6d0b4111962d084bc86ef0ddc0f6411985161e52089c1130231112e2c684708843126c21f84c488030a2c3b543d185161e621e7c28b0f4d0de61bc891887970a2c141875486f72d544ba4379887e24421bbc28b05061d621bac43d088a244a1b6c3bb077a23aa1a4c36116d10cf61b6837d05ea0f4a01fc03f05c10cee155883a866f0eec15f432796120dca18dc43b122d0c66175840285cf0b6c57042e5841a0782166c72b050e20ba134c5810b72131a0f6c72f050e20ca0c3c2df030e0fea0f5c5a31649079e21f8b5683ab1c8c1438826831b0a2c3af416d85161dda0acc13f0d79051e0a3828b05061d1a0a3c71d050e208208cc729050e20b2078c11901e104be25384d482430504473411b841e078208cc28b0506175a089c28305161d4a087c4930932207a078c5d1050e180a077c49b0b7d038624e85fe80a3125c02840df804e05b2068c35f15d9033e1b28b40817304cc08440af817204ba055c29115f1023e09c81188047023c0114097891609ea048c1fd058d021614585ec8107138c55e408189162b7203cc22d04b101de0648b5a80d712b42d64069854214f2029c22704f901461c5835f0701013e145828d0f8500de2498036809b11940458466809706f40ed402b8a261462012c02b01a1004e1c6839307322412004c49507b62de425c4005884212e2000c04f009a000400280090026012c17f802505f20bf45028a11142e0c9c0d689b7140e023c23b8a19080206a4501806b09ea1572025c04d0096260417d897f0b920dd4327404186c20db201bc4e50989005e28c81908027000400980ef000a18b400b8013000203bc13485ca802f021403c804106b611b4000801301de001417e82f905fe02ac0278479002e0484531831b0a06079419e840109ce140429a803701be0afc2254017810a01e4020801706b50106002801305fa0bfc042808100820dec1e38ab28083000400980ef0b85004e0008013000a03c41bc4013800a010400982e70b85004e020804b00020cec2de898b00120014028804b1316004c4d740518236013c025898f015602140408079035a264c0f2809b00ee0dec4c1835b08ee0f2c23684c109f50106025800101da0cec4c540098002012c004804101de03c44cd4041800a0134025897b05fe2832004c00902b1004e1e785c48013012c0048005064a07b44cd400980120264047800505fa004c53983291385004e0428079002611e41ad401380a2001417e8a870012023c19589c680130004012804302b2002456d84e70a0213a40008025000a0bfc027804d008216f40298a3b141a297c18c8579023602ac54a8337059a004a029c001009a16f4273850109d2001417e8025009e010451c8a0b14ba15e408d80ab01c20b9417380138026136a01bc12306f60382009c18d09ed002600282f905fe2a22002c33b00a2001451b8009035a28d2004c00100a2013400289ff0156013c5178a370182190c4ea850303ca139c28f850101be28f400980091376043c13b8633146500260008643000a014451b8013018227540278a2f0a0613b426f81e5013201e40048071038a0a1c101401380a201344ff80ab018227540278a2f0a06139c27484fd09e2026401280cf0026291c01b8a3f05aa01a44dd81a914560f4402f831d148900de028832700d226ea009c05101320d4c181808300d20cac4dd40058c8601440268013000a00dc029811b14260c1c50a40538c86000407c8051009e01340488a65142629ec055850309ce1404029837715590246321800101f2025c01283cf028d00de0028643012e00040128051009a00dc1e781ad0122282201bc01300a206b454640058026190c00080f9012e01e4028804f009a0024089810b015e299450989cd1452046c03881c5000a00dc0ea8a5714de14140a881e709d5001602680511426013c5328a7b03d6140c00284e71542))) (q (q (ReplayFast.packedGroup 6 0x19dc0a1875085c71a7c34d83bd0d550b0607480e700f600345654253867e0cd41e94045808a011c1294251805e06ca127c441077e1312100c54100ed074e21f8a8a837f11c42b483f2812b2b0404a898e8247027c1f980ef05ea11c2029c74d05c6169c2cf809f157e014c20a82710f1610743c7843f015302a40f340538f22014c3c4874d05c6167c55f84930246131c14785a10afa06fc3b683fb05a616842a0875f074201043bd41bf87b212341f3827b13e61e32091c4190f1e10fc207878a80a71d343c8849305c6167c55f85a7013e267c3c785e10e160a24391826b00a6131c054c473012b0a3c52b40538f22124c4cf878f0e160a24391848304d60b8c2cf8531157e169c04f85a10aaa14942b685e3000210e421e8441088610fc3c6878b07d605cc21981b515a606fc0b083f509020f8452084c900a60a6439c824f04a2048c296820108ea02540e9405384d62b4c21c8053034a0b0453880a908de23ea520c30f051e130c0298103076a1dea241c483043e29022f0c74d133e1e3c3c882e30b3e2afc2d3809f0b4215b410685e115662a8255ec33308e52ace21e8a7a8bc30714249874d0bc617840b083f516c20f643c681bd0b06183c21c873908e219a42638473024a0a541994aa180961e32527c26b149d267e3c884130f16002416d875e8edb05fc0c1859d957a1c2a171c59d0f1e13045928791082a09c420d878b0f120f6c21f876d03fa06bc239858d0b1e15b42b783f301de0b4c17182f905ea267c4cc834707911db6592879108361e24138876d15662a84385816715a61c8a2cec41d0b392ace3b68ab30f162b0c3c78acf0bfe1e42567c21b02c21c2c5508ace95872acc3c581610eda1c2c21f8b250f2209c456187891517161454e856d051e16345454acf8f122b0e0c18abd85121c8a559c4150b392a8620a82710f160b0c1478a9d083a1e3a54ec1e712eb2c742c2476d953a1e241068b250f221054138878b0586126c1ed828f0eda10743c781e7087e0bac4ba85b6953b106c2cecb250f210986130859c866702741998b1294f70f742b8858114f60fd21a0c215058d02a6093806301520d0254cc3e708652a562278432951b150429b4a8787d6160a0c7c18f08092a161878430950710fc54e44fd873a13f2332c665097129f610f84dc94f728840b08a6d836a076a52bc1fd058529462c181bd12f5293e0bd8ad28b67115c2d941f18586029e0f880a685470a94151808c938b05041ea49c19072010442b49bf80c6019414041cd827209f20e5c1cb14da27140e68a508397072c0e381d11381072e4df81cb149d07be0f781f108651b9610a81e08c07295c30188fe845f12c4117848e846308a41158020845f08bc118802086db0db437249fb877223e247dca9909862a0a372c8ed078623ea36cc6d90dca0f0c36d46e9873627ea05bc6e907721b8a05ac0b5016e123a12cc23104b107ae0f586688b2f1334247429b8536165a53ac29f058e06b41624a7387420e543f347fd87420e5447946c787420e541d686c68d231fc43fe838d0d21222644486c101ba233207fc2f901fd22de2498499116d29be03e807b056929ae16782ee884b0f742124a5d87862972329c26b0ca529a606e8a0c94cb1264531c2db11d529761b28ae8863310ec18c437f893a0dfc2624661893a0f0c1b286610989295e1b0836511ed0dfe590837e948f10e4268462f8c5e0fd2522c2650aa116be1c885ae94832b140b08ad8947f098c5694a3d8506205a51cc0c10ab528de2a98b228c5f15c431747bf89321efa51ac4b715862d82519c5a1144b15b42a08b61144a0dba346c2850d1912962528221090d28be5b3858a944f10f451384c694570ce4514c53b0621287e1cd8a1e853b0a742644a27963a2d82512c0c102c20912511c19d04b5249e1dd83bd124d1b661dd83bd0db109a61348a2187ba109a50fc3551601112e1aa8b6f0895284e5788351025d18ce1a583c6843b18cc141821c8c6718cc4144a1181820dca507c3b907a9276e24b89da8ff3233414287f88b5f125c2d74a0b895a134a504c43d131d27fe1c483a30db527ee1c783a90d8d27e61408b4d04f907fe0ff847293eb15d42c549f3836a109a4f7c0c916bd272e0a980070a4606da1d7c3af13960eca4f6c43d08e1084e1f2821287630d841d849e795f612e241dc5d7107620824f0c3e3088a109a293c52706e1277e4ee886b0736210a4eec3a7074220e24edc3e3087619524ebc9bb04f5004e4eb839b074e1b5400988f693af276c1d089d693b723b41ca890493af0e2449748b38926126424a88b28d270a2434949d586960d3431649cb8206272a4e9c3e30876109a4e8c38f0d35273e4e78861077221524e7c3bd0776211a4e6c27d04fe01944dd49cb876e02024e3c06300ca09fa4e1c351159d26ee1198235004126e624c8497110902060408994936f0a7c162499d878e0d442694995853e1352320c64115f9189e1f184450c4e2d5a4c9c1a507f5263e3338b248c4b08b4312498986aa19045924983836a155e11682ab04f50df61be854f0aad25fe3d2828711c9237e41885c98b921ca227dc3bb09f51ef646f82870f2d19e633c87bc92fb0a3439741f5850209f40fa81c292570f0c495497b891a09ea4bbc04f0e5925d62b78402925308b4153827a924708b4255848e9233) (ReplayFast.packedGroup 6 0x85a047c7270b8606f42ea80f108da023c24683e704f604c439280b908f207bc21c843f086a0ddc156865102c2012c55080a3062a02320f7c4790b861254333865103fa290205cc46d011e170c0de848d026209ec39380f1017210e421f843506ee27541568659041e04be03685b28173170c0de848d04f60a3c1f3872502620f6439385d5017211cc0fe804b02c22a742c283770ad6155c2ba87190946100c39382eb0e3d02e614785c3037a03c42c6858b0ada2afc2c28b5702c20ddc02582ad041e02344ea84610869023e38d85c313fa160c1a684390e4e06f416685d501e204bc392808f08e616342c7856d0b4616140b0804b154207bc1e480a3011a0abc09885ff04fe02e423c408f8b8607f402581610ca2023a190c71b0b862a1c22d8377087209d4116871909e216dc2d1849f07d61c6c25c808f811e11e213ac5c3150e116c1bb843907d606f413d85c9051e2b0423c412f8b8605fc5508321130d023e2e185c9050e0a0c2dd87190b0610e44fe834d037a175407880b904fe023c0fd812f0a4a0abc393808d09460c5c14382830e42087c2e185d501e226ec03681871542051c392816106c21432097c28705061c8438c830f06ee13c42da85550e462adc38f40b9850e0a0c3908235020609d405c812f06ee198438f45c98b76160c0de8b3d04f604c40fd82b5094e02fc24745bb837a248c1168587017e2cf22d9c1bd03b915e603d808906b513ae275886c8ac724ac4ab454d853e09ea289cb051632274a280ca710cf6032c35341d185161c1a049c1d1012512a60de8a9886130e245708a8d061104161c78365077204121eac3d507520e8c41c43d593a21a7a1c9ca1b130a0bfc50e433d873a2d720b9c45b02e505f63c9839d0ed505de0bb817d00410c1e4a986c901961a72062c3070cca031c0628842860f1b5433e80cb0d5102ae4318725028220a2050c0a1015506260c488d90f1a04f4377412192ba04843d4430589361ba2180c38906790bd624e870284f308540ed4267892e19520dfc1bf05ea0bfc17d82f7134906fe0df8267060a0c044d44267954a0c1c4d141bf837e2a9a0c4c189027e050c3a941898a021b0200ac0150225049e1de8b7c814309b44e2401590ce213c1c7801510f6028443f812710fa219c42783bd093a2c3a093c6a5109e028443f849d10b6049c133881b14ba1534394883f0a820622093c127095212fa093c84f10ce028443f83bd078a005443d8875009a2a0a050c867109e216c1dc8365014221f4308861303e2099c40d86a507262bac2a787290ac62c1a07ec0dd01f9028600a887b10ce213c1c883550a26216a040c2790af226ea00ac5c90b7626ac1a0884f10ce18443098729002a0edc1de887f0102135c09385b3014227fa00ac5c90b7626ac1a0813b109e25c443383d50ac6168c00a887d04ce206c35280d1107d16ee427897110ce0a3c394829f10fe0ef458185bb0ace2c1c35249ff83521b92232cb6d08c925c61c7886689cf139c17346678cce12e24b6c2d31421095e0cc825692cf0e6453444e789ce0fca041c0c7010626c2476c3db080506fe0df8aac8b3308342cc419b8336057413d448381960dca0e8c1d112d211144b741d1887a10fc4b3409392da25cc21d8970805305440e880930052120a374c3e3088a1012365ca2f08e103de21f80f683f31ba44ff86cb072e23b20afc1c102bd06ce0d9819b83f2066a4d9c5550ac204541ea47d982c2194233bc29f014f029c4ca421984320b22162c35f092e2c2a053c2c50586029c269401d851a0a1c3ec400f801e0074069437f8cee0dfc06380cb0d450dfe36780c51079077e25684d481db10dc19081de81c31274381837f01c216ec07689b2954306f40ef4a8b889e134a226c44d150d1146229845081fb12f407e85070b5111fe23f836e950305ec51f4a7194e2031c064872a94e31d9c062884092a725243ae80c5106d252606380c90e4125161dc89448c6725244938952826704cc319440985d610224d5c215058506fe17a8303135503de1ed81be81eb03d407b4a5b887611c24fec1bd086d11ae026846b069a10da4d7c01313d1269e205834e930f0f9c1fd40bb817609f2198c01115950c4e19882cb06250bd617a89a705fa2aa217ac2f505f226ba07bca3b130e03dc4fe48b1957622c252bca5714b61c1406486fe94b7031406387b294af1a1433580cb0cfd002e00581de82630a04098827a8cef19dc3b180c90e4d29060b0804a93630d7c1c5836e83130d84063836e8037018403289b08017002c00d8188867f027419f418984220622509c3b901a1279e11689be933f01940318b46931f0194033850e91f705ec0ed4589869a1622052c0a500651db614486848db308ec3284669837a183a029c0530f2519963b480c90e5918b6141888a816f1b6405b86f28bc70f8c21d89e68bc309ac2a8412d825a049c04041f1853e284c09781f115e115a613887e083e307c44db452d83fa29ea1a8c29f0585029e1a880a68a4b116c31641cd8266073228dc3bb0cd1144e24b83b915cd131656f835f15dd121621e8426817b06f413f827b017a02e2241c5190a36144c2958b1486870d0c17842a385461352234c48507011106332847481f707ec23440f581ea03ec0798a0c826f04dc074433f82a6071c02a424d94b6093454043358f16)) (q (ReplayFast.packedGroup 6 0x233c52d843b0172100c52982fd0362263207fc9b9096e167c2a585a70af603fc35b86bf06be0f8c00282eb080e092c02840ff937212dc2cf85a1025216a4283854b0b4e15ec2a080dd01d206a40a6815306be014422980ff06e1054e45f83191185053620c80dd096e167c2a585310b4215b40a6805105d62dd446e414d81ba22f445f83dd05d6195423483830872111414783b709ae231a094c4b504e603a435b86bf0d2e0d7c2ca40e981d20b044b340558392015205cc3e3031e028c21d82b514b6054c05c809d040605340b740e992ce03a4290812906b11a0e14382850e0119d614387188cd70a0c40c459587c6193a2bac287050a19aa26fc82305161d220c7c3e3088e063a202c17f03b109460ed81e102ba09421efc7410e6a0c6439e41d987c6028c21d82b5036a10140fe81d903160942154ca4b147606c44c5830305fa290c5358a4882b322bc45588ad06322262083c2a909be056446b40198032041a014c1e500510e664e385748633128418c439585062304360820111990b5e16b83df07e50aa63a7867502861e2207ec03d0b2902c607e822701621c441ca840f0bd20aa44dc85e3096e16842cf839904b519be337828d0d051d1e398828d0f8d007600e874c8bc71f54146874887330f741cc40fd8d8e03f209fc90311261ebc36840fd82f612f42d085410c7e0304540840f0bc61e2c3dd89b10e8e22ec44186b7027e03f23ddcb6d11711e2e2a082870f1626c43af87330ce21ebe0a180fc8f170a1c5b6875a8ee71d944d8877287330d7c53e8a24872b0e641d6839487330a14143866b07321c1a3a9c63f035218f2154c285050e1c1c380870515760d7c519425b8fa60a343a340b1844e01e6258819904c601e412d82a901611c4638887df051a1d4a388c285050e1c4208dc06d02351ae6098891288df2aa453c846f15550e561ca86b888d303742348af28ee30abc15685248ec323cc06e86d08ea30a0c40e45e38bc60a1c3a8475996ba2d2458f83b08b8b17142474751919226c445e471d88a626c20bcc1790b15077e14f81de82ef05dc146871d073a1c8a309c815073a20422f1c76113621dba2dec13f07ad13ee434839d10811396272828b0b79095630988ca828313ec12a40f581ea05022eac5d50bc514b606a86cd13d1041e00f800d0aea14b40dc8107011913e64db8351025a13e2352c4950d491ca614588788e1b2194381c28b0f151bb637687028ac7158c38782850ea1158e14385628ddb0a1c37647038eb20a343f246ed850a1c5a2c5c2290b15176e14585da8dd30a343d746d5851219aa364c2890e011a9624b8499113519ee27186788cef0a243e844c78926131a333c2850f990cee0cc833a88b302d406942b18562116429e466585121fba271c28905161c3a0f7c1ef0f820a3439541ef851207ba11ec4bb0b42150429784e30479198e2be84848cc3060c51f46598fae0a343a5433582762bda0a0c0b7153504f619a813d02821bb21acc99b13d203e451d435786b20d5c04645e98bd218e614382850e19184e14387708ac70a343ee42a78532291212ac563128d039615382a9011902c6112825501ca02c412140a5814a0b22308c49307762b9a2f4c74f051a1f6a055c6cd13b202ac145882c867708b419d82ab015d172e14c82650b95178e31c874e8bab0a1c1458828853b04ec147829c8ba31e24145886282b7089c56c826b0302056c31e85c98166034a09bc1371419097e21e84e6815f02bc12f4133889e2a2c597848b091204cc13e4001894e09c400045bb895a00022c7c1fd0095083e103820f0119135626a89c309a5162e0078244838f0a7c4ce8994800300040e341f1800207c2053c001014d0206000808084170004105445180021142117c001045d0a8e00082a28aeb00044eb429b80020a6a118c0010461155e00089ba8a5b00044e645258002196227fc00109fd0236000808c8043000401044eb834a11ea086c3b909d62d742f4853f021a28da275c11113662c8a273c09f0a5a11ca251cacd059111fe0de897b13f9114e060863e8893116c5434133826610c2217c45b16ed0c86069863c86330f8c18c40fd873203f20c2c18503c10c761db8a46859b0b6c1ed84e683ff10ec0ff42b5892a10ec333427586be1122104c5d10cc61eea0f7c71305161f020e3c29f138e19da063c0c7136105de3dc839d0f6504be4e784eb10ad03c62a0847e817312e42d0857d0cce071c21340a3892a178a047c0a301720fac04782cd089e07ba05cc0a30b8606f42c18a9508b604ba051c5c3037a175407880b913fa028c098823504120844025831702ed08262e181bd0172160c104832108d5028e2e180b90b06082405181bd056a09ec13f82350211082622f8453025f023c16640b98146170c0de848d07d609ec098808f056a0b340fd8209086a16cc18e847a8147170c0de85d501e208b42c3827b054e04bc0258aa10146023410b83eb011e0b3422880b90869085e4fe834d0b0504be2e181bd045a09ec153858701e210bc4fe8583069a1964097827508d504be2e185d501e2085c097442f82c2170c0de822d04f60a3c1bb83e707d61c94393849b085e10d421c8975098d127e2b68584885f0fac04782cd085e07be20e872708f2023c16685c3037a175407884351532160c392848d02621f6405cc04b062a) (ReplayFast.packedGroup 6 0x7dc014827703960562014c27b1392298453b8a55038600a40a880fb029907de147827b0386021c10c41c9836607220cac2eb072e2a3a07dc08b01f607da0bac08b0a0505be0ca837506f1000e0b7800302e908ae0c18986832b247c18d891c83030c9c09440a1920a028447f83bb124102864828769118a2484050889682a70a1c3d641298252096a07ac8b501ba250a044c195134100ce044841d15a60604113824301a602cc01d80710296004c1e289f900f600cc07a408980e22b4c0c1818102a6089c12180d30166007c4fc807b011215e4019819e845315d43374219821227e2071c0eb01c609f2105cb291299081618b8436829f0f140a78a9a84030c5c28741a38dea0b6c369419595460c0c54f419394e61a420c8ca170cbe26020acc195101105362ae819303ca29fa07ec1590401037e568834f1675029637086e707861bf2038c26b15a601c413581a3014901c6038865301be09ac56985e10302060c0a9812b0a12104c23d834f037d01c606f826b029a081403882610b1603f40c88987083d01c60c1807082ab0f340aa420584d62b4c207807184d60604038815385c2007c190407182a605ec0c081bf15a209ac19680710c79054e06f826b02a60b2206fc26b01bd064620a819084032a3c311899a83ff11ac21941e995a2102c59d41d9899a12ca0e4c03d05c106ce00f801101a50526060823f0b8901f603e8087029106961f1843b0aed067e17681be832b1fc40b88800832306cc161418f887a1b2a038c4e1043201c20acc15913320bec4cb415985fe14a20a7c14f02b105560aa8a8882e30b6c2df8b7482d30c9454b415b88761e820acc92d12be0f0c319414f924e2514319403b8482090c01d814e82ab266c17c8a8e82a72b5459840fd81fa091a0a6ca4f02b504fe225831d143d04062df89ac81bf069456940db85d60c22063c82500cb0a2c3a5400b80ca018400581dc81771234115822907f60b7416f802081732c6c21285ab03d2272a058c20b08f5020e1408131169d0016363800480ab0a14141867e80a31a0c3a3402786aa296a004c15500a900160048005113a224c35a80830e7d002600280090ff2002401380b10d4a001425b859f0a961fb405c868d0d4a12dc2cf854b0b42150406380dd00a20bac3cd40b98162222447082eb00a100260138009030602c43528005096e16842a080b9017618fc0608b5d124902ee002802701621a9425b8009030602e42d0854101b60d7c0e284b70b3e152c11b80dd00a203a40d681b1034202ec4c08a03140e28140f2815701be144428b82eb032502e646088f30c7e030409f4009800a1c4401380b1000a040405c893b126a0b6c00440b9800a009c05881010d4a12dc05c85a082031a9425b859f0a9614c42d3857b12121b4447989110ec20bac4768469070610e4261828f076e135c48e40db8c7e28e437740b982f6150438e4027800a12f42d083950029001605c81010d06036c01380b10d4a12dc2d3857b0b4215f42a081010832063c002889f029a226a002c0050d66031c1ef400586be0c64002821f167e03042ad88a6829b0ad40a689d281b702e401380b10d4a12dc2d3857b0b4215b4080815902a6036c5ba866681b71a9425b859f0a96169c2bd85a10ada1abc30e861f111a223c44887c9146a0f7416b826705d605a40b18447080e064428c84db06ce036c1c041598d4a0564531818e82a705ec2a0856d042207840a98b750d622264063873a82a7223c53d8439065211ea013c101096a02e413984bd0b4e027c0a9840f0832009c1258751097a169c2bd83190cd5009e20786a508320fc425e85a70af605fc013889f03b2226a013ca53038a09440d7819f1336297c013815102e2144428b81950b8e0f8c2238266831f223444889db1129054e05c84bd0b4215b408081c916ea205c35882011131040605c8153040a063c05881ff0306095455d85a90a0e169c04f857b0b42150424c82850e3a1fec3fb86870c7e0f8c15a843b14b6030415d840305fa040212ac0b9050e054c102818f016207fc55d85a10a820aa40c181ad03b606d438e877501460952154c183048e25b459b41ff831e02c41028b44831f08140a980b91576169c04f857b093212d4139818f081e03544f4850106fe07fc2028a56831f12d413981530932063a102c419040a054c05c849914c618e2102c2050162054c24c817b0422078420c832914c6052c08382a8840b054c24c84b504e610640c7ca630a59054e05c8abb0b4e027c24c814701620ae40c7815301ba03a40d481b1035a06841028ab9050a0b043f54205846e071447d81b5040a02ee07380eb09de02ea102ca03140e28144c0815103ca037c04c85110a2a145c29581930146081215cc0b90252051c05880b91576167c2a58531093205ec10882870eb619c43b1863f05d611a406e85210572281a160c3e303fe10ec32a87e68497227c44d81ff0f95080e256881883930a0c408418f91ea23c40ff80a3056a05343f341538d9e1b4c0ff80a3056a1a140a6c1b503fa23ea094c287050a1c1207fc2850cfd02e64dc84b70b42150405c88830d5a22140638730817312d44dc84b70b4215b405c80b104e6103c07f80e911722dd446440ff8d6e2dd435e40b9937212dc2d085a7013e15ec2b680ff1172232c5ba83e31192137c11b81830832)))) (q (q (q (ReplayFast.packedGroup 6 0x23e15b8287011d04261f5822e820f0a3c528402984f200a437240fb84ca066412b8259165903ce14480f281eb1ed4146871e81e70a2c38b40ed87da0812040c49d024d018e031808080f30264144828b0e110146028828912f90146028871680a701e40294097837a02f404b4029853e06e41a0812d09fe115c0148b3281d71ee43da85af0f6d038e1c5827481b7146c2f6861081b30a3c21c8a5080f72c942d0807b16da021a069c3a10c6902ee21c8a84816b003c0a340b386e601044a483070ce502c613282990fc1029e15084af014d02be0da80a2814b0d5430840a1851e0d0204cc7b7051a1c82049c28b0d91023614f813281170a7c1638ad5025a13fa044c0790e45021e2ed87548107020c14586d4810719fc146866c80f70e9c2ce8079851a0a2c3dc405185161f1201ec1bd01d900de057827c806b0e840204029868e0d1426b402388c61184046401b895a116c0b9842f09a60d2c15283c6801f003c1138079001e10543a980c1001e00a42568227003601c40d98369091e004c1f583e50f7a25fc0b88088801f003c011826f006e2b4a011c00f04de2b24014401d86aa036a007c01b001e2a0400e400f8046089c007817b0832084406c863f036607240f081b105de00c619481be801f089c018800f0ea500c60148023133e04cc01e82af055a00d2011c41f00f6060c113899f00a200a41f8801b00e208dc0bc819b010e046c01187570d8a222c46888db118a284c46a4023810606e40da81c503660bbc0a5801301c60304045861b06de15142a485810a66024c5008a2d146203d400180990a2a01bc01884f3137a008c4c540998b922b2c13e828f055e149419782bd13160e4c04c897f023e016c4e98b7a8127048409e89d30311022e1438768810f267c0288227001d01ee4cf8051044e08ac1f382df0b92116413e81d9063e2cea028c18301760912026c44f16b20d5c058403b91ee0bac48a40378956089401d8a22801f003c03d401d80e2013200dc01d00e22a0400280290892006c00e807115020014014817b089e084423d832903c1006e5a2801d00e22a04002801b04560b7416f823101b206b41958184803b0074207801d0cc200740c184b500e200144c7822b07ce0b7416f823115a618fc0d0815f004202cc05a827d03b20c7c218401d8d8e0074112803700a2066401d864280a301c401b8ad302c2014424a856280a304d425b401d80e2007201bc07104c60076002801d006e00f60148133055e267c156844f15a60d5c27540378052007409982af055a267c01ac44f06ae296200ec071006a18f4060801d050a0a1c38580370e0d007631e8071003a03042f1803787220b14094403580e2014424c81f3097208a42d48567006a0a14143870b02860eac27b403580e2014424c81a90c7e03041148129074a1962019c253077e00da014c0290832021c0bd863f005208440f080350142041c01e803304de06cc06983ef096602d2043c029083200cc137803d00e206a431f80c10026013445980870bd101ee0fa807b169d021e0c082db025101ee04381c30261013603d8285021100f6209802982ea00cc13780710292001401488e712e622d44b7809312d213c41f185b50afa202c4f98158805305340388149000a00cc1378153029a00a40c1863f044e01c40a4803304de05d4026803d011502860dd8158811700142e4827d05020a3c0da808b03ce16d42be89d30141022e00282870f3d01360a48071000a00cc137814d009a0a4407d404d8052060c31f80330b160524038800504de05d4049804d044e03ac0d681b10116061401a85c913f209f40e6812b00262ad452689b5143203cc052408b83660014049808b05e6065c24d86cb06a606fa0cbc00516a505360388149000a00cc1378757051a01c40a48005006609bc472817511c60f8c474843d0c5618a444582270fc605340ac85b5036a198a0bac40f00510526038803304de041c0a48b5100e200a411581830c7e052420788b3097216842a08175020e0a14143871282eb1b0c1d680c105a60dcc4614149805208ac0c1863f00e20f9c1138149020e103c019826f02ea20340cb828500e200cc1378029081e08ac08381830c7e0f9c113814902ea065c06082d3100a1f3c21185b50a82064c1b987f0832f01c4019826f0052103c1158183020e18fc1f38227029204240bac6ed007a089c4c7817515820a3c13e80b305ba00820bac43f0ac505660bd822700e21ae410381da82a30cfc239414d8c4e079c210857d052e0a542c68abd14b5041e113807102f606f4083804a8293057c0e081970d7104d62d085e9093e158a075c0eb13f204d413e41098eae0a343f1408981121da2083c2070d71022e04581750f2903d607a86fa81f70a1c3a140a1850e1e92044c287118901ee38a82870fc500a6019826f083e01c40198029034e089c31f8031159601ec4fc80b300f60422014c03304de01c40d681a90342004c113863f0366072401480fb03c202241948175033d00a61fe863f0392162c113801300520fac07d808914de05d41ad814b0392004c0df840b081a0524050814d020e048416d846e829b290c52583031315052625e85a10a820524094408984fa02cc0848579011103ee0e4828f04fa17240598109006a15e41968ad1037d00a60608013000a07d42e480b3006a) (ReplayFast.packedGroup 6 0x167c55f8493002a2cd456086a7088a104c351414d898e109c14786248293105c3504141801e063441c40fd8512064a018c1f914bd00be20780fd07d20bbc1fb802f035e06b40aa402f82fe078420780fd07d20bbc1fb802f006103f60bf83fb01fa0502090c12112f1050619581e081fb05fc1fd840f064a29ac0d681af01f902f6007814110ed018e59c81bd14a211fc05e80ed091609fc0f1834d05460f240314143966a16e404f8269144e05440c7414185161e7a09ec7430196225a09cc28b0f0904d61de825d05e9039e141800f002901fe03f8a6b05de0d0c00f80e7032104ce1c683870d3d029e11689bf001e029a095c00f009f013c4bb411f87ce061c0de858313fa08041cc85570b122cf40958131023e02fc084403d87ce00f44c34127800a260c0514033811e00ca090c5b113ed04560de85908217042c0a08938822310ec27340e1870e0ef41af80e080670f9c25481bd030e03b41cc855703f62cf40988033017e165a087c28b0f2102ee2d0859f0aaa2afc05d410b8282082a05bcad7158d01fe17882ef00fe0cc2030c0610a79029e06a810b0836099400989e904ca029c1e28a9b016e04bc064836d120227ec483410b95fe0a6413285cb0aa2107a083c3550abd03de1dc855e81e706ac1fd40eb877a0f4c1368420809f013c2f240e582ce074a071c28b0cf9036637186d7059a1be205cc35f071220ca040c355010102b61168b388123024401340978736126c17583bd098902464fa8318811f08b41558b388033039400c408d86aa03da045c10b165501861598356805b113c26c8a8b09a204e41ab4021862e0082011c28f1539001e0078007000a00b42e1844900461f642724023837a2a84037806d01da01842ab839902621dc4011804d862a10d2016c007000a00b40268377093212e42d3809f0b860f2c0de80ed00fa2b04239828f03fa2ce4031827e80fb170c21c843f150e1392026c04d0516001c1418730809b001c33a880e805b001c002802d00fa06f404b859b055e0ab418a804c80fb001c0168005089a22cc25c85a10b52159c0458377000e22cc25c859f157e0a0c002806500fa0eec28d80d9057d022e2aa8541000e07b4002808f104e208441281270e3501f6145874c806706f435c402d8b86001e0078006804b0d542de4007804a00b4019808d000e0f7403a8499158a058414f807c80eb0a2c3994007838a0f740458499044212e456288eb0b42167c0b5816505b215f428e853116360d841b18045000e02e4291853b062201d419c81b7084d022e14f83dd05161ce41ce862f02c201f610682e5058e01f4045408d806600b414f8025011a126405684b90122169c42084e7087610e4505883c815b126425a802902c22d842b885a713be12da048c29f07ba12e456285a10b4e05842a085550242024405680e30872134c26b848b076e2b7427e8103022a2c8c2ad884681c712e42d0857d0b4e0f742738427036a153410f80e310a102b643484e7087210ec26984ad10c9024625c85a7013e1c8c39584e7012210ec393408d853e0f7430984bd0b4e18bc0b08121103a139c21c843b0406134a019c0250066021c1ee809309320884145828901c61c1a019c087004a00cc53286e8806700945328718805b00940168051006610040e283dd005a026424c828b0bea17dc0be8ac5097223ac3df816b02ca16842d382d906c20d8c106857d000e02e45158a7a804b009404680ad005a0f3c075828b0f1a1d9439f87a3073a126425e85a10b4e150404f80f301230a7c0ef84ad076e134c27e84390276024423940eb805a0f3c14f8b1101d616842a0828b01e71e6c36c877281d71ff425e40ad80f600b404c849909721684145876b16de1e4a04cc28b0e8902360128015006601ee14f8096806700b4087884510da12e41ce8466804b00b4012805111be0a2414580870e160e7425e85a10a82155404c8361067a0ebc36c830f02e61c3a012c0250dfe1ecc3dc839d097a16842a087b7067a0444075402582ee00b4019801500a212f42d085a70a82155404f828d011207bc04385d30e32173c5a184990e420d8419e83af061e05cc33c83db0ca214740b181cf044611d4012853b062500ce0168033106200b404680f280670054046884510da0e74232402d801e041c03d8b250b4e097c01685a10ada2d840b0812100660a2c4204033820e124c531402d89262c942cf810707ba01ec2d3825f0b4215b45b0816102421d04395822109ba05942f788eb005a15f458d81c50b52159c2aa85410f1e1d9c1ce82d9015a00cc1b18007145202e2090c2150dca29ec21c83291665041e0078107002a0a2c09040ad89260e741b083b1067a0d243ac804109ba02b406682cb0a160f840034121964a168408380150ada1d9416d83a107e61204593852680f7003c03d4107801e041c59285a10a8212d4099828b0242277c09e8b6d014a20e2099c541092604cc09a811b07762c3c3b3410780f60854592859f157e16842a0849302860a2c09981350a360eec21c81070991050e592859f157e16842a084b513be04f406d89c105b620e209ecb6d106d04d608d875e82671dec3ae83a716d902ee28d80bb16d102663e18098825706f459c82170253078c14d4127873a0cf41d8810b1691048642e811b1081047e0de8a8708be1ae208dc2db0069)) (q (ReplayFast.packedGroup 6 0x22e007860680cf1764145806681030a0c304407f8b4a18c203ac2830c19019e007860480c300442e680610022192c00786170c6e03241cf854280c3004432b402b883a106415380d5005626ba013c3e30b26009a01cc479000e1752010c067004100961d48024802309c4008401f85c200e40f04011883a003c00f801100c2006c0088ac915fe207c03a808b102501860088003002201d4030841515922bfc040807f10a9020657f841500c201d400f808100fe01d4034828f0fc20252040c01100ea018420a8aff083601fc425401f801e007c008807500c2105457f881d000601fe06e82eb072e01fc50a852113ed007e008800f10a100460fc8011083a2b240a7401180ea0044169801f087e023456480810836042a040c08108360a2c3b7408180ea007c21085b70ade153c040843f002211b425f8491082a29ac20482eb031603bc2408385049a2a4c2678a908103106c00f801105a601d457f843f010202364d6856b0ada2afc2c680a88103226404588a4803f004403a8415159229ac00f8931032a1bca00fcac9082a0044535807506aa007c37183a902d1007e175838f151d0046040823700c210540aa82ef0686007c00880d706f5020603081af012e0234040409780c2269c1648acd13c627a417b89e4811b01d421f841b15920a2c3b58799059a1de2040c4a313d501d620d8075082a2b2420e8289010224fc4b08959100e25ac1c7811706aa04ec1eb856116de245a040c415097e124403a841d05121c0c04b808d0ffe24cc3f0828f0101025e49e8803077a0e3c08b829d0fc1023620a80750e0612fc2488489082a0adc04687e1051e050c1aa86cb087202042c1893a81030e3c040408d80ea10542714075801e105441e841500ea003c4264075801e2bfc20a8ac910f21c9c40c800301a20ef4041406180c212fc24580c1048610541bf4061883a01d403084bf091603041218ac9106a23e420d88f511de01a414787e101ca1f9a03ac0610182107403a84bf0916090c56488451082022c0414075883610740308075159208840a0808d121e0f6c0828900811b022c48583db020a23f2030c08d0192018420a8ac908360362046c061097e122c06082431592215420d82cd10e5018625f848b0182090c04b809900c2107420d8851011a212a04cc0970192107420d86db0dba1b7c046c2db0119025e04c80ad0192107420d86f10346025a056c075097e122c060824315fe01841c383bd0006037409b8a9a813312fc24580c1048610fc04c806101c2000a04cc0c908360b3404586ea80eb2bfc04c841d015a02bc03a80cb0e6a1d04045873880eb02b457f8074815f02b420a8aff1122032435940ad95fe12fc24580c10486204457f8415097e122c121881910260b3420d881681332b2425f848b0182090c57f8099103d025607a828903a1022e1c7809480f7022c507406980d2079a019c11f00f600ca04ac35501d502260ac88808107018443581d5003621a420c8863054e001a030c01b083a21a200dc01b10ca105404a401b80c2218c00d886b0106001a00dc1d50112006c2dc860b04e215a414781e703e221b2030c061083621aa030c01b0b4e17fa00dc01b10d6020c003806110c502564358083000e103c4314083810600540ea86690111006e04f801b012a2194041801507d6022454389fd08720c8c23981fd0b650256236886d010600540ea80890c160ff421f8063023e0a3c4318a9d02c2163c239401b812a020c00a81410ae20b6c0ea89ad00362192041c1d50112020c43180ad10d6103c2cc80af10c902b604180958836218a041c84901720502034c3db087e16d42db85b90ada15bc0914061805e022202ac00f04e500ae06280070d99000e04180030d5600ac34c869b02661a7c18085a900aa2bf4354405588221a8c04b82db029100ae34d849d09820b8c34f86a700561a84587841b0d5100ae35384c105c61a6450f869e8007000c07f86a8800712d4015815f000500ae02a802b0d4e01a403086aa80d312d40af80ac8057001c03484b5002a000c01586ab087a099404a402b896a00ac35184b100060a8407d8b7080d3057c25a80690d5602b40b140ff81fe129c34f813f0d3103fe20e86a680d31a5c04780fe80071aa4003802b0d46000c35584b10675000e00186a8805700541ee86a9000e01a42ff85a10b3e15f455f802b0d5611140a6402b802a0f7424a8ac502c200ac0a982b5014607f453640698d5200541ee80070bfe16842be81670d5601a421c816482cf1aa42ff85a10afa00541ee8007088a059621381b50c1d058e354805580aa057c34b40ad8d521a5c05682bf0d3a0eec34f415f814e001a01bc22d006d050e21e814281b3036437b403d82fe00f20acc86910ba210427d872b021a214205dc3610175054e03086a682a310f43204061883a054c25785c102a20ac4016801500c2115435183e308720562030c2b100c211ea0acc6a904ce1a6a0a9c41d0d52001c041c6a1005e020a0a8c21b0d2e084402a40ad851e0a4405686948057015434b40038d2e0154592859f157e16842be856d000a0054116802b00062d84350840f0c4e1a8a015c3dd07c61a8420786a280070714002822d164a169c2bd85a10afa092400a869702a20a3c149827b036a121435384130d4611141828a210b8e00ac0014151964a) (ReplayFast.packedGroup 6 0x86c4ee802910e6036c000403389262c942cf8abf049e16a42b383a706aa2624587844107ae110c1e0809b00c900060078033051601e4000802f10b10006019828b007a217c02e800110ba20dc041812f143d0176019828b007a107442f403d87e201ea019c0790e420184019878508361df401e84150efd00f6000805d083a15a43c1828f00d100ce0428079000e1df4019803d0f0100ce03c8085000e1df420c87830e420184014805d0e6e126414185dd038a282421e81eb158212e409282950b4e027c01989ec810b1c84053806080f701ec390877d02be018203dc28b050e21640af882480b7003c439403f8492001c00785d4807709944d74039807200ec01f80970b4215b4014800f16ea044a01fc029016900ee014800f0baa00a420c800f079600e401d8029001e044c09384e4807312d401480390052003c01e85c28077103c014800f0baa00a40078147012e16843638b6c8073003c01c808f0b85009e0148004803b007401480b5095e00740148007001e17540078491007e007425d85a10a82009c16980b2804f12241fd84af003a00a400284ad0912037c07981a902a90076253801d095a02f401f84af0076009c03d808500b605044aa80b912b5021630188f71142193c29f836f01961dda02dc4a7095a02f401d802700f60074257848b00b6225c45180850472156c29f85531656040c56e862c810b129c25680bd0076009c03d805b095e225c301801d0922121c2a3813d0ab501ee1ed83e312c5016e00e8221004e129c30184ad017a12942a3810511fe0b9c4a540278076129c00e84ad017a00fc2578491004e106402d40278c06009c49788a912b60bac11081a4804f180c03d88a112820884013407b86aa024448d80f7129d016e4b7895d116a250c4a883e30442041201dc4a7095a02f401f803b00f6037c20c894312a22574175848907720234187805b155d01ee01d84a7003a12b405e84af010a257445a894312ca01ec4a840858116129c301801d095a02f401f84af092212242278a950862057418782d1010a0bac0548a67156222a404c8954810b2284042893681530bac0468af514ce252c451809987fe0b6c1108b648117007425384ad017a12bc0a088f7112e23fc486807b8442022a01dc4a7003a12b405e803f095e01ec0a088f7112e23fc110803b121a022e1ed81048077050447b88ff077211b401d80df06aa2abc05b8aac80f7129c00e807b02d9021611083db0c9e143429f823b06dd01ee253803f095a02f400e808500f604e2042c4a7021e007203dc3b9020d0076253803f001e020c421808b0112007409584a7095a02f4007885310e21864042854500f6156a042c5710222161400a8161010901ee007872d0ab2159403d885e803b003c253808b0112210c4298083095a02f4244809902fe0fec169801c8133129c095408b801e129c02784a7001e210c429841910e2022c05c8014811712242278582810b1224245804b037a04c410b820e807f129c0094029805200bc14f803f09aa29d201fc029007e13e4248800f0d8e06a44c384b705a616842a080b3010d00fe01f8419005100fe36384ad0922003c25b85a70af607bc33d80950632237a00fc03f003d019e0038119010900a601484ad011606b403381c6811716ec014408582b21c940018025010500a625a841f010a09940d48007001e00a41044085896a107c10d83508103167c55f85a10afa13941bb8627022501fe1aa814080eb029c2e1401780d6005a019c033066501ae01984da80cb00cc589400b87e2002a000c4c1083a00041418001001e0a1c390400180ca0004469406580d60004032406b80ba129c0078837027e020a000c00100b9019e0968b4a80c30a0c063405f819208f202ec00f10c20a2c3c3405b899610c202cc7a90f4a10f43d64057801e038c001403380660a1403080570b4212e424b85fb00b60164047806100ae168425c8497164a191202dc05d0066003c02d405d80ae1684276806080b70a0c300405780ba155402d805f0b4a003c02b828b0bbd017601982830115016602c806100ce017458d406781ce00ca02cc033056e0164007811280b3018402c805d8afe168c04b405980c2019c035805900ba11f425c85a10aaa103c02d805f0cba191c067863a80bb017c02e842a80d7017c02e807480cf018401982b7000a0aac0338059013216842be806a80eb0f8c215406b80c200cc15b8005001e14f421c811300be0174035406781321684019800f00ea019c0308033056e0014116821306ba1554007805b00be01fc1db83b5010101fe0308033056e16b4002406780c200cc15b82ab000900ce03080330972018424b84990c42018424a80590b96019a019c0670066021405485a10aaa018402d805f054e001c03f8646815301840af865a810b003c20c8615051617c2035c3e30859015e02d805f015900ce03380a900c2001c01985e7001e0a2c3064033815e1684035846d00ae003c04280330029021605785a100d602142368057006501ae2be805f00ba10a421589d30c92120402c843900d6155402d805f07661932057c0af0b42155402d805f0bfa16942fc40af8512003c14685d2815b181c2d286088153029c033409980c2025e36384bc811b0ee455b836509420bac1c7837c80c30234030800f0a69023614580610a3d))) (q (q (ReplayFast.packedGroup 5 0xa40078007014e0872004c00f000e00241048009000e002c058801a8017003c00385d4801300bc0078009002a0f9c043800b01060e740298afc80130064005803f001e170c15b81ef0012103c33c4009964a169c04f89ed141202742bd83050012028a00cc00f00e9002e01c800f00a200e4003805b00c2003c005400d806a0002003c007046e025c2d0815f001a0e840a3400d96da02d2005c0b106ed001e0038097001e002c0af8001007208b41bb80810962066401b828f066e0752005c007001a009c108800f02be002c01681bd1252161c2d9859100da0064228804c805b0ac4257802c8017002c013400d800e279c007815f000e056404b85a7013e16842b68027037a08b449485870502023c0768115017e003408481ff07b20fd40b081db03fa11cc03e8376804f057c00780970b42150441d811b00010096007887105161e5a002c027001e00a425a800513ba05fc07e4005800a0adc0138161007e00a4012806502fe01143b684bd0b4214bc02f85a90ace169c29c803902820d541eb80f90616012414480330fe5017e27a8918808b00e40228493093219da022c2b70072017c349804505121a02022c4bd0b3e14c41108289008a00cc34440658072058445b817f0cca017c144868e804b00a4007802702fe021c014800f097a01941f3802500a7020c05d8000804b00a4007803f004e00140bf84b5011212f42d4856700060adc01c872f004a014a032c029096a00fc007808900720054032843d0876103c43c4065896a022425e85a7013e11c402ac355010500f606480f1047900160148005096a0154013806507f200f40aa40658356009a030c17f004d00f60f480de804f00a4007803f004e00e44c382d3131e047c04380d30129009e014840f004e00fc01e80970b4e027c0b7800f00c201fc2384061896a11dc044403d805200fc0078027081e22cc1d084b70b4215f400284b5007a02240f7828b0b321e8c3ce87ab036a278201ec027081e22cc1d084b70b4e027c00282b7007a07142cc81b500c2005414587a70bd600cc3c640618742144c030843d0e52056a030c47106aa1c3201ec2b70079017602888df0c4e19ea029c03900a500fe20c8028807b014446f805306aa0542014c0070037006c01488c9003600a444388d7074e1af425a805501d100a60078a3d007e006e00d803d000e1414014805d0b421504144868b0fd201dc3fa405d95fa22c201ec029000e006c038850507a217440008afd0b52159c2cf8abf09260eec5a480a5099204ec05080668037001c0388817093200f4437802910e6006c0eb8000807b01c4014800710e62c942cf8abf0106) (ReplayFast.packedGroup 4 0x6f4013820d000a0774543845d02520082003c00f003e001c0098030800f003c044828b002d00060038035003a003c014803105162654000820d00320edc4f78b4b073e0cd2004c01f002600dc006801900120d5400a4021837a09ec119823508fe01bc010401b801e00c200ac38f0269002e00080150106006c4ef810d00150016106804b02c206f42cc800508da00cc0118062804b03540a580aa803f003c014401380e200ac0098215005e00b406a802513e20cac00f82cf064a1b940d38120804b01c400282db002a001e1458006800b00140124037800a016201ac00500ad00ce00280bc80630014027402d800a0312014c00508f1009e00285f2803700144294019800a1e4200bc0050f5100560028842801b00143d6400b800a1cb2004c0050eed001e3b48005801200bc0058007001e035436684b500760012004c00904920012004c0190012025c2cf8abf0b4215f401c800f0b8608b42e5805c8013005400c801b012e16842a08009130e0b4c00640098032006c04b85a10a820e8400482d300820002004c0090032006c0138493002a05841d0823d019a030c04b85a1007a0f9c2cf80f3132606a40ce80311512011c1b582d502ae01ac00b84e900e607940218990804f00e400780a70f61006e00480a70bad00660498008802b)) (q (ReplayFast.packedGroup 3 0x640068b0d06aa0f5c066801f023a0514004400b800600441d1839b0031000600580008007020c00283d50016000400883d500060b6c00f801a8007004400180150016004c041839f000e0b6c00b8009168600342b080f907ad005600280550029007e5a1856106aa007a004c2db0011007e00f83d680430b6c241401f87360b6c5a182bb16d50066141801880030004012401d8002139200dc0010795006600086ba802f00044154015800220ba009c0011051004605a800180220002006c2db0201002e20d800080130c345a18536800f10540004005883a0006000800f0015000600f801b0516000400680070012) (ReplayFast.packedGroup 1 0x3c00080070039000600080050035000600580030002004416d89ad0ae6151c17482db135a15cc2a380210ace)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15894 : (runProg 6 (evenMask 217) (s15894,get4 s15894 0) p15894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u108 := (R (R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107) u112 112)
  have good : Claims4 f s15894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,(R Z7198 u108 108),Z1198,Z1198⟩,Z2632,Z4255⟩,⟨⟨(R u71 Z327 71),Z5415,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7734 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2945 57),(R Z4769 u76 76)⟩,⟨⟨(R Z572 u28 28),(R (R Z5767 u106 106) u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u36 Z1829 36),Z3422,(R Z4922 u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z6760 u108 108),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2213,Z3806,(R (R Z5032 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5342 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),Z7346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2719,(R Z4335 u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z5479 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1586,Z7777,Z1586,Z1586⟩,(R u57 Z3032 57),(R Z4793 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5788 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u102 Z1957 102),Z3519,(R (R Z4944 u78 78) u109 109)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6852 u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u36 Z2256 36),Z3859,(R Z5050 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5379 u106 106),Z88,Z88⟩,⟨(R (R Z1336 u94 94) u122 122),Z7463,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2833,(R Z4610 u107 107)⟩,⟨⟨Z440,(R Z5613 u106 106),Z440,Z440⟩,(R Z1653 u94 94),Z3211,(R Z4834 u76 76)⟩,⟨⟨Z774,(R Z5812 u107 107),Z774,Z774⟩,(R u71 Z2007 71),Z3708,(R Z4963 u78 78)⟩,⟨⟨(R u93 Z1067 93),(R Z6978 u108 108),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2411,(R Z3988 u76 76),Z5205⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5396 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1421,(R Z7601 u108 108),Z1421,Z1421⟩,Z2865,Z4699⟩,⟨⟨Z515,Z5643,Z515,Z515⟩,(R (R Z1762 u100 100) u106 106),Z3335,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z864,Z5856,Z864,Z864⟩,(R u57 Z2089 57),Z3759,(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7120,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u57 Z2516 57),(R (R Z4093 u78 78) u112 112),Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1212,(R Z7250 u28 28),Z1212,Z1212⟩,(R Z2638 u52 52),(R Z4283 u109 109)⟩,⟨⟨(R u71 Z331 71),Z5439,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z7744 u28 28) u108 108),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u121 Z2955 121),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5775 u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R (R u36 Z1839 36) u52 52),Z3441,(R (R Z4929 u78 78) u109 109)⟩,⟨⟨Z915,Z6786,Z915,Z915⟩,(R u36 Z2244 36),Z3824,(R (R Z5036 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),Z7378,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2743 u54 54) u61 61),Z4461⟩,⟨⟨(R u71 Z369 71),(R Z5492 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1591 93),(R Z7808 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z3046 121),(R Z4797 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R Z5794 u107 107) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u110 (R u102 Z1965 102) 110),Z3546,(R Z4948 u78 78)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6864,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u36 Z2260 36),Z3863,(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5383 u107 107) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,(R Z7470 u108 108),Z1341,Z1341⟩,Z2848,(R Z4631 u109 109)⟩,⟨⟨Z456,(R Z5619 u107 107),Z456,Z456⟩,(R (R Z1658 u94 94) u128 128),(R (R Z3234 u61 61) u64 64),(R (R (R Z4860 u76 76) u106 106) u109 109)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5820 u109 109) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,(R u71 Z2016 71),Z3715,(R (R Z4982 u78 78) u107 107)⟩,⟨⟨(R u30 Z1078 30),(R Z7005 u108 108),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z4038 u76 76),(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5400 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1429 84),(R Z7623 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2875,Z4722⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5652,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u36 Z1771 36),Z3352,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨Z883,Z5866,Z883,Z883⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3763,(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2541 121),(R Z4103 u78 78),(R Z5271 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5317 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1221 84),(R Z7268 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u116 Z2697 116),Z4298⟩,⟨⟨(R u7 Z336 7),(R Z5468 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1560,(R Z7751 u28 28),Z1560,Z1560⟩,Z3018,(R Z4782 u76 76)⟩,⟨⟨(R u30 Z658 30),(R Z5779 u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,(R Z1893 u38 38),Z3488,(R Z4933 u78 78)⟩,⟨⟨(R Z938 u20 20),(R Z6829 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2248,Z3829,(R (R Z5040 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R Z7419 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2766 u118 118) u125 125),(R Z4567 u106 106)⟩,⟨⟨(R u65 Z415 65),Z5498,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1597,(R Z7829 u108 108),Z1597,Z1597⟩,(R u121 Z3059 121),(R Z4807 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5801 u107 107) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3572,(R Z4953 u78 78)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6875,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R Z2318 u46 46) u61 61),Z3880,Z5195⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5387 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7518 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2854,(R Z4654 u112 112)⟩,⟨⟨Z465,(R Z5623 u107 107),Z465,Z465⟩,(R u65 Z1698 65),(R (R Z3258 u125 125) u128 128),(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z5835 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3722,(R Z4986 u78 78)⟩,⟨⟨Z1088,Z7048,Z1088,Z1088⟩,Z2472,(R Z4058 u78 78),Z5221⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5406,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1438 84),(R Z7688 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4741 u76 76) u78 78) u106 106)⟩,⟨⟨Z550,(R (R Z5756 u106 106) u107 107),Z550,Z550⟩,(R (R Z1816 u100 100) u107 107),Z3373,(R (R Z4886 u76 76) u112 112)⟩,⟨⟨(R Z887 u20 20),Z5871,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2160 u58 58),Z3780,(R (R Z5024 u78 78) u107 107)⟩,⟨⟨(R u71 Z1165 71),(R Z7148 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2560,(R Z4111 u78 78),(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1225 84),(R Z7289 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u116 (R u84 Z2705 84) 116),Z4308⟩,⟨⟨(R u7 Z340 7),(R Z5475 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1580 93),(R Z7762 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z3022 57),(R (R Z4789 u76 76) u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z5783 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u102 Z1951 102),Z3500,(R Z4937 u78 78)⟩,⟨⟨(R u84 Z952 84),(R Z6843 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2252,Z3839,(R Z5046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5375 u106 106) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1294 30),(R Z7448 u28 28),(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2825,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u65 Z424 65),(R (R Z5608 u106 106) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1608 30),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5806 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1993 7),Z3656,(R (R Z4959 u78 78) u112 112)⟩,⟨⟨(R u93 Z1051 93),Z6925,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2402,Z3884,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5391 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1389,(R Z7557 u108 108),Z1389,Z1389⟩,Z2860,Z4675⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5634 u112 112),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,Z1720,Z3317,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u1 Z827 1),(R Z5846 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u102 Z2072 102),Z3738,(R Z4990 u78 78)⟩,⟨⟨(R Z1123 u94 94),(R Z7078 u108 108),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2507,(R Z4071 u78 78),(R Z5240 u112 112)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5411,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1490 93),(R Z7708 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u116 Z2923 116),(R (R Z4747 u76 76) u78 78)⟩,⟨⟨Z557,(R (R Z5760 u106 106) u107 107),Z557,Z557⟩,(R u36 Z1822 36),Z3385,(R Z4897 u76 76)⟩,⟨⟨Z899,(R Z6744 u108 108),Z899,Z899⟩,Z2198,Z3787,(R (R Z5028 u78 78) u107 107)⟩,⟨⟨(R u71 Z1172 71),(R Z7163 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u116 Z2602 116),(R Z4215 u106 106),(R Z5281 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5304,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1203 u20 20),(R Z7211 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2634 u52 52),Z4262⟩,⟨⟨(R u71 Z328 71),(R Z5433 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7736 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u57 Z2946 57),(R Z4771 u76 76)⟩,⟨⟨Z599,(R (R Z5770 u106 106) u112 112),Z599,Z599⟩,(R u36 Z1831 36),Z3425,(R Z4924 u78 78)⟩,⟨⟨(R u84 Z905 84),Z6761,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2214,Z3808,(R (R Z5033 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5343 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1251 57),(R Z7355 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2735,(R Z4342 u112 112)⟩,⟨⟨(R u71 Z363 71),(R Z5486 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1588,(R Z7787 u108 108),Z1588,Z1588⟩,(R u57 Z3033 57),(R Z4794 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5790 u107 107) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u110 (R u102 Z1959 102) 110),Z3521,(R (R Z4945 u78 78) u112 112)⟩,⟨⟨(R u84 Z1008 84),Z6856,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u36 Z2257 36),Z3860,(R Z5051 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5380 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7464 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2834,(R Z4614 u107 107)⟩,⟨⟨Z450,(R Z5614 u106 106),Z450,Z450⟩,(R (R Z1654 u94 94) u128 128),Z3231,(R Z4835 u76 76)⟩,⟨⟨Z777,(R Z5814 u107 107),Z777,Z777⟩,(R u71 Z2010 71),Z3710,(R Z4964 u78 78)⟩,⟨⟨Z1072,(R Z6982 u28 28),Z1072,Z1072⟩,Z2413,(R (R Z4014 u76 76) u107 107),Z5206⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5397 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1422 84),(R Z7608 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2866,Z4702⟩,⟨⟨(R Z540 u76 76),Z5645,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1765,Z3337,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z871,Z5858,Z871,Z871⟩,(R u57 Z2093 57),Z3760,(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R u7 Z1132 7),(R Z7129 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2518 57),(R (R Z4095 u78 78) u112 112),Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1215 84),(R Z7252 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u116 Z2645 116),(R Z4288 u112 112)⟩,⟨⟨(R u71 Z332 71),Z5441,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7747 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u121 Z2957 121),(R Z4778 u76 76)⟩,⟨⟨Z653,(R Z5776 u106 106),Z653,Z653⟩,(R (R u36 Z1843 36) u52 52),Z3445,(R (R Z4930 u78 78) u112 112)⟩,⟨⟨Z917,(R Z6789 u108 108),Z917,Z917⟩,Z2245,Z3826,(R (R Z5037 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),Z7404,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2744 u54 54) u61 61),Z4463⟩,⟨⟨(R u1 Z389 1),Z5494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1592 93),(R Z7814 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u121 Z3048 121),(R Z4798 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5796 u107 107) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u110 (R u102 Z1968 102) 110),Z3547,(R Z4949 u78 78)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6865 u108 108),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2261,Z3866,(R Z5055 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5384 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1355,(R Z7479 u108 108),Z1355,Z1355⟩,Z2850,(R Z4643 u109 109)⟩,⟨⟨Z459,(R Z5620 u107 107),Z459,Z459⟩,(R u1 Z1666 1),Z3254,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z5826 u109 109),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,(R u71 Z2018 71),Z3716,(R (R Z4983 u78 78) u109 109)⟩,⟨⟨Z1079,Z7009,Z1079,Z1079⟩,(R (R Z2452 u107 107) u112 112),(R Z4042 u76 76),(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5401 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1431 84),Z7636,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2876,(R (R Z4734 u76 76) u78 78)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5753 u106 106) u107 107) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u36 Z1773 36),Z3353,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z884,Z5867,Z884,Z884⟩,Z2145,Z3775,(R (R Z5020 u78 78) u106 106)⟩,⟨⟨(R u7 Z1146 7),(R Z7136 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2544 121),(R Z4105 u78 78),(R Z5272 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5318 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1222,Z7273,Z1222,Z1222⟩,(R u116 (R u84 Z2699 84) 116),Z4300⟩,⟨⟨(R u7 Z337 7),(R Z5469 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1562,(R Z7753 u28 28),Z1562,Z1562⟩,(R u57 Z3019 57),(R Z4783 u76 76)⟩,⟨⟨Z663,(R Z5780 u106 106),Z663,Z663⟩,(R Z1894 u38 38),Z3489,(R Z4934 u78 78)⟩,⟨⟨(R Z940 u20 20),(R Z6835 u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2249,Z3830,(R (R Z5041 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7427,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2767 u118 118) u125 125),(R Z4571 u106 106)⟩,⟨⟨(R u65 Z418 65),Z5502,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1598,(R Z7843 u108 108),Z1598,Z1598⟩,(R Z3069 u107 107),(R Z4808 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5802 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1986 7),Z3619,(R (R Z4956 u78 78) u106 106)⟩,⟨⟨(R u84 Z1017 84),(R Z6878 u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2320 u46 46) u61 61),Z3881,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5388 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1365 u28 28),(R (R Z7527 u28 28) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2855,(R Z4655 u112 112)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z5629 u109 109),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,Z1712,(R (R Z3259 u125 125) u128 128),(R (R Z4865 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z5836 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,Z3733,(R Z4987 u78 78)⟩,⟨⟨(R Z1099 u54 54),Z7060,(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R (R Z2475 u46 46) u64 64),(R Z4059 u78 78),(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5407,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1443 u76 76),(R Z7692 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4743 u76 76) u78 78) u109 109)⟩,⟨⟨Z551,(R (R Z5757 u106 106) u107 107),Z551,Z551⟩,(R Z1817 u107 107),Z3375,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R Z888 u20 20),Z5872,(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2162 u46 46) u58 58),Z3782,(R (R Z5025 u78 78) u107 107)⟩,⟨⟨(R u71 Z1167 71),Z7151,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4116 u78 78),(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1226 84),Z7300,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u116 (R u84 Z2707 84) 116),Z4318⟩,⟨⟨(R u7 Z342 7),(R Z5476 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1581 93),(R (R Z7763 u28 28) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z3029 57),(R (R Z4790 u76 76) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5784 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u110 (R u102 Z1952 102) 110),Z3501,(R Z4939 u78 78)⟩,⟨⟨Z969,(R (R Z6844 u28 28) u108 108),Z969,Z969⟩,(R u36 Z2253 36),Z3840,(R Z5047 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5376 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1305 30),(R (R Z7449 u28 28) u108 108),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2826,(R Z4599 u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z5610 u106 106) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u30 Z1620 30),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4831 u76 76) u112 112)⟩,⟨⟨Z758,(R Z5807 u107 107),Z758,Z758⟩,(R u7 Z1995 7),Z3665,(R Z4960 u78 78)⟩,⟨⟨(R u93 Z1054 93),Z6939,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2404,Z3885,Z5202⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5393 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1391,(R Z7590 u28 28),Z1391,Z1391⟩,Z2862,Z4683⟩,⟨⟨Z497,(R Z5636 u112 112),Z497,Z497⟩,(R u36 Z1726 36),Z3319,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5848 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2081 u100 100) u112 112),Z3739,(R (R (R Z5012 u78 78) u106 106) u107 107)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7099,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u57 Z2509 57),(R (R Z4082 u78 78) u106 106),Z5241⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5412,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7713,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4748 u76 76) u78 78)⟩,⟨⟨Z564,(R (R (R Z5761 u106 106) u109 109) u112 112),Z564,Z564⟩,(R u36 Z1823 36),Z3388,(R Z4901 u76 76)⟩,⟨⟨(R u84 Z901 84),(R Z6754 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2207,Z3789,(R (R (R Z5029 u78 78) u109 109) u112 112)⟩,⟨⟨(R u71 Z1175 71),Z7181,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2611 u118 118) u122 122),(R Z4219 u107 107),(R Z5282 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5305,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1205 u20 20),(R Z7223 u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2635 u52 52),Z4263⟩,⟨⟨(R u71 Z329 71),(R Z5434 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7741 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u57 Z2947 57),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R Z620 u29 29),(R (R Z5772 u106 106) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u36 Z1833 36),Z3428,(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z908,Z6764,Z908,Z908⟩,Z2215,Z3809,(R (R Z5034 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5344 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1265 121),Z7370,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2740 u54 54) u61 61),Z4351⟩,⟨⟨(R u71 Z365 71),(R Z5488 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1589,Z7798,Z1589,Z1589⟩,(R u57 Z3034 57),(R Z4795 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5792 u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u110 (R u102 Z1961 102) 110),Z3528,(R Z4946 u78 78)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6858,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2258,Z3861,(R Z5052 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5381 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7468,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2836,(R Z4619 u107 107)⟩,⟨⟨Z452,(R Z5615 u106 106),Z452,Z452⟩,(R (R Z1655 u94 94) u128 128),(R (R Z3232 u61 61) u64 64),(R Z4836 u76 76)⟩,⟨⟨Z779,(R Z5815 u107 107),Z779,Z779⟩,(R u71 Z2012 71),Z3712,(R Z4965 u78 78)⟩,⟨⟨Z1076,(R Z6988 u108 108),Z1076,Z1076⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R Z4022 u76 76) u112 112),Z5207⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5398 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1425 84),Z7613,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2872,Z4703⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5648,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u36 Z1767 36),Z3341,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨Z873,Z5860,Z873,Z873⟩,(R u57 Z2095 57),Z3761,(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R u7 Z1135 7),(R Z7130 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2535 121),(R Z4098 u78 78),Z5246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1219 84),(R (R Z7253 u28 28) u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u116 Z2647 116),Z4291⟩,⟨⟨(R u71 Z333 71),(R (R Z5464 u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7749 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u121 Z2962 121),(R Z4780 u76 76)⟩,⟨⟨(R u30 Z655 30),(R Z5777 u106 106),(R u30 Z655 30),(R u30 Z655 30)⟩,(R (R u36 Z1844 36) u52 52),Z3458,(R Z4931 u78 78)⟩,⟨⟨Z928,(R Z6802 u108 108),Z928,Z928⟩,Z2246,Z3827,(R (R Z5038 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5348,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7407 u108 108),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2745 u61 61),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u1 Z392 1),Z5495,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1594 93),(R Z7823 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u121 Z3055 121),(R Z4800 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5799 u107 107) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u102 Z1973 102) u118 118),Z3550,(R Z4950 u78 78)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6866,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u36 Z2262 36),Z3868,(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5385 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,(R Z7485 u108 108),Z1358,Z1358⟩,Z2852,(R Z4647 u109 109)⟩,⟨⟨Z460,(R Z5621 u107 107),Z460,Z460⟩,(R u1 Z1672 1),Z3255,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5827 u109 109),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u71 Z2019 71),Z3718,(R (R Z4984 u78 78) u112 112)⟩,⟨⟨Z1082,Z7017,Z1082,Z1082⟩,Z2461,(R Z4043 u76 76),Z5216⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5402 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1433,(R Z7639 u108 108),Z1433,Z1433⟩,Z2878,(R (R Z4735 u76 76) u78 78)⟩,⟨⟨Z547,(R (R (R Z5754 u106 106) u107 107) u112 112),Z547,Z547⟩,(R (R Z1813 u100 100) u107 107),Z3357,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R Z885 u20 20),Z5868,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2157 u46 46) u58 58),Z3776,(R (R (R Z5022 u78 78) u107 107) u112 112)⟩,⟨⟨(R u7 Z1148 7),Z7140,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2550 121),(R Z4107 u78 78),(R Z5273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5320 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1223,(R Z7274 u108 108),Z1223,Z1223⟩,(R u116 (R u84 Z2701 84) 116),Z4303⟩,⟨⟨(R u7 Z338 7),(R Z5470 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1571,(R (R Z7755 u28 28) u108 108),Z1571,Z1571⟩,(R u57 Z3020 57),(R Z4784 u76 76)⟩,⟨⟨(R u30 Z664 30),(R Z5781 u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u102 Z1900 102),Z3491,(R Z4935 u78 78)⟩,⟨⟨(R Z941 u20 20),(R Z6840 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u36 Z2250 36),Z3833,(R Z5044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5373 u106 106) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7437,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2769 u118 118) u125 125),(R Z4578 u106 106)⟩,⟨⟨(R u65 Z421 65),Z5506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1604,(R Z7850 u108 108),Z1604,Z1604⟩,Z3071,(R Z4809 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5803 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1987 7),Z3620,(R (R Z4957 u78 78) u107 107)⟩,⟨⟨Z1023,(R Z6880 u108 108),Z1023,Z1023⟩,(R Z2321 u61 61),Z3882,(R Z5199 u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5389 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1373,(R Z7535 u108 108),Z1373,Z1373⟩,Z2856,(R Z4666 u112 112)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z5630 u109 109),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,(R u36 Z1714 36),(R (R Z3260 u125 125) u128 128),(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z5841 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z2047 36),Z3735,(R Z4988 u78 78)⟩,⟨⟨Z1105,Z7075,Z1105,Z1105⟩,(R (R Z2477 u46 46) u64 64),(R Z4060 u78 78),(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1485 93),Z7698,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4745 u76 76) u78 78)⟩,⟨⟨Z553,(R (R Z5758 u106 106) u107 107),Z553,Z553⟩,(R u36 Z1819 36),Z3378,(R Z4891 u76 76)⟩,⟨⟨(R Z890 u20 20),(R Z6738 u28 28),(R Z890 u20 20),(R Z890 u20 20)⟩,Z2194,Z3784,(R (R Z5026 u78 78) u107 107)⟩,⟨⟨(R u71 Z1169 71),Z7153,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4117 u78 78),(R Z5279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1227 84),(R Z7303 u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4329 u106 106)⟩,⟨⟨(R u7 Z344 7),(R Z5477 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1582 93),(R Z7767 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z3030 57),(R (R Z4791 u76 76) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5785 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u102 Z1954 102),Z3505,(R (R Z4942 u78 78) u106 106)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6845 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2254,Z3854,(R Z5048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5377 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7454,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2827,(R Z4602 u107 107)⟩,⟨⟨(R u65 Z430 65),(R Z5611 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1631 u28 28) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4832 u76 76)⟩,⟨⟨Z770,(R Z5808 u107 107),Z770,Z770⟩,(R u7 Z1996 7),Z3668,(R Z4961 u78 78)⟩,⟨⟨(R u93 Z1058 93),(R Z6942 u108 108),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2407,(R Z3895 u76 76),Z5203⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5394 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1392,(R Z7592 u28 28),Z1392,Z1392⟩,Z2863,Z4691⟩,⟨⟨Z503,Z5638,Z503,Z503⟩,(R u102 Z1744 102),Z3321,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5850 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,Z3756,(R (R (R Z5013 u78 78) u106 106) u109 109)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7102,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u57 Z2512 57),(R (R Z4089 u78 78) u109 109),Z5242⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5413,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7723 u108 108),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2939 57),(R (R Z4749 u76 76) u78 78)⟩,⟨⟨(R Z569 u28 28),(R (R Z5765 u106 106) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u36 Z1825 36),Z3413,(R Z4903 u76 76)⟩,⟨⟨(R u84 Z902 84),Z6757,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2210,Z3803,(R (R Z5030 u78 78) u109 109)⟩,⟨⟨Z1182,(R Z7192 u28 28),Z1182,Z1182⟩,Z2613,(R Z4223 u109 109),(R Z5283 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1209 84),(R Z7244 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2637 u52 52),(R Z4275 u106 106)⟩,⟨⟨(R u71 Z330 71),Z5437,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7743 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u93 Z637 93),(R (R Z5773 u106 106) u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u36 Z1836 36),Z3437,(R (R Z4928 u78 78) u107 107)⟩,⟨⟨Z909,(R Z6783 u28 28),Z909,Z909⟩,Z2243,Z3818,(R (R Z5035 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5345 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7377,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R Z2741 u54 54) u61 61),Z4451⟩,⟨⟨(R u71 Z368 71),(R Z5491 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1590 93),(R Z7799 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z3045 121),(R Z4796 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5793 u107 107) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u102 Z1963 102),Z3545,(R Z4947 u78 78)⟩,⟨⟨(R u84 Z1010 84),(R Z6859 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u36 Z2259 36),Z3862,(R Z5053 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5382 u107 107) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7469,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2838,(R Z4627 u109 109)⟩,⟨⟨Z453,(R Z5616 u106 106),Z453,Z453⟩,(R (R Z1656 u94 94) u128 128),(R (R Z3233 u61 61) u64 64),(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨Z780,(R (R Z5817 u109 109) u112 112),Z780,Z780⟩,(R u71 Z2013 71),Z3713,(R (R Z4981 u78 78) u106 106)⟩,⟨⟨Z1077,(R Z6996 u28 28),Z1077,Z1077⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4030 u76 76),Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5399 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1427,(R Z7614 u108 108),Z1427,Z1427⟩,Z2873,Z4707⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5650,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u36 Z1770 36),Z3351,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z882,Z5864,Z882,Z882⟩,(R u57 Z2099 57),Z3762,(R (R Z5018 u78 78) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R Z7132 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2538 121),(R Z4099 u78 78),(R (R Z5268 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1220 84),Z7265,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u116 (R u84 Z2696 84) 116),Z4295⟩,⟨⟨(R u7 Z335 7),(R Z5467 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z7750 u28 28) u108 108),Z1553,Z1553⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4781 u76 76)⟩,⟨⟨Z657,(R Z5778 u106 106),Z657,Z657⟩,Z1871,Z3471,(R Z4932 u78 78)⟩,⟨⟨Z935,(R Z6814 u108 108),Z935,Z935⟩,(R u36 Z2247 36),Z3828,(R (R Z5039 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5349,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),Z7416,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2757,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u1 Z398 1),Z5496,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1595 93),(R Z7827 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u121 Z3057 121),(R (R Z4803 u76 76) u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R Z5800 u107 107) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1977,Z3564,(R Z4951 u78 78)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z6874 u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R Z2316 u46 46) u61 61),Z3875,Z5193⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5386 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),(R Z7508 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2853,(R Z4650 u112 112)⟩,⟨⟨Z462,(R Z5622 u107 107),Z462,Z462⟩,(R u65 Z1689 65),Z3257,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5833 u109 109),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,(R u71 Z2022 71),Z3719,(R Z4985 u78 78)⟩,⟨⟨(R u30 Z1087 30),Z7045,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2463,(R Z4057 u78 78),Z5220⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5405,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1435 84),Z7668,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2888,(R (R Z4738 u76 76) u78 78)⟩,⟨⟨Z548,(R (R Z5755 u106 106) u107 107),Z548,Z548⟩,(R (R Z1815 u100 100) u107 107),Z3372,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨(R Z886 u20 20),Z5869,(R Z886 u20 20),(R Z886 u20 20)⟩,(R (R Z2159 u46 46) u58 58),Z3778,(R (R Z5023 u78 78) u107 107)⟩,⟨⟨(R u71 Z1158 71),Z7146,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2556,(R Z4109 u78 78),(R Z5274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1224,(R Z7283 u108 108),Z1224,Z1224⟩,(R u116 Z2703 116),Z4307⟩,⟨⟨(R u7 Z339 7),(R Z5471 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1572,(R (R Z7759 u28 28) u108 108),Z1572,Z1572⟩,(R u57 Z3021 57),(R Z4786 u76 76)⟩,⟨⟨(R Z674 u46 46),(R Z5782 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,(R u102 Z1903 102),Z3498,(R Z4936 u78 78)⟩,⟨⟨(R u84 Z944 84),(R Z6841 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u36 Z2251 36),Z3835,(R Z5045 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5374 u106 106) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,(R Z7446 u28 28),Z1288,Z1288⟩,(R (R Z2770 u118 118) u125 125),(R Z4583 u106 106)⟩,⟨⟨(R u65 Z422 65),Z5507,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R u71 Z749 71),(R Z5805 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1990 7),Z3653,(R (R Z4958 u78 78) u109 109)⟩,⟨⟨(R Z1044 u29 29),(R Z6913 u108 108),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2401,Z3883,(R Z5200 u109 109)⟩⟩,⟨⟨⟨Z194,(R (R Z5390 u109 109) u112 112),Z194,Z194⟩,⟨Z1388,Z7547,Z1388,Z1388⟩,Z2859,(R Z4667 u112 112)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5632 u112 112),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,(R u36 Z1715 36),(R (R Z3261 u125 125) u128 128),(R (R Z4867 u76 76) u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5842 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u102 Z2059 102),Z3737,(R Z4989 u78 78)⟩,⟨⟨Z1114,Z7077,Z1114,Z1114⟩,(R (R Z2480 u46 46) u64 64),(R Z4070 u78 78),(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5410,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1487 93),(R Z7701 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u116 Z2910 116),(R (R Z4746 u76 76) u78 78)⟩,⟨⟨Z555,(R (R Z5759 u106 106) u107 107),Z555,Z555⟩,(R u36 Z1820 36),Z3382,(R Z4893 u76 76)⟩,⟨⟨(R u84 Z891 84),Z6741,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2196,Z3786,(R (R Z5027 u78 78) u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z7154 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u116 Z2589 116),(R Z4119 u78 78),(R Z5280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z7325,Z1235,Z1235⟩,(R u116 (R Z2713 u100 100) 116),(R Z4331 u106 106)⟩,⟨⟨(R u71 Z361 71),(R Z5478 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1583 93),(R Z7772 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u57 Z3031 57),(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z5787 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u110 (R u102 Z1955 102) 110),Z3517,(R (R Z4943 u78 78) u107 107)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z6847 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2255,Z3858,(R Z5049 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5378 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,Z7461,Z1317,Z1317⟩,Z2830,(R Z4603 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z5612 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1638,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4833 u76 76)⟩,⟨⟨Z771,(R Z5810 u107 107),Z771,Z771⟩,(R u7 Z1997 7),Z3707,(R Z4962 u78 78)⟩,⟨⟨(R u93 Z1064 93),(R Z6955 u108 108),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2409,(R Z3939 u107 107),Z5204⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5395 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1393,(R (R Z7593 u28 28) u108 108),Z1393,Z1393⟩,Z2864,Z4695⟩,⟨⟨Z514,Z5641,Z514,Z514⟩,(R u102 Z1757 102),Z3326,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z859,(R Z5851 u112 112),Z859,Z859⟩,(R u57 Z2086 57),Z3758,(R (R (R Z5014 u78 78) u106 106) u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7110,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u57 Z2515 57),(R (R Z4091 u78 78) u109 109),Z5243⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5414,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7729 u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2940 57),(R Z4768 u76 76)⟩,⟨⟨(R Z570 u28 28),(R (R Z5766 u106 106) u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u36 Z1827 36),Z3415,(R Z4921 u78 78)⟩,⟨⟨(R u84 Z903 84),Z6759,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2212,Z3805,(R (R Z5031 u78 78) u109 109)⟩,⟨⟨Z1197,Z7195,Z1197,Z1197⟩,Z2626,Z4235,Z5298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15894 ok15894)
