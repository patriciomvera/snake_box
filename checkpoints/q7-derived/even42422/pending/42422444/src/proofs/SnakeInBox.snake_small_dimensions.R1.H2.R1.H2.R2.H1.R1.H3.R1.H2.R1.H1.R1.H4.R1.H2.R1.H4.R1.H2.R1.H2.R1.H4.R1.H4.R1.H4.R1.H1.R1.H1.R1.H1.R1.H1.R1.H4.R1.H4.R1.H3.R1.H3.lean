import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s36008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 6375858207) (lf 112155286732840) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 981901273039814740) (lf 13624729795) (lf 13624729795)) (lf 131407143526567)) (node (node (lf 900803498022609030) (lf 109955995041803) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56628003282983) (lf 837764092986343468) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 7674512144379207122956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1908913)) (node (node (lf 14027071633) (lf 83566373699608) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 109956934729780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7305658340891777351716) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 2214797333) (lf 918820090991247388) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669479) (lf 102262634971194) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1044957171689521246) (lf 6241820701) (lf 6241820701)) (lf 3277119))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 1053944574500093992) (lf 2214830105) (lf 2214830105)) (node (lf 116561924341892) (lf 8559955857719852957704) (lf 116561924341892) (lf 116561924341892)) (lf 66527500754985)) (node (node (lf 112711552868493) (lf 100063611633675) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663461) (lf 900814489246040108) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1044936278015803404) (lf 1679437) (lf 1679437)) (lf 1728691)) (node (node (lf 12013756563) (lf 7527091320773662916632) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 128649974693940) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 8191246171619522560036) (lf 52232641470487) (lf 52232641470487)) (lf 3375389)) (node (node (lf 1269787) (lf 837755296893321244) (lf 1269787) (lf 1269787)) (node (lf 1515702) (lf 1035930176930496570) (lf 1515702) (lf 1515702)) (node (lf 14966964382) (lf 8781695128555888640080) (lf 14966964382) (lf 14966964382)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 837755296490422283) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 112155958018088) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 6494001586253917896712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857656139978)) (node (node (lf 647215) (lf 109959216431111) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1053936877918928940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 999900282413105174) (lf 5302214727) (lf 5302214727)) (lf 25502253148)) (node (node (lf 86321931657349) (lf 8634031073187070640152) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215841098488869093392) (lf 954863182198341686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120868937) (lf 7453376409769309945894) (lf 8120868937) (lf 8120868937)) (lf 3162411)) (node (node (lf 981871590655615122) (lf 7822338307344378200092) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104466155389082) (lf 128649974693952) (lf 104466155389082) (lf 104466155389082)) (lf 15772475619) (lf 3440987))) (node (node (node (lf 1122313) (lf 8053391371) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 819749693805723692) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 8560181037701221892104) (lf 15638012103) (lf 15638012103)) (lf 7449927727)) (node (node (lf 3288473613) (lf 126450683002891) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 918836583665713204) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 8560036935707285307424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3383707)) (node (node (lf 100615582834835) (lf 85767678656540) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 8043735279319965663286) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 8191291214212866113584) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 88521223348365) (lf 1035913684256079900) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844192414) (lf 981894677983346760) (lf 105015844192414) (lf 105015844192414)) (lf 61029942616103) (lf 3457383)))) (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 837769590141796392) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 981901275053113428) (lf 15235375299) (lf 15235375299)) (lf 131407143297191)) (node (node (lf 614411) (lf 9060401204) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 8043618180232095678508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 6125012663782550487052) (lf 129206509478091) (lf 129206509478091)) (lf 974947)) (node (node (lf 1543675923) (lf 83570937102360) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 109959216431156) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8781397866791225835556) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 84122774184073) (lf 1035913683047710748) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 7822338323837052616762) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 8560289153779092930622) (lf 778331) (lf 778331)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 4362346513) (lf 116553870213160) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 6125039683181291503624) (lf 47834058006599) (lf 47834058006599)) (lf 13282196222757367775272)) (node (node (lf 112711552966797) (lf 102260353220619) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128487) (lf 900814491527741484) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285601153036) (lf 828750302298767380) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8121147495)) (node (node (lf 29139004465171) (lf 8486340027006813945880) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 126451891093556) (lf 12819226795) (lf 12819226795)) (node (lf 712789) (lf 8781695104366632828964) (lf 712789) (lf 712789)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 8486340029205837201436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 109959216431168) (lf 1531963) (lf 1531963)) (lf 778321) (lf 3391821))) (node (node (node (lf 1155205) (lf 954848888546885643) (lf 1155205) (lf 1155205)) (node (lf 6644097059) (lf 116554004594728) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 8191102041038283653128) (lf 1646665) (lf 1646665)) (lf 1071985919098699946)) (node (node (lf 1433745) (lf 112155958018059) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 981879284820557868) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7453223280784909303834) (lf 7449731143) (lf 7449731143)) (lf 210014640652350)) (node (node (lf 702645114753925252) (lf 1053925882802651160) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686289) (lf 100063611715638) (lf 11879686289) (lf 11879686289)) (node (lf 991257) (lf 8560226090190170095654) (lf 991257) (lf 991257)) (lf 3309867)) (node (node (lf 1286173) (lf 954848888681562140) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 126451891093568) (lf 35738356244535) (lf 35738356244535)) (lf 15772442787) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 837764092583575563) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020234789) (lf 918828887084269612) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147913) (lf 8781695088973470040072) (lf 128106595147913) (lf 128106595147913)) (lf 16040943791)) (node (node (lf 5435957257) (lf 119855828107354) (lf 5435957257) (lf 5435957257)) (node (lf 59926403964965) (lf 1035930175722176564) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396576851988690042896) (lf 1044936279357980704) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260681)) (node (node (lf 711652314142883974) (lf 774704901304713244) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1387137825643986964) (lf 1035927976699150390) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 936853188446388286) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 86321998758028) (lf 837764092583575592) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 8634031101774372962380) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798918) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 954863182198259752) (lf 12819095703) (lf 12819095703)) (node (lf 14295867593) (lf 119854821228630) (lf 14295867593) (lf 14295867593)) (lf 8781695141208057757862)) (node (node (lf 80999653353768227677749252) (lf 9060679732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338427555) (lf 918828887084367916) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416439491) (lf 7453178237092054122508) (lf 120410416439491) (lf 120410416439491)) (lf 811059)) (node (node (lf 5570224147) (lf 774702704563159064) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 112158239719476) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 7305703376888051138596) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293463)) (node (node (lf 88520954912905) (lf 819740898383806492) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968320663) (lf 8043735281518988918842) (lf 135801968320663) (lf 135801968320663)) (node (lf 778271) (lf 8781560015069509140550) (lf 778271) (lf 778271)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 8053588008) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 6125057697579801018376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030211084363)) (node (node (lf 253969) (lf 9060401216) (lf 253969) (lf 253969)) (node (lf 57727112224777) (lf 8633995055385167888428) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 7453250299084138692628) (lf 13758980237) (lf 13758980237)) (lf 974935)) (node (node (lf 29139004465157) (lf 83570937298968) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 7527109351664846848054) (lf 16040583343) (lf 16040583343)) (node (lf 991319) (lf 8560081975002093977638) (lf 991319) (lf 991319)) (lf 3211559)) (node (node (lf 102814874558611) (lf 85767678853148) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 1053954470104891456) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 761889) (lf 3211601))) (node (node (node (lf 73735) (lf 85769960259595) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 116556286296104) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 7305703361494888349704) (lf 7047028807) (lf 7047028807)) (lf 893005)) (node (node (lf 1695879) (lf 112158239719435) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 100059853537332) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 909828290133966874) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 30238650343447) (lf 774704900767809564) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 8633977046484216512566) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 855785095679164458) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 18143888187405) (lf 954848890963263516) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 954873077937373256) (lf 4362592287) (lf 4362592287)) (lf 7315726373) (lf 3375461))) (node (node (node (lf 79791760605869319544422404) (lf 981879282806915079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3557072901) (lf 94566053478444) (lf 3557072901) (lf 3557072901)) (node (lf 128107132035209) (lf 6051198665889813790732) (lf 128107132035209) (lf 128107132035209)) (lf 1076488969238724782)) (node (node (lf 9731940489) (lf 128650914381831) (lf 9731940489) (lf 9731940489)) (node (lf 11068532859376786292748) (lf 116553870213172) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027432137) (lf 8191246169420499304480) (lf 14027432137) (lf 14027432137)) (lf 3195149)) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 981884782378696758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761947) (lf 936857586492899398) (lf 761947) (lf 761947)) (lf 3424567)) (node (node (lf 2214846487) (lf 94563771711528) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1053954470104973388) (lf 175926222913568) (lf 175926222913568)) (lf 128108608643239) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 100063611633704) (lf 1318945) (lf 1318945)) (node (lf 116561924391106) (lf 1035947769116541018) (lf 116561924391106) (lf 116561924391106)) (lf 1908841)) (node (node (lf 95117487743109) (lf 900819985864507403) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035923583015338118) (lf 1053936877918748716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576194228418) (lf 8191120057635816423436) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2023635)) (node (node (lf 14161191059) (lf 954846689523826712) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1053958868151468084) (lf 4228243495) (lf 4228243495)) (node (lf 14295908500) (lf 909828290805055524) (lf 14295908500) (lf 14295908500)) (lf 3244315)) (node (node (lf 720660063086346376) (lf 819740899860201500) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076626847213796245654) (lf 1035930175722405946) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062734) (lf 8781695123058330501190) (lf 14967062734) (lf 14967062734)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 83571944390680) (lf 2483134469) (lf 2483134469)) (node (lf 88521290481808) (lf 1035937872303685672) (lf 88521290481808) (lf 88521290481808)) (node (lf 113812943986883) (lf 7674584199774221926408) (lf 113812943986883) (lf 113812943986883)) (lf 13355929156955920744490)) (node (node (lf 385035) (lf 9060679744) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 8634031084182186917932) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8191075027137100775446) (lf 5436465227) (lf 5436465227)) (lf 7986667575)) (node (node (lf 83418980732527781374738436) (lf 900803496411463704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 8486340043499488362550) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 936849888703545382) (lf 8120885273) (lf 8120885273)) (lf 3326247)) (node (node (lf 120407194820755) (lf 900805693153017884) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1053958868151468096) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3424597))) (node (node (node (lf 1122439) (lf 102258474024971) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 8053768232) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 936849886690279432) (lf 5436416009) (lf 5436416009)) (lf 7449960551)) (node (node (lf 927837191354318982) (lf 116556286296071) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 100061329932340) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714443) (lf 8560027928508030550048) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 85766202261532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 12765570287955624935450) (lf 855785096081817648) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244337)) (node (node (lf 10478164982626875768844) (lf 85769960734748) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911309487) (lf 1053952271081717832) (lf 105015911309487) (lf 105015911309487)) (lf 195720318304292) (lf 3506533))) (node (node (node (lf 684626317392527492) (lf 94566053412875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11074289796) (lf 7527091331768779194412) (lf 11074289796) (lf 11074289796)) (node (lf 58829979623499) (lf 828743704692031500) (lf 58829979623499) (lf 58829979623499)) (lf 1958097)) (node (node (lf 10805715081) (lf 7526974227183351070744) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 128649974513716) (lf 97318390292621) (lf 97318390292621)) (node (lf 941365585509941392) (lf 8560289137286418513952) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 18143619768329) (lf 819740897712701468) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 918836583665762362) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 999910180299456586) (lf 761941) (lf 761941)) (lf 3440955)) (node (node (lf 4228112411) (lf 94566053412904) (lf 4228112411) (lf 4228112411)) (node (lf 1630403) (lf 981896877006602316) (lf 1630403) (lf 1630403)) (lf 135805324288199) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 5771788328) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1053958868151484500) (lf 14161600707) (lf 14161600707)) (lf 127008828350631)) (node (node (lf 106507) (lf 112155286732807) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 7527109346167288709164) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 8191020978444014092300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15638077617)) (node (node (lf 14027202705) (lf 837753097467265048) (lf 14027202705) (lf 14027202705)) (node (lf 96768634470540) (lf 981894675969933364) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839151171) (lf 7674593222366639472676) (lf 5839151171) (lf 5839151171)) (lf 3326223)) (node (node (lf 1677893641) (lf 954848888547082268) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669463) (lf 900822185827434554) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 1071978769453793374) (lf 6241755165) (lf 6241755165)) (lf 3309887))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 35736342732817) (lf 102262634922024) (lf 35736342732817) (lf 35736342732817)) (node (lf 116561924391044) (lf 828744803935240200) (lf 116561924391044) (lf 116561924391044)) (lf 8121032777)) (node (node (lf 95118293049477) (lf 918836583665713163) (lf 95118293049477) (lf 95118293049477)) (node (lf 22542605918217) (lf 8043681230626878980140) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8560199054298754662412) (lf 44535388921869) (lf 44535388921869)) (lf 135255098540210)) (node (node (lf 14161240211) (lf 819738700836945944) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 8053768244) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 8191291207615796346916) (lf 47834326425623) (lf 47834326425623)) (lf 3391773)) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416630936) (lf 1053944575440011322) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 8781695136252470034526) (lf 122610177917086) (lf 122610177917086)) (lf 3244363))) (node (node (node (lf 1122437) (lf 900805696441352220) (lf 1122437) (lf 1122437)) (node (lf 3422855203) (lf 981896874993221672) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 828753600028393480) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130857656139946)) (node (node (lf 81605370723245044590002182) (lf 109960223457352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 94566053756972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1044936278686892054) (lf 6375989323) (lf 6375989323)) (lf 7986864223)) (node (node (lf 117108525703317) (lf 954846691940007960) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 100061330014262) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120868889) (lf 8191246172719034187814) (lf 8120868889) (lf 8120868889)) (lf 3195179)) (node (node (lf 981886983952629915) (lf 918820091662532636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816283967642) (lf 8053768256) (lf 102816283967642) (lf 102816283967642)) (lf 15504007363) (lf 3473755))) (node (node (node (lf 40133852209157) (lf 94561490010119) (lf 40133852209157) (lf 40133852209157)) (node (lf 3020202019) (lf 837764092583641132) (lf 3020202019) (lf 3020202019)) (node (lf 13490512009) (lf 8560199052099731406856) (lf 13490512009) (lf 13490512009)) (lf 13503516619794991923246)) (node (node (lf 5435957261) (lf 9060679766) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 954865381221548084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8560081971703559094304) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 100615985504407) (lf 981870486713860124) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 8634031089679745056822) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 8560289146082511536176) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 720662262378037388) (lf 1053928082765594652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844126878) (lf 1035937873511891016) (lf 105015844126878) (lf 105015844126878)) (lf 57731273252903) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 100059853537320) (lf 10671579287) (lf 10671579287)) (node (lf 13758963907) (lf 1035944470581657684) (lf 13758963907) (lf 13758963907)) (lf 135805189808295)) (node (node (lf 1155085) (lf 5771788299) (lf 1155085) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 8633913990591875072044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 6272586616372495335436) (lf 120410282221763) (lf 120410282221763)) (lf 974931)) (node (node (lf 1812111379) (lf 7379472332187444281368) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 954875276826345524) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 828755800930730020) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 88520954929289) (lf 1053928081825628188) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 918836584336949306) (lf 105015642742935) (lf 105015642742935)) (node (lf 778327) (lf 7674755370644922777670) (lf 778327) (lf 778327)) (lf 3440961))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 5771886632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630151028807) (lf 6493974564656153624584) (lf 56630151028807) (lf 56630151028807)) (lf 15638257865)) (node (node (lf 774704907479523460) (lf 981886979388424203) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112241161) (lf 7822338316140471222316) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802504204) (lf 8560027921910960783380) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 8121147479)) (node (node (lf 29139004497941) (lf 837753101628162072) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 128650914381876) (lf 16040452267) (lf 16040452267)) (node (lf 8120885333) (lf 828755801064947750) (lf 8120885333) (lf 8120885333)) (lf 3178785)) (node (node (lf 87421711769747) (lf 837755300651417628) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 954875276826345536) (lf 34638576050203) (lf 34638576050203)) (lf 778273) (lf 3457357))) (node (node (node (lf 11074183301) (lf 85770967367708) (lf 11074183301) (lf 11074183301)) (node (lf 11208532131) (lf 981901273039798312) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 8560036922513145774088) (lf 5436416071) (lf 5436416071)) (lf 893035)) (node (node (lf 1695889) (lf 981896874993221643) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 8634112148975479734316) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 210014640521278)) (node (node (lf 954846693886673028) (lf 83570937479192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318457409680) (lf 900819986804178998) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120770585) (lf 8560289140584953397286) (lf 8120770585) (lf 8120770585)) (lf 3326251)) (node (node (lf 18143888236565) (lf 8043735265026314502172) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 128650914381888) (lf 4362592315) (lf 4362592315)) (lf 7315726435) (lf 3408225))) (node (node (node (lf 79790579942186610048679940) (lf 918828887084204043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3557105701) (lf 954857684640104492) (lf 3557105701) (lf 3557105701)) (node (lf 15638077641) (lf 5534689831825006821388) (lf 15638077641) (lf 15638077641)) (lf 16040911055)) (node (node (lf 3288604689) (lf 119854821228555) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 102262634922036) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 7305766425083811184672) (lf 114912858317001) (lf 114912858317001)) (lf 3293449)) (node (node (lf 819738705199775878) (lf 6862963500321660567580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347742228) (lf 1053942375477067830) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 999903583229689918) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 87971467526284) (lf 94562295316520) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926223028272) (lf 954875279242330188) (lf 175926223028272) (lf 175926223028272)) (lf 108203214782563847118798886) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 100061329932328) (lf 14966579351) (lf 14966579351)) (node (lf 13758963845) (lf 1053968763756265558) (lf 13758963845) (lf 13758963845)) (lf 9076843046387410583718)) (node (node (lf 81000833945388945089052676) (lf 8053489675) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 954857684640202796) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 8781343810401557757964) (lf 129207314800843) (lf 129207314800843)) (lf 679987)) (node (node (lf 10134659219) (lf 8633850929201975492632) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 116554004594740) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8560081973902582349860) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 101715631349909) (lf 7379517370382741323804) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 8634031091878768312378) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087639) (lf 8560226107782356140102) (lf 6376087639) (lf 6376087639)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 83571943735320) (lf 1409359877) (lf 1409359877)) (node (lf 725166411895472272) (lf 954873077803057192) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821732469624815622) (lf 6493992579054663139336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 61030076604459)) (node (node (lf 385041) (lf 5771886603) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 918828890037256236) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432077) (lf 855785094202769428) (lf 14027432077) (lf 14027432077)) (lf 974903)) (node (node (lf 46731190509573) (lf 900803494129762328) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 7822257256844736544822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712729) (lf 855785095410728998) (lf 712729) (lf 712729)) (lf 3227943)) (node (node (lf 120407060603027) (lf 981870486714056732) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 112158239719488) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 663585) (lf 3244369))) (node (node (node (lf 188423) (lf 3489988615) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 119852807929896) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 8560081958509419560968) (lf 4899528713) (lf 4899528713)) (lf 892973)) (node (node (lf 1433759) (lf 116557292945492) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 900819985864507444) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 999900282681540634) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 47830836387863) (lf 85765396955164) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 900819989085880374) (lf 3557187619) (lf 3557187619)) (node (lf 50033349713947) (lf 999900283755282474) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 10478164982626875818004) (lf 981870486714236956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228341815) (lf 954873080219074632) (lf 4228341815) (lf 4228341815)) (lf 195720318353506) (lf 3391845))) (node (node (node (lf 79791760605869320014209030) (lf 981879282806915083) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 94569074278532) (lf 6863008545114027376684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747592) (lf 6124985642184786214924) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1958121)) (node (node (lf 10805715085) (lf 128651921129578) (lf 10805715085) (lf 10805715085)) (node (lf 11068532857727317475340) (lf 5771886644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724066449) (lf 8560181050895361425440) (lf 114912724066449) (lf 114912724066449)) (lf 3244301)) (node (node (lf 18143619768341) (lf 774704903586414620) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 1035927977907241014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 999907981276201030) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 4228128799) (lf 981879282806915112) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 112158239801420) (lf 1597507) (lf 1597507)) (lf 135805726957799) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 102258876825640) (lf 35736342749213) (lf 35736342749213)) (node (lf 954875284611940484) (lf 1053962167626055770) (lf 954875284611940484) (lf 954875284611940484)) (lf 8121032807)) (node (node (lf 112709673787525) (lf 954863182198259719) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035927981061849222) (lf 94566053576748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398221003) (lf 8560054939110678544396) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2023603)) (node (node (lf 10403111059) (lf 83568655499288) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 116556286296116) (lf 7449468967) (lf 7449468967)) (node (lf 6376054855) (lf 999900283352629284) (lf 6376054855) (lf 6376054855)) (lf 3277083)) (node (node (lf 828750302635278484) (lf 8043600157037493141532) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 102262635151418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177917086) (lf 8191291228506517274698) (lf 122610177917086) (lf 122610177917086)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 83570936971275) (lf 2483200005) (lf 2483200005)) (node (lf 88521156264080) (lf 1053952271081603112) (lf 88521156264080) (lf 88521156264080)) (node (lf 127007083520195) (lf 8191093033839028895752) (lf 127007083520195) (lf 127007083520195)) (lf 13355938164155175485482)) (node (node (lf 385031) (lf 8053587979) (lf 385031) (lf 385031)) (node (lf 58826892337187) (lf 954857687056285740) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 8191093041535610290198) (lf 5436465223) (lf 5436465223)) (lf 16577781943)) (node (node (lf 86321931657363) (lf 918817892639277080) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 837769594302578742) (lf 35737416605737) (lf 35737416605737)) (node (lf 696393) (lf 999900283486847014) (lf 696393) (lf 696393)) (lf 3375401)) (node (node (lf 120409073901723) (lf 8043681221830785957916) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 116556286296128) (lf 102816351084699) (lf 102816351084699)) (lf 876643) (lf 3490133))) (node (node (node (lf 1237127) (lf 116553870016523) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 119854821228584) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 999900281473581064) (lf 57729796874249) (lf 57729796874249)) (lf 7449960527)) (node (node (lf 1187857) (lf 116557293224020) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 1035927976698888244) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972615) (lf 6494001599448057430048) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 900805692213231644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 8486421108292781178934) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 909828291610361904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260721)) (node (node (lf 88521223397525) (lf 8486484144393913319452) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 109959216545864) (lf 105015911309471) (lf 105015911309471)) (lf 195720318353444) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 102258474123275) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 94569074278532) (lf 7822239236948668891180) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 7010429357724455305228) (lf 58829979639883) (lf 58829979639883)) (lf 1958065)) (node (node (lf 11879456905) (lf 8043483061248158040088) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 8053588020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8781695102167609573408) (lf 1728595) (lf 1728595)) (lf 3211535)) (node (node (lf 2214797335) (lf 837755296490618908) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 954865381221597242) (lf 105015777091735) (lf 105015777091735)) (node (lf 761933) (lf 1044946176573243466) (lf 761933) (lf 761933)) (lf 3506491)) (node (node (lf 6375596059) (lf 100059182432296) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 8634112166567665778764) (lf 1663171) (lf 1663171)) (lf 135805324288167) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 119852807651368) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 116556286312532) (lf 15235342531) (lf 15235342531)) (lf 135805726941383)) (node (node (lf 221195) (lf 112155286732811) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 7822257251347178405932) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 8559955859918876213260) (lf 113813212455107) (lf 113813212455107)) (lf 1712305)) (node (node (lf 7674638256168252833928) (lf 83568655400984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119165653132) (lf 1035937872303685684) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151123) (lf 8191102056431446442020) (lf 5839151123) (lf 5839151123)) (lf 3195157)) (node (node (lf 2214797321) (lf 85767678754844) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 8633977048683239768122) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1071984267011932264) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 4362346525) (lf 109955995140136) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 7453178234893030866952) (lf 1630279) (lf 1630279)) (lf 8121032745)) (node (node (lf 112710479093893) (lf 954865381221548043) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241189) (lf 8486403088396713525292) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504266) (lf 828744804740546580) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 819738703118647320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 1035947767908483124) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8560226089090658467876) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 85231410240267290920763402) (lf 837755298369716252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416630936) (lf 109956934729792) (lf 12416630936) (lf 12416630936)) (lf 778333) (lf 3342667))) (node (node (node (lf 10000375941) (lf 918820090991050763) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 1053954470104891432) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 7305658325498614562824) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130857655943338)) (node (node (lf 1187975) (lf 954875276826345483) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 8486484153190006341676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8560199059796312801302) (lf 7449731147) (lf 7449731147)) (lf 7449862207)) (node (node (lf 117108257235077) (lf 981868287690981400) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681310224) (lf 981884780365217846) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 991305) (lf 8560199068592405823526) (lf 991305) (lf 991305)) (lf 3244331)) (node (node (lf 981886983818403986) (lf 8633995046589074866204) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855786745484361882) (lf 1053962166686400576) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007331) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 94567060111404) (lf 22541666230281) (lf 22541666230281)) (node (lf 3557072931) (lf 94562295382060) (lf 3557072931) (lf 3557072931)) (node (lf 128107132035271) (lf 8560226073697495678984) (lf 128107132035271) (lf 128107132035271)) (lf 16040943847)) (node (node (lf 2214731785) (lf 8053768203) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 102260353220660) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 909828290536620064) (lf 5436448841) (lf 5436448841)) (lf 3211529)) (node (node (lf 100615985488019) (lf 1053928081825529884) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856932) (lf 954863184614424630) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 891817192172601406) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 87971467575444) (lf 94561490010152) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015575691422) (lf 1053952272021405768) (lf 105015575691422) (lf 105015575691422)) (lf 65428391780423) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 900819985864507432) (lf 12819095707) (lf 12819095707)) (node (lf 14295834819) (lf 1053958869091172436) (lf 14295834819) (lf 14295834819)) (lf 9076870068535266394310)) (node (node (lf 42333143932933) (lf 119852807651339) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811120685952419553286) (lf 837764096744439852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 828747003226963980) (lf 129206375243971) (lf 129206375243971)) (lf 974899)) (node (node (lf 5570207763) (lf 7527046284777389129752) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 112155958018100) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7453250307880231714852) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 101715631349911) (lf 85769960456220) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322663) (lf 8043699252721969889338) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 8191264204709729747014) (lf 6376054815) (lf 6376054815)) (lf 3506497))) (node (node (node (lf 873787397950718084) (lf 3473791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631641) (lf 126450682822696) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (lf 15638249672)) (node (node (lf 918820095555379332) (lf 102262634921995) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786647049) (lf 918828887755554860) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 828753600833699860) (lf 14027432139) (lf 14027432139)) (lf 8121147447)) (node (node (lf 46731190542357) (lf 954846689523925016) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 837769590544482358) (lf 12819226791) (lf 12819226791)) (node (lf 5839167513) (lf 828759099599880230) (lf 5839167513) (lf 5839167513)) (lf 3277089)) (node (node (lf 102815008792731) (lf 918820090991345692) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 112155958018112) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6376005665) (lf 3490125))) (node (node (node (lf 1220741) (lf 981870486713761803) (lf 1220741) (lf 1220741)) (node (lf 11476967587) (lf 1035944469373550632) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 8781397851398063046664) (lf 57729796874311) (lf 57729796874311)) (lf 7315742797)) (node (node (lf 1302663) (lf 112158239719431) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 1035922480349102124) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7453250302382673575962) (lf 14027448523) (lf 14027448523)) (lf 210014103650366)) (node (node (lf 954848892909928580) (lf 981868289704280088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 8043681236124437119030) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8781650069469870669862) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 8633995070778330677320) (lf 4362592311) (lf 4362592311)) (lf 7047241765) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 954857684640038919) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557138469) (lf 94563771777068) (lf 3557138469) (lf 3557138469)) (node (lf 14027399305) (lf 5682263784414951669772) (lf 14027399305) (lf 14027399305)) (lf 16040911023)) (node (node (lf 5436088337) (lf 126451891093511) (lf 5436088337) (lf 5436088337)) (node (lf 11068262641749675245580) (lf 109955995140148) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 7674701306558673305632) (lf 14027448525) (lf 14027448525)) (lf 3326217)) (node (node (lf 819742003801809030) (lf 774704902110019612) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 100063611895862) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 1044939579503476798) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 1302559) (lf 918828887084204072) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 981896874993303628) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777123) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 1035927976698888232) (lf 14966841503) (lf 14966841503)) (node (lf 14295834757) (lf 126451891093590) (lf 14295834757) (lf 14295834757)) (lf 9076870068535266164902)) (node (node (lf 81000834017446539126980612) (lf 837769590141796359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 94563771875372) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 6272631652368769122316) (lf 129207314768067) (lf 129207314768067)) (lf 1666396739890462770)) (node (node (lf 10403094675) (lf 774702706844860440) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 1531274456545771540) (lf 855785095276511268) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3162395)) (node (node (lf 101715631349897) (lf 7527091322972686172188) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925158) (lf 954865383637680186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087631) (lf 8560289158177139441734) (lf 6376087631) (lf 6376087631)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 83571944112152) (lf 2483101701) (lf 2483101701)) (node (lf 88521290514584) (lf 109956934729768) (lf 88521290514584) (lf 88521290514584)) (node (lf 98531217821735768226848774) (lf 828752500516749320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13355938164705535475786)) (node (node (lf 647185) (lf 126452897726528) (lf 647185) (lf 647185)) (node (lf 10920940892388331929636) (lf 954857684774584364) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114362968260748) (lf 7453178242589612261398) (lf 114362968260748) (lf 114362968260748)) (lf 7986798679)) (node (node (lf 46732801187861) (lf 8043681219631762702360) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 837769592020877366) (lf 1450033) (lf 1450033)) (node (lf 8120885321) (lf 891813892429758502) (lf 8120885321) (lf 8120885321)) (lf 3260711)) (node (node (lf 120409073885339) (lf 1035913683047809052) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 116554004594752) (lf 105015911276715) (lf 105015911276715)) (lf 1585318752055590944) (lf 3342673))) (node (node (node (lf 319495) (lf 3489988619) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 855785093397463048) (lf 57729259986953) (lf 57729259986953)) (lf 7315497005)) (node (node (lf 1695903) (lf 981901273039798283) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 918834384642424884) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 6125057710773940551712) (lf 13893198023) (lf 13893198023)) (lf 3252619)) (node (node (lf 47832447000599) (lf 819740897712603164) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 7822338321638029361206) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287955625001034) (lf 1044936280029069354) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178801)) (node (node (lf 10478164982626875817996) (lf 1035913683047989276) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228341791) (lf 981894675970048072) (lf 4228341791) (lf 4228341791)) (lf 1603340847951921188) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 1053936877918584839) (lf 110511187370117) (lf 110511187370117)) (node (lf 11544076450) (lf 819749694476828716) (lf 11544076450) (lf 11544076450)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (lf 16040927441)) (node (node (lf 11879456909) (lf 128650914381835) (lf 11879456909) (lf 11879456909)) (node (lf 11068532859376786243596) (lf 119852807749684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432081) (lf 8560199065293870940192) (lf 14027432081) (lf 14027432081)) (lf 3293453)) (node (node (lf 13745439023113) (lf 8043555121041219354652) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 1053942376416755766) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869901) (lf 1044943977549987910) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 6375612447) (lf 1035922479140667432) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 8486484170782192386124) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 2214846493) (lf 954865381221548072) (lf 2214846493) (lf 2214846493)) (node (lf 112163609395332) (lf 1053968764695822438) (lf 112163609395332) (lf 112163609395332)) (lf 7047274569)) (node (node (lf 95118293082253) (lf 100064618528822) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981531652230) (lf 7527172396562072010796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173263995074) (lf 855785093665898508) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1859795)) (node (node (lf 12013723795) (lf 83570937200664) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 119852807929908) (lf 7449600047) (lf 7449600047)) (node (lf 6376054807) (lf 1044936279626416164) (lf 6376054807) (lf 6376054807)) (lf 3293467)) (node (node (lf 828750302635278472) (lf 8486322014807327686684) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 8634058113476532584506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062686) (lf 8560226109981379395658) (lf 14967062686) (lf 14967062686)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 774704900767711243) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 109959216431144) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 8560027915313891016712) (lf 127007486189767) (lf 127007486189767)) (lf 131407411765419)) (node (node (lf 385055) (lf 109960223178824) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 981879282807259180) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 828753600967917590) (lf 6376005711) (lf 6376005711)) (lf 206716307161192)) (node (node (lf 117108257235091) (lf 918817894920978456) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416572945) (lf 900819985864589366) (lf 35737416572945) (lf 35737416572945)) (node (lf 991317) (lf 1044936279760633894) (lf 991317) (lf 991317)) (lf 3457321)) (node (node (lf 120409073868947) (lf 8633977032190565351452) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 119852807929920) (lf 104466155454634) (lf 104466155454634)) (lf 811043) (lf 3359067))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 126451891093544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028745) (lf 1044936277747367944) (lf 7047028745) (lf 7047028745)) (lf 7449960495)) (node (node (lf 1140957193) (lf 119855827861590) (lf 1140957193) (lf 1140957193)) (node (lf 1053944578930204834) (lf 100063611633716) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714439) (lf 828753601639006240) (lf 16040714439) (lf 16040714439)) (lf 3449251)) (node (node (lf 84023517546408279848181766) (lf 918820090991149084) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 918834387595395126) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 999900284157935664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 88521223397517) (lf 8634058096983858167836) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 8486484168583169130568) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 3359079))) (node (node (node (lf 900799099506311300) (lf 9060220980) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11544076420) (lf 819749695953223724) (lf 11544076420) (lf 11544076420)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040730801)) (node (node (lf 14026940553) (lf 8633778871607937433624) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 918844280247222324) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 6494001601647080685604) (lf 5839167571) (lf 5839167571)) (lf 3244303)) (node (node (lf 1677910025) (lf 85766202359836) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 102260353269818) (lf 135802505339063) (lf 135802505339063)) (node (lf 761885) (lf 999913478834339920) (lf 761885) (lf 761885)) (lf 3522875)) (node (node (lf 4228112407) (lf 4295393320) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 1035940072535146572) (lf 1728707) (lf 1728707)) (lf 128108608413863) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 8053489704) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (lf 135805726941351)) (node (node (lf 352267) (lf 116553870114827) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 837764094462738476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 8781316788803793485836) (lf 120410416455883) (lf 120410416455883)) (lf 130857454665904)) (node (node (lf 1204243) (lf 1035911484024356888) (lf 1204243) (lf 1204243)) (node (lf 96768634421388) (lf 1053952271081603124) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 8560036937906308562980) (lf 14698586323) (lf 14698586323)) (lf 3227925)) (node (node (lf 88520954929301) (lf 981870486713958428) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 900822188109135930) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087639) (lf 8191291221909447508030) (lf 6376087639) (lf 6376087639)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 4362346521) (lf 112155286831144) (lf 4362346521) (lf 4362346521)) (node (lf 47833655337027) (lf 6051252706886319079432) (lf 47833655337027) (lf 47833655337027)) (lf 7047028777)) (node (node (lf 112711552835717) (lf 102263641784378) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663433) (lf 8633977040986658373676) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 7453178241490100633620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 991351)) (node (node (lf 1220629) (lf 837753099346460696) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 119854821228596) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 8560289139485441769508) (lf 65426780905495) (lf 65426780905495)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 8043618171436002656284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515672) (lf 1053952271081603136) (lf 1515672) (lf 1515672)) (lf 6376103969) (lf 3375437))) (node (node (node (lf 11074117765) (lf 954848891969896476) (lf 11074117765) (lf 11074117765)) (node (lf 3422871587) (lf 112158239719464) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 7674593206973476683784) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 129207784521898)) (node (node (lf 1302673) (lf 112159246434380) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 8634058105779951190060) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7453205266386399789082) (lf 6375989319) (lf 6375989319)) (lf 210014640652382)) (node (node (lf 117108525670533) (lf 1035911484024733720) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 1035927976698970166) (lf 11879702701) (lf 11879702701)) (node (lf 598041) (lf 8781559997477323096102) (lf 598041) (lf 598041)) (lf 3260715)) (node (node (lf 981886983952621714) (lf 918820093944234012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 119854821228608) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3539291))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078370853) (lf 900814488306352172) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8560289124092278980616) (lf 114912455614601) (lf 114912455614601)) (lf 16040943823)) (node (node (lf 3288473609) (lf 119854821228551) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 981886979388424244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 999900283084193824) (lf 5436448785) (lf 5436448785)) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 85769960357916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856916) (lf 981884780365398070) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 909831590682116158) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 87971467575436) (lf 819749693805658152) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 954875276960628812) (lf 860289795624386718) (lf 860289795624386718)) (lf 61029808136231) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 918834384642424872) (lf 14966579355) (lf 14966579355)) (node (lf 14295867587) (lf 1053962166686400598) (lf 14295867587) (lf 14295867587)) (lf 9076870068535266394278)) (node (node (lf 42334217805837) (lf 128651921014836) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 900814488306450476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 7305604284502109274124) (lf 129207314784459) (lf 129207314784459)) (lf 811091)) (node (node (lf 1812127763) (lf 7822194189957278826520) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 981896874993221684) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 828759099465662500) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 101715094462601) (lf 6863008536317934354460) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322647) (lf 918836586618650682) (lf 135802505322647) (lf 135802505322647)) (node (lf 778319) (lf 8560199086184591867974) (lf 778319) (lf 778319)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 128649974513704) (lf 88521223381137) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 8560009900915381501960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 116557292929088) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128485) (lf 8043699245025388494892) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 8560036929110215540756) (lf 114912724082829) (lf 114912724082829)) (lf 974951)) (node (node (lf 46732801155093) (lf 83568655597592) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 7379535399074901999670) (lf 16040452263) (lf 16040452263)) (node (lf 712777) (lf 7305703377987562766374) (lf 712777) (lf 712777)) (lf 3162407)) (node (node (lf 120407194837147) (lf 954848888547180572) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 981896874993221696) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 761937) (lf 3178833))) (node (node (node (lf 1351813) (lf 85770967646236) (lf 1351813) (lf 1351813)) (node (lf 12013838499) (lf 1053958868151468072) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 828759097586614280) (lf 44535120453641) (lf 44535120453641)) (lf 7315742765)) (node (node (lf 1433735) (lf 112159246712908) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 1053936878858616876) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7453277323980437848090) (lf 14027448519) (lf 14027448519)) (lf 3187075)) (node (node (lf 1237015) (lf 1053925883742339096) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 8486403093894271664182) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 8781695105466144456742) (lf 51133398212635) (lf 51133398212635)) (lf 3440941)) (node (node (lf 15944730714125) (lf 8634031075386093895708) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 918844283200045128) (lf 4362592303) (lf 4362592303)) (lf 7315677221) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020201989) (lf 981879282806980652) (lf 3020201989) (lf 3020201989)) (node (lf 15638012041) (lf 5903624713299868942348) (lf 15638012041) (lf 15638012041)) (lf 131407411994831)) (node (node (lf 5436219409) (lf 126451891093515) (lf 5436219409) (lf 5436219409)) (node (lf 11068532859376786292772) (lf 112155286831156) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 8191210140623480274976) (lf 14027448521) (lf 14027448521)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 8486484158687564480566) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 1071961177267748926) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183)) (node (node (lf 2214846491) (lf 954857684640038952) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 1035940071327055948) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 128108608643271) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1053942375476805672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867525) (lf 128650914381910) (lf 14295867525) (lf 14295867525)) (lf 9076870067985174806694)) (node (node (lf 81000834017453136196747268) (lf 900819985864507399) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800901554310) (lf 981879282807078956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300482) (lf 828753600296828940) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023651)) (node (node (lf 12013707411) (lf 900803493190074392) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 1035944469373550644) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 891813892295540772) (lf 14295916693) (lf 14295916693)) (lf 3195163)) (node (node (lf 6789122479188201341064) (lf 7822239228152575868956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 981886979388653626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 8781650087062056714310) (lf 6376054863) (lf 6376054863)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 1053925884748972056) (lf 1409392645) (lf 1409392645)) (node (lf 88521290514576) (lf 981894675969933352) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 7305649318299359805448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13355938164705535475754)) (node (node (lf 253963) (lf 8053587975) (lf 253963) (lf 253963)) (node (lf 10920940892388331913224) (lf 8043735273822407524396) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 828750302432985110) (lf 1695823) (lf 1695823)) (lf 7986798647)) (node (node (lf 83417800140907063963435012) (lf 8633977029991542095896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 8043618185729653817398) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839069209) (lf 909828290939273254) (lf 5839069209) (lf 5839069209)) (lf 3309863)) (node (node (lf 102815008776339) (lf 85769960554524) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 981901273039798336) (lf 105015911276699) (lf 105015911276699)) (lf 1859683) (lf 3391829))) (node (node (node (lf 581639) (lf 100059182333963) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 128649974693928) (lf 15235080355) (lf 15235080355)) (node (lf 7047094345) (lf 891813890416492552) (lf 7047094345) (lf 7047094345)) (lf 1957999)) (node (node (lf 1695919) (lf 1053958870097805396) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 954863182198259764) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 7010501426313609642016) (lf 14966972619) (lf 14966972619)) (lf 3260675)) (node (node (lf 84022336846697872777953286) (lf 837755296490520604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 918834385313693750) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955625000986) (lf 8560181056392919564330) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211569)) (node (node (lf 10478164980977407000588) (lf 1053928081825906716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96111964126363120197550110) (lf 1035937872303800392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 195720049868836) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 94566053412871) (lf 110511187435657) (lf 110511187435657)) (node (lf 94569074278532) (lf 7379517379178834346028) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829040083011) (lf 6493920523659648335884) (lf 58829040083011) (lf 58829040083011)) (lf 16040927409)) (node (node (lf 14026940557) (lf 7379400274593406222360) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 126450682822708) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 8191291205416773091360) (lf 14027399313) (lf 14027399313)) (lf 3326221)) (node (node (lf 1677910037) (lf 774704905868115996) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 900822184887844922) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 1071965575314260038) (lf 6241869853) (lf 6241869853)) (lf 3391803)) (node (node (lf 2080595991) (lf 1053936877918584872) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 8634058123372137234508) (lf 5570617411) (lf 5570617411)) (lf 131407277777063) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 4362346527) (lf 102260353220648) (lf 4362346527) (lf 4362346527)) (node (lf 116561655906436) (lf 5460866824533992112136) (lf 116561655906436) (lf 116561655906436)) (lf 7047274537)) (node (node (lf 112710479126669) (lf 981884780365135883) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 7822320301741961707564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 999900281742016524) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1859763)) (node (node (lf 14161207443) (lf 819738699360550936) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 126450683002932) (lf 11879702699) (lf 11879702699)) (node (lf 5839052823) (lf 1071957877390688292) (lf 5839052823) (lf 5839052823)) (lf 3326235)) (node (node (lf 828750302635262088) (lf 819740902141902876) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416630936) (lf 981886981401952314) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 8781695125257353756746) (lf 122610177917086) (lf 122610177917086)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 85770967089180) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 954875276826345512) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 8781388844198808289288) (lf 927851487757353094) (lf 927851487757353094)) (lf 129207851638955)) (node (node (lf 647199) (lf 1053952273028038728) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1035922479141011500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 855785094336987158) (lf 7449747535) (lf 7449747535)) (lf 893021)) (node (node (lf 117108525670547) (lf 954846689658306584) (lf 117108525670547) (lf 117108525670547)) (node (lf 91880723694654925561987088) (lf 918834384642506806) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696345) (lf 1071957877524906022) (lf 696345) (lf 696345)) (lf 3522857)) (node (node (lf 837756402579759250) (lf 900805695434719260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466155454618) (lf 126450683002944) (lf 104466155454618) (lf 104466155454618)) (lf 7181492323) (lf 3391835))) (node (node (node (lf 1630343) (lf 9060679720) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 128650914381864) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 7674737322161552801800) (lf 14027399367) (lf 14027399367)) (lf 7449927759)) (node (node (lf 2214731789) (lf 126452897726550) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064422562) (lf 102258876825652) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040845519) (lf 7010510433512864399392) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 954848888546983964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 954863182332723254) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 1044936280431722544) (lf 122610245066955) (lf 122610245066955)) (lf 3326257)) (node (node (lf 86322065875085) (lf 981870488727535644) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844192430) (lf 8634058121173113978952) (lf 105015844192430) (lf 105015844192430)) (lf 61029942616135) (lf 3424615))) (node (node (node (lf 900803497552822404) (lf 109955995041799) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1368103) (lf 819749698234925100) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7453151215494289850380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1908945)) (node (node (lf 11879587985) (lf 702645112806801432) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470564) (lf 954873077803057204) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 828753601907441700) (lf 6107603027) (lf 6107603027)) (lf 3260687)) (node (node (lf 18143619751945) (lf 900805692213329948) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 1035930175722225722) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1044949475108126800) (lf 6241820749) (lf 6241820749)) (lf 3244351)) (node (node (lf 6375596055) (lf 109955995041832) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 1053954471044661324) (lf 1859779) (lf 1859779)) (lf 131407143526599) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p36008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242174f1b87160f9a78cc05d0642036278ac1f9010a3c5278bc36f1cc13c560878f1386de3aaa785cf0b093d3bfe07384c11dfd3c3e25c805107ea3c3a788c0511e1f113c2184f0d81ce131c2f18efe9e133c240614f0b804a0362784c6fd1d5e01ba381c70301853c1e028817902b13c1631984829e070db414b4f019d5e1eca77fc2b308aa1b5602886d49dfb1be4061427d84fa0a223ffc81b0ffe1a52504c3cb14113bee02882a3006a01aa77cceaf0eb13bde25984f89deb05e407282a7061a3982779c3e9068939860288e890f921cdc1438011000e3982744c0510dd61c447444e799cf20a323c0c7f50f013bc673e87189ccb005c0618e650da11d263e4874882d7016c0b54eef849a0c0a3cec7850f393bb63e4871c8ddf1bbc0614eeb849a09ca37dc6fb01853ba607a834a9cdf092c7374ee780a20374048806d1dcb3abc3794ee3821e055a15fc3ab057d3b862b885010b0e155a726c05d1c993b7e19183e29dbb021c15f4edb86760fc276cc3cb07d53b5e414877790361dda37bc7b50f0a1bda21fc05f099e0fe421f46f58e921f2437a4ed581ea0bf41a54e9781ea0bf474b4ed390121e2a768c321052d3b3e35e86c1100e206c40c473d8ff61cf2741c0c7019a3a0a766c05b022605aa726c3211c993b2e35386bc9d9320a43dfc81b0f7d3b1e32b860e9d8b1ab435e837105520faa404c80b10111c0638080c28f6f206c3db4ec386a20d9a71cc3eb0eeb38e43ba4ec18d62162c3654ebf86a20d9275ec20d07cd3aee30d8dc49d730d5c1e983ae9ca303cc7284825904e20947224eb781f2062c03c4eb589a60362759c4df0b3d1b6e07886da9d530d447544743818639943a1474190261d02758c2450bce0a3a399c8030e653abe40186e69d5b05e41154eab80a6030c73d815e9d530d9471383ae9d4f209c3ba4ea5820208e2751c3651d0b390c35e46f19d0a1bc2750c7431d0b3a141a04e9f902a1bc274ece550681372e34a86c11b961ff274dc6e10d953a663708e449d2f011c0554e8d810e01541228e8d05821cc474ac8150e8539e673c87329ceb015474646ef8df2204c377472f81c20bac1a046db807a02aa36cc79d01861b6c38146cf8e5e1cdc36786d90dc61e6c73a4e938dfa030a36ac0c30df21bf436786d50dc61e5c73ace7500dd3a4640187969d1f1cdc3e4879a9d1b09141444e8b87ea149421b4e8980d600140ab4de580823792743c6f11d0b20543ab4e83807e01e2740c4cd01b139fe73d80c29cef39dc0614e7d90061c3273dc70d1cf3200c37e4e778dfe37f40ab475d8db21d7273ac009086139460f08e508e13204c3844e7380a600d407281791ce301ac729c0c31ca61b8a737c32d00ba0de414b471b8fea1c6a736c45f0839397672e872e9cd707dc0ab4e6990261cba733c05900f11c5e40a87168f27204c3c94e65902a1bea731c0c706951c3e38787f50e6939860ab806b1cbf1c2472ec8130dc51c1640a87049cb71b6439b4e5990521fae40d87ea84fb1cdc06186d90e0109d613a801d04f9395e12282869cab030c3aa8e5390261be2728c0450155393e02e832d1c9b092c14b407f80b201fa725c05f07f2110a724c01f005609ca6edc0431bb536e636486e1904a1b8440bc8170d810f863538db887bf0f8406983de8ee703541f146df8dbe1dca713ce270ee9391e12a82570d45391635386ca9c47388c3ba4e43900e1d8e40d87628dbb202436e878b07d5390619a83ea8f5f1b3c3d784e89c7f040411b4e3d842a0f8c06b85a09c5f1b042da8e2f103138ee6f9802c9c731b843c34e378d661b2a71ac22707d938ce1f683731c631e1c3b6c8270ed938be40d87ca9c5b08941f64e2b828607923b2c76507da1b743c54e29904a389e41387609c4b0d9c6fac6c11bea1d92400c8010d291ee640587b88f7b209c3de4e23904e2012710c0ff0695387e36e877106e538761df83c106be0b6270dc80b0ec9386619482d69c2f0c9c16c4e158d660f341b84e13849e09341e14e11877e0f0c1268e0f86520b62706c05901f601e26eec4011bb9382e26a8401093d382651f862517d5317e6308c6508a2317a703c3411c0b1cbc40987549c07031c065859a98c3115c2258c609c03017c21f40018012001400084bb0896147c21781591bff1e646fec7f50e1d17e622085ef8bde17e43514dfb81a200b26fcc5db1bef1b043ea8df5901620726f9c24f04a21a8a6f8c05f09aa10fa6f7c4d7093d37b626f80d89bd708242cd4de98b1216d2119c0f9040a062c1194de781f201640ca8078847703140668236846b08ec06382349bcb0164238807c9bc7034c11b4de180b203ec03e4ddf80b211bc03e4ddd89aa125a118c2090461375e1fd8dd68b3b133c02f845f07f211022ccc59d01aa16626edc05901fa11b403e4dd9841213442cf407b80b203f4236807a9baf12b426684969bab133c233843e9ba71b041f5881910361e226e8c57508f219346e7c5551b9b1b043de8dcb904e205a6e4c32b05b5371e12982d69b8b1af42ea8dc3900e1f4e40d87d29b830bbc6dfc6c10ea21fec40f4dbd8c1236ba6ddc5710aad36e635e86c9100a36de41388249b6b048c0e04db38a12142c0164db186ae0f241d64daf84a60c9c14f4dad8ae2161c6d5c5010aa936a629885451749369e2988545169536965e1852f1751) (ReplayFast.packedGroup 6 0x3f663d7806e9faf082408089a09fab014c29288211bfe057a7e9c1d101213f4618783e907ad3f3e2e086409f9b0c3c1f487010f060f5a7e5c7af00d93f2601e80ac9eaf046c7ab4fc78416046c0df4fc58ac236d27e1c5df0cc53f06191834a9f7f03ec6efc0431bbd3ef60fe836f02ad3eee28c84209ebb06fc0e181230acd366e2e48f5c9b1b15342cd4d8b89a21682302c605097a131c6c546059b3612ec6c644058bfe18143514403880a100c3514743810e0c541d587429f733a541624fb79cba0a22771c36f1dc61c3c1434ca38d06328a7dac7f50f8215527d9ce1304f13ec611f8efb1cba0a1a7d7c46108813eb602d821101b13b9677280929f573e7c1f14f398626091404380551d261c0439987491e713ea62b886d69e97063c7a54fa7862e3a4a7d2c0d709f13e8e2a681a89f430eac0fc81a49f3f0f941ac83c29f3b0c8c10a8f029bdb08546f64f9b8cce03627ccc11302dd3e5e786841e9f2b136c2234f93861a17843314ded866237b27c8c7070de53e3e1fc8f8d89b638027c5c35107590f761b683dc9f13133c7004f8786ca1d8c3c483ea9f0b1184700401782b237f400b4f83899e13e27c0c3f91c013dfe1fc841a9efb00ac20e4f7b8f9e1c0c371879d00de00242174f799d5204da7bbc30d0bc2381e70382889eeb14940af4f7387f2111a37ac6f501213ce61438f3905893dc63ae83449edf17742234f6d89ba11127b5c6950ec13da61988f6789ba03627b2c33107c53d8e6fb85d89d430c2c7504f438e1239aa79cc36d1e6f0ea41ee4f2781ee12cc0574ef386163bca78ac6c11e231e3c1f64f0d87fe0ff43514f0780d6397c7354f05897e13a277fc33107c93bf63b687609deb0c2c1718ef384823a8675082c09dcf03e40c8803f807e399a758c10109f11bc63788090873705e4735439387261a6c1cd4e8f9d1e10c237ec05d0df9165610085948ddf020c377427d80aa09f273cc0551cf117e602f85f89d1b022477f4e8b861a3c3236cc4c10db11b3e02b86ce9ce707c473942bf810e0afa6d2c30f1de531860448f0498bf0224793482786323c52411c0571d6120862618e8a903f020c773481b8c32317a40ccda91b491bfe02c86fe902b017c79c481380be3cda405c1f11e0d200e0f88ef4900312ec78847fb86263a323fcc45918c101be028806e80d70144035407180a201c2036c05100d901ce0288072834b02140d2428780aa0a1a04ac0830129025e04180968583021c16041a7810a069a0d4c085035110ce02b84328863015c21840918106024223fc08908fd10be02b842e886f015c21b443580ae10d2145c05505150a3e02a828e85130154144428d80aa0a320afc05302bd0566029815882b7014c0ad415d80a605720abc05302ad11f6044847c8903022424040938106024a162c0870589120e04484828587021c161407980b601e23fbc18d1e851fd640588008fbf202c3ef477190161dc23eac80b0fa91fc640d88188f53206c3d4474d90361d32391c81b0e451b4e40186d28fc7200c3f1470790061c1a3e7c8131df91e7e40987f08f23204c3cf478f8f221e3a3bec7910ef91dae3c8876a8ea71e443a9473f8f221cfa394c7910e511f363e787cc8f8b1f3c3e247bb8f9e1eea3d6c7cf0f591c9e3e787268fdf1fec3f747e18ff61f823d5c7fb0f551f5e3fd87d68d2b209c34a47e9904e1fa23eec8270fb91e163c287f88fcf1e143f347b58f0a1ed23e4c7c90fed1f963e487e48e5b1fd439646d1902a1b42360c8230d81207641086c09033206436047fd903e1b0236bc81d0d811a563fe8694802f1b5c00b46d38da6005a368c6d1002d3d861d581f9062a0f5a72bc0551cad39ae08780531cd53d7e078803d1ccd3ca62678f289da301747684dd580be37526dec05d1b790a5e02e8296853f017414f429b80ba0a6a14cc05d05310a7602e829c8883017c220416780b6059a0b7c05b02dd020602c808082d3016c0b4407d80b201f2221c05f0885111602f84449be310046f84de1808237826f2c0fd1bc936be02e8dae9d6f016c01e8eb69ebb171c0164f5b8ece1d463fd87508dcf1b9c40187591de53d661538ef282db016c0b64f5780b608140c581669eab0c3c07583e9067d3d4e15083409dc707e402a836f1dc53d461f483428b2b164c2ca8eaa888f017c2234f4f9cfa1dfa776c2090b411e0e3e487828e6f3bb439b4f4d8b162af23d2c7850f493d2e0208e0c80f300fc03c471590261c527a4c08301c20bac01c80909e8f083c7814f4584d637127a1c05d040a0dfc0b34f41849609e23a1c743058901ee021807a9e7f0cac338455380b2010403e454f8aa6153c6e54f3d89b6185a37fc62b00f9030e37f80c29e7701046f34f3988d201f279bc1031e6b133c06c4f338a023742781c1031343134406c46ef8dde02524c7c98f079a2682386c18b00b605a400d8eb680f3062403c46fd80a2030c02886fd10061c3478181569e630b841a0422b87d208aa797c0871d551ebe3c986e28df3030c3d786f88db3014404486d91e1d3cb638b87949e57382c30b4f2980ba11942fe84449e4f0fd47824e799cf2030a72bc3131cad3c960818f209e471e543d0c8150f413c8618f80d89e3f014406186f910261b8c037800704f93c761a480d89cf7030c73d81588f2f030c37c86fd1026200c371879700da)) (q (ReplayFast.packedGroup 6 0x9243fc8c648493114c12440f181e23f228c2c2f71dd5460e2838568a303083c818517f81c612fc377517d8d463c348bdc5c50059385e2fa910a9a23094c70b4d019a020a9c688512d89ae44b28bcc5c7091a19028bbc0ff047145d62948531177545ce10883e4a2e30b3c17f516f86420a628b6c2f922d7012405551698ca2174a86dc6a90b72436c35e51678a7a14c44695165869e372a886c5e72219458e0ee80aca28708fc8a1516183e203ac73d515f86da3af26a9cd831af218cc6a9515d83fe456e2928158883712b46eb90230835456628981389a230a8c6884f91806e037c7c8515786de200a04ac2eb012945560b8836d0745454e3b5836aa2a31af47218366a29f039c153830d0f9e39ec371800500d5453622984591ae1452e122827ca29342c42ed4e75862639d27d8c2a31f61451e1b683e4904b2094765514598ae112c62c46f385d63a72215c30d047e0bac377809508561bcc3998288a2870a8488a5141836a444289fc763215d092622c845d1b25091e12482470d2944f63cc8e911bfa3a4c005815898a716ec32585d49897314c625513b909e089445c51398b72174a89bc3191e2d18563b1836a8c23185434b86109f2307447c851358e12055a899c6a70d8d44c62478640a25f151429788e2a25b158c2cf512b87963912894c3f508f942060fb9080a24f201c892c76306c9448e1358ebe9f23024c7c881389fb700540038fda9f0f15c474d4efb9df61b8c14287ce9a5f0d3c7c34d019a020ab46974da39ed60d926cbd0b106c932a677c8340994b05ec611417582ea05e40bf8ca482eb32a40ba8cb69a9b0a3c387815e9a87365c6a58d430bbe35326cbcda31b2a17846cb4da38bc6179c6d15121879a38dc1f5911f8f1e20c2629c2a118a5340e0da81e4985730a41548c2a99b70aac1598cda9873340c1558c38a23b0a9c1518d0ea2370a8c63251198dd21e64227842f001201b288bc63d0c7e18327e8c1f31fa14456186827c8d9f1b3c144511385be44461ac83bea21f08fc886c31b0511442e26e8440a21317f48444ce399c60a9c67051078cde17043064f1b865a3c6a882c0cb019219c2881c4b122030fec24b50ff81fe08da87ece47052d43ee2a881a8a1f307dc087815ea1ef03cc0ee80aaa1eb102435150f3830e05a2878c313051d43be0268473083943b608f816ea1d7077c81850e983fa057a873c0f100f9439687287388e970b043a590e58f0a198a855d0ab0cc5438e23a856aa1c31ff43f78634a1bf1fbc3e150dd80ba036286dc8070fa6174a86cc65121a9435e2dd85d2a1ab188c2e950d3840e417a868c6351cb21b1a867c7ad0fb1433632a808f21971ff43d584aaa193122425a50c78ae216242aa50c581520c0a861c65304d20cec17a50c1879a0fb285fcd2b1a6e18cc69f50bd8dae386c1b24fb79f6e01ba85dc5b91b9542e61368ebea16f195c36450b584f20c12859c6251b8942c63eb8766a15f0d3c1b350ad824e07a2855c7c90e0140ae81586c0a15337d475f50a78b761752852c4790aa9428e23c8638a143141c2b645ed8bda1a8a84fc7fd0fae174a84ec7ef0c6d3f762608fdc9ff73fec31b509b8b12374270fce1f105542661a88e24a12f16242ab4e338d5a0d5c1e48e32a12b1fd44155093864e094c14c509186424222847c049015d423612c825b0d45422e043830b0e0142261258298a10f13041fa84371e46120a7d7c3f91f5d421626283f50bce10da841c5e7086942060878e7aa0ff022426187cea0fb0c641008e92a0f705f40ae5079841a0ee40df50778d5e1b2283ac0ff20e7081c06c507181fe41be10480d8a0db0c7c17b824d05ad209641288049b87370c35e506b8b7617627e5cfcb085d41a60be8c6aa0cf3b242ab5065820203cc6404fd98976113c7ec8434a0c718cc77a506183ee043c0d24f019e0213a282fc32901b141763218e0aa0b7375c63f50598212043c63650578242071a82ac6d10dc9414e3c483ec9cf7014c73d4ef183ee06947788158a0a3013c13c504f809e00b2826c24105ce3b72825c5c30d761a8a824c0a10605411e185824105c60b02822c4c90bbe10c2821c20b023605ba816c4d5205939fe0f88e7f02b941061dc8e18a07f18dc1e382b9077940f634486c6a077386c3c5503986b20ef281bc0a903d540d66db86c6a06716e42ea47d18fba1f42818c115037d40be1e38ec091df0ca41f248e191c223ba816c401088140ae39481d6a05318643d3c5d30faa1fb2211c7a70951106620c801f0845409e1a7876b06c940963dd881ca047141c28c4fef8c963fba810c57f095115762c9855ca03f0f2c1d8501d815206d40f4501b869e0f341b950198ffa1fbc31c5017836a4056247856c8ef31de470d8ec2a0270b3c1e15011878e0efa807c48f0acd4036393881c8f4f1fa43d3500b836a15a2804c34d06cd401e2c48558a00b0ca41f14fed8afa3fb2470c53111c1400e2838566a0031a642b34f1d868e3c727f3c5731fcd3ffe0a185189ffb04d40eb4ffb8fde1ff27fcc3c707d93fde16786429feb205c1a88ea707653fce16783bc9fe30d441d94fef8112021c7f44fed810a020c7f5c22503a93fa62dd86389fcf13fc2ad4ebd86520ee475e4fe580aa1e6c7488e5b1d2600341444fe381e603627f0c01b04e53f7e02480ac9fbb0fd422a8fdb8862) (q (ReplayFast.packedGroup 6 0x42d63588e9aa093464417f48af877a08340e04725a41e46cc0dd81bd0342121c24590490e4a49444578847216a0894045864b2355494678e89bd17be0bfc181824f04be12bc1de833124471a1c30c92148e4b235c60689cf17723c74181808b149e3fac3128724a16b006401190b4a43f12bc3428302a1c3438476552158b76192c893cdf70ba91c963928ecaa1c30d3c8935049a3e6483c24391b30376303e78e84b106052f7e78e802d174f029c1814b858b76192c87049bd9e3a412406c442b8a62303a0dcc1b9126e494493884171c1611d420884ad07f612c424f921501ae032c12683e3057208dc183868100fa092421591d7170a26f45f28bdf03462e9a90dc6910c7147b66d9851907f604fc016463b869e18ea49bc2cb0372009420b8db3126d479e3f891e590523b0249bc2b9243606e41658936a3bb03541f24ceb8d161b2a49bc0250822146420b83fb005a04f466f85450a9224da66fcbe50a5e305a66bc519022a2c1e1fd802c917f006c00f877b8382035424f41b98a0e122c2438569117e06e405481b3035e105c90f92148857475c58341b98a0e15a445f848723ca488c21581b91e4212c48f6442b8a0e15a445f848723ca47748f391e90342122c15c8475094206fc90a841103da080c1268e0124ee475c2158545174d10ae5d189e311e22f2c5f28ff1044a0f2c3bd877719d6337c66b87270f1209ac1388feb08560fba93bc47523ae49da5d3c9bd170a2e9c1e58ff5044a388c2e88cd68857038421552779656151458348bf89160ae423a92730822475c89788bea4eb049c8f55273837a0b2c20b802ca4e3009c01482df01ae127a928c0d301aa4942937c1a11fe149b6014801f029549ae7c58ed70d9549a601381c6a4b306840f344f389e60362012c02524b1499e1e386caa4cb0cd41f84fe98c963fa2931c69306c9498635983cd0d91497e11680d8a4bb08bc0a5525b824e06840f4525981a2127a92bc7c5105e1b1a92ac13524a5389e7138f8a8c7716fc357863a9c470f2c7658e231f15494e7618e439c863b2a8dcc81720321ef48dc525185be00ac24f524fa40620aa7b5c34f1ed642ba926c765215d46968d287eca49706848f552498d1e4062923c22503b149163dd8514a04b409428a52439b9a1fe2920ce1b06d548fe3b08364a47b16242c58c00a47714c42a28bd0a473185440347f989fe431a124c2490ff148de5e9852f1809473e8e78b1b0a8a2bfa91ac589104948ce81d83f0a4630fec24f522f93c614c44eb522d965614c4590522b81de1be27a2c6251e893b4e1f88ed30d7948a658d85311625489e00f8278a44b3e640ce52238046033c16f52219fe2389c75f521f8046093478e8306a3bf02a416381b5059640740f38569023243cc34c86a123be0efc869820704720174900c3e503260e6231dd2010b7e196431d521d8572486e23a91d6a4333e2c3be921790623b0290ac2df019e00b2909ced31c59483e15c920ea4231dac1b3520f88ea475c906d1f724173034601c5311805482635386b1164520b64168ec0a40f3b0459051db857211d48e891daa40b14a4590520390123b2a8efc0c50142477a900c7f50fd947fe30c86bca3fb080c06c51fb84be0daa8fcc7f1100e3b2a73fc0531cfd47de29e8529182d47d61e58ea8a3e714f429488e2a3e31a9c6e251ef86561a1a8f6d191060d47ae11281d2a3d3094c19382dea3cf007400d82df01a606fa8f2c0c9018e0b7c01381bea3c704540a651e18a7614f42948bda927f14c449f51df805a013c1a48306a3bb0ca483c820d004203628edcb1923af192c8eb51d98d260d9a392c8090e49475e2dd9018a05704d481551d58c962caa57cc64b15f1474e11291aaa3a314f42948b22a39f14ec29e8b08a39b14f429f891ca233080c11b488f8c96223a866c58321993eee0278fba8e8707e43a150db8c36436a671c0e92231336e66d8ce2a0fb03bc1a24fd980aa41f27eac0e91fb13f0e0ff8fd49eef13247e14ee386323b8a36cc2a91eed025607486d8807300e404a50fb83f643ea8e5c64b21ad420e2649082a0eb0c8c83a4ef1821e3bc27e9c0371fa51576280855ca00f15c480342bf862a0afa6d2c0eb1b4931862628c6098bf130462f4823862e208a410c0571041207e018881e9bd315c46f44fdb84aa3f6a8c2c04f23094726107912ca2db03d48b650f3840a43ca835c64b20d53c6e1088f1aa38f0f3471b51c5842a3bfa71fc2091c7d439e01e90e69f8b083c7e24dc7864e371a8d7d1af237e02ba8e1c3fb0931470624d84990056101c80582dca37f007400f91bd85b2035c24c51bb8bce1b3a8dcc68f0ab546de0da856aa36b06d48d9c5690d420f0a8d8c085010e3fc28d7c0c901960b640158498a35b137c19580d8a3571b0439481d4a35309b417951a7824e0daa8d2c8090d79468e0da9182a3431ef42ad519f84960a5a8cecdbf05e1466e1ac8394a3331f542ea51978d621b1a8cac61f04d2194c819519386420a728c8c027003609e23cbc7970006003c7e54fdb86ea0a6a145cfdb0515463e35d8399231b1a7c309518b82f244da8c4c0e70d9d3e660b68f99033d3d561718f548d9f3f6c367518789be43c610a859e9f9309148784c238096053240dcd7b1b0a18cc6aa417582ea308c0ba817b18590926124881a98cb0f0c17b8e108ff3) (ReplayFast.packedGroup 6 0xfac19a92d50cae196434386190c763b2c6f8861718154b5636492610d4e2d9290dc7630fd6486c1b3463b8c3218ac96a8b650c76302a96acecb100e4b4e3f58fe8905b2c644c181b5236a15a458982b90d423fa41df87ef078e20b2968c6c10f1e1dac1b28691069a406431a82b90cae0ef434392cf878e3902966c57d0fe14b2e2a28a9ea51f211c09992290afa4a3a964d0b106d54a3e90592c3240b2aec900c531156915962b286a2826714f409988472402278c0da8569182e2b3c35086b10b16194c2bc9204a40314f4099884708ea480494752b99d822c8a947c98d12ee09b4325857924bb1ff43eb906aa40b0efc1e38e9aa40346d415c857923ad433e04f81e724ba07a2099c491108e04cc867853d026a1604567826d0ca6454a867c847092204cc2c084750a7a475c15c85810c961b0439486d70faa04d495f9200826704cc9024e09866a374a431c21907e104ce0998862939f0f1c1de49c18cb22ca2431c8630b0211d432591d70d820ae43c787292366068429e8add14e20f341f748658c46472a099c13310c714f457d413386b2160424384750c96475c5c286c105721e3c39491b3077a06841e3813307de29c2099c35905720ef41ec83c723560c5c3258581094204cc1f7c2251fd60b941f74133878e1604432886301b2196c74c8feb23d6036c2c881330ddd262e35b861b1d9d25c625490cf0bb1129e354928e892312448da84a70af227042be84a7892246d4423898b094e260c4b889cf0c9e1b5c3ea85bb04da175495c89d0894f211c4c584a715722fa404784750caa476a253c98b108e11d47048b1b08ea192c55d881d0f5a1b043a9826d170a485432b861917d6023c25382f52057138c9564e098c9640ac964881d0f5a46fc70452bd8cae4af2704c26d1c124852964c64b0fe2201c35386bd0c4a27ba95ec619255b0cd4343502b8c9629ac8ef8b0a931712448da902b255a211c24891b52056262c95e897708ea4aec4e352bda5864af2963c26d258b0d3c1b252c38c964b0636b87d5257f09b483552bda36a14ac4b9498b92d2262c23a89812577193440e86d723ae1eb43ea84a9235f0b9c835502b8922211c8d792050a7a2ffc5678655205543d620390f4a2a7454c360524ba43a2b32922c7fd0fde4872815c08f205606848d951afa35e1244423853d248a192c3608729026a46cc0d0902b011e47ac5d952458c961b043948135240346cc9258a9aa35f1244423853d24021b043948b1114e22bec8d9808f235d48762df86590c694806327864d14d146fe04784a8a37b023c53851af83423faa248c84708ea0ae490e84910afa4aec12c9201139d09668de91bf235e344412c520192e209b47f487ed23831f5483544918af2487212cd1c1036a079c06b80d5092237ec2b481e91c3a096434c814b21e6480290ed245243a482a95dc847237e260c8e084910841409e81386c09563194c3288ab0a48b211c8d782b908ea4aec29e91d713c62b3c5ff81b503d219542b48127103a13ec92252bb908e14f415c8475250248745678bff04da1954047927d9b7e0bca8dec027005246f28efc08f23b720743d684a8908f49f4243848b23b64a5c35f91df236606ec0da85790afa27444e788470d4e2f7c78e835f05fe0c0c1de85bb04be12bc4dec9bd1b8a186434351dfa4fa121c24591db23be4aec2be92b0a57715e48ed52b98c4a257a95bc047015949f693e91db256b15e42be89c18af62702944d2ab07c949ee1128f14a3b74a24905927b24fa4a248ed92b193a2272629889c8a3b749ec94491db25624adc5f592b517754ade95b9175a2ea2ed295bcbe7256b1934360929d8ed61e3c11292a307e20d3419a929d06c92f9e2988be6a5670f3478a52b195e22c2c32686c10f1e0894951835921822b5a3ecc26b14611eee3ec87db0ed61eec9508368a55f0cd417f52ad8a7a278a955c0c901ae0d1c24c8303003e02b2954c3bd078e3b044c252a78a522f0a952c65915ed49361e6924ca5471ca43c7822507860ef40d083c71fd60fbc045833506054a863498514a51349ec93e92a10a7a4a2459552a1a3b649ec93e84750a7a192c95192a1138d4a8e32592a325422eca951c64b044a4a9436081350f1e1ca48f581d90342022c1e08303078e4a8a952d1d516224a8640e87fd0f5a1f5c25492a120d54a8e19a83eea543097c94fc08b06094a7612f82fea53714f494cc52917e54a5e28781bd0ad14a561359032a527133424c529181160c1a947c61b0d794a3632890daa517476428a51db857211d48ed91d72415476e8ed82b924f649f423a91d70a7a4a264f18bff182e04d432884fd20494a1e1ac904aa50b100426a8498a5071a841df5281a3ae2caa93fc04308e549f60da85692366143c20382cb0932032c06a8dfb014607a40f38141047149ee90791b50e4926f626c8331137948c67228f119e2220c27cfc1c11f3d412632587f08e4b1c9482480d5246149e61a785011b9549de5b292518a622d7a91ec3cd16c146ae1ac83db07794126907872520920f041e1835f06b20f9406b8347093e489c17f5049a41e1c940d088bf03820d841de83c72092482c8d5864b247a3a628d5cc09180a162435891aaa09311d490791d1004e47dc9289049066a49c63258dd2a4a309e4182808b0c96207481587c51fce26ca8d5c64b1d35)))) (q (q (ReplayFast.packedGroup 6 0x49144c48b850cae1b5c3ea85bb130220fc86c897e907f04cc8d1883f0a0e15a443e84990056007c66b487d8c56035c75d43738372192c09985070ad20dcc3ec84110a8a2bb23ecc81d0e4e141c2b481a125d90dce32581a108ea207439387ad25da2bbc8df8a64837304cc28385690376468c1b9848b090e1f640dc857d109e49cc60748438afa26320dcc7d906e6121c24581330a0e15a40dd9297234611d40dc921f108621f445c89c090fb11d443e884f1381210e8ea889115f626343608bdf06be4a8a3ecc3730266141c2b4929723461f6435f8487091606ec283857d108649cc78e8bdf243e0bfc1af85bb111d210e89784111085223e12f8df3077a1a944de47d986e6121c09985070ad206ec0d091a303721f6457c921f08ea2e1432b8659111e0d243408f1d1e32017c30888b4911f223c17f500986b20f641de4af9a34621f42a28531082226e243ed29d0c961b023ecc4870fb221f457c8f1d0d4e16ec17f825f216627f23ecc4870fb220fc78e864b0b761a9c17f825f2166254a4e0cf1d170a0bfc32b888f84be488a3ecc48724ea223c60743738266141c2b481a1252e468c4e090090c9646941b986d70faa1f6483551a58afa15ec4e343738c96141c23a86d7102e1fc470d87711b6e1e248d29287133e21448e385910b160d3c1e686b31c2a16ec8eb858f1b960d9c1b983ed062604340b982291cf54a1e32592eea34b192c40b87e90d8211d41ac91d705724694951921d13c146961ac85070d764a1c35184990b8a032c9788dfaa013270409991a3234a4bec9559008a5f704cc8d190090af615f44ca9289879a16c42d283ed223e38da804c1330a0e15a40dd91a308ea192c8eb86d70572386c9449023077a049c80452a9824e408a93ac81d0e4e49d481151a5a346469495492ab8af615f44d652a9a3464694954853113614aa632583590a0e15a40d08475103a475c39382b9077a0f1c74c85ab2046049c0e951a5a3464694952c6bf0d4e15ec2be85bb1e8a25728d2c359252e468c28384750c96475c8d286c1057214c494e9023109601344ea8adb8d7645f24e0d2850266468c23a864b25ea2b6c9408afb131a0ae43608b8525564a8c32b89c10d361a7c1af835923ed2b6e09991a325ea141c2b481bb25522b6c9428475170a475c32b92a505724aac94483bd0d361a7c1af91f695b74bd432581bb250a11d43f88b8523ae1e2432b865905724aac94483bd0d361a7c1af91f713122b6c97cc22521814bde3f88225079a414a954c13323464bd495492f2a5eb15ec2be8980a5e714c457952f19fbe013c18252a98c9604cc23a83592346205c36091d71b6e0ae495192a8a5df207439392eda3d60fbe093851882670fbc0998c0d07de04cc60152eb8b121f04415900725d33914808c1a120214b9e1e68dd2a5cb0cec6e952e18cb2487472c907696c315c45b052db8ae22ada8ffcdd30fe20cd440391ff0d0d49e62b892788dbb1b7435e51a58d4e192c30d91a5243904ce1f781330c9611d496d8c090ae220743e28dad18094b6e96d84750ae24b82697c3cd1a5d4b8e06b80d5090a00b41f2836107794b862dd864b20320ae440e87c50b12401c74c92df83424b761e383c0a5b71a9c96d90d78c96370c86b52db8c4a292a431c33510c54b662808c04a5af487472c86f4a5ab194c3f844fd89fa30424f5c26d04d627aa968cdf721ad4aee3e4879aa3ef0a5c30b4ff98ed63fe21f7c3ef23ed490e9478976a41f1f543c548658c9e2072392c1a105720f0a37ac6590d5e1b1a361c2691b890fbe1f7813308ea1c9437a920f09fe15cc32585bb170a475c40b82b90f7a15547f386c303422192907c4750af214f4564826d25751bd62bc86f50a7a2c9a7fcc68d06c91c9623a87250af21bd2432c8651b951c9629e8ac91ff22fe237ac64b24850fbe1f7813323a21bd429e813308ea15e4392920f01520c1412f864b24864aee3258bc714b6485440b86190c4e1fa496884f117c11bd61d484750af214f432582e124861bd45fc4b03940a192c2dd90b287df0fbc8fb47f983420f021f7c53d0b020724581872507de04cc23a81350b02192c8eb86d7102e207415c8e1b0f7a1c9c3fc826d06d20d341e181a11fce074c1128bc68ff31fe4564528f84da485290dc359078646ac0e04b0382664a3a1f7c13307de160423a864b102e1ef43fc8b2690cb0d341e143ef8b0207240998e0b08ea192c2dd928f0e4a475c5c286d7102e195c3ea87bd10ca486c3538b0307de1fe457a43ef8b02207439388170f7a1fc43c483ef25752c0e1a6869b0d3e1fd430684ff0c562c0a1f7c2b90b020f0c1de81a1078e0fba95dc7f914dd486e2c0864b102e1fa43de921aa51f072423a849b093a035c06a8029251e0ae47cf528f8b02475a7cfc1c11f3d486e90e87f91649482e1fd849c9f3f3e7c1e0504d8cae1a1a3ddc1350b021eec83546f58afe2e143fe91d70cba1f5c3d5906b09521294138904d01c61bd27fcc57f25753dae2c586c69d77032c266834b0d0d1f763ee8804908f08647fc482d8d6e3daa31dc5b90d523aea248c34f0d6e1a52099c13322ea04cc9058475108e04cc9478491105a48143279297090e4ac40da91b50ad20ae468884fb0d321a7435083bf078e0ca416c801d0046433c06c90d307b6079c0f284af024e486c3c488071052) (ReplayFast.packedGroup 6 0x1fe615c87f8a3f714c45f651eb8b162ef28eec26706c9465e2c99196a3ab34441e051d3824e47ea8dfc6130c1e46be26e8e009c3b034c10a8e1c8c7315c440b87bd0ffa1fbc2c49007218e0684347868b0c723a6c15c92dc85e31d3c3c583eb07e20f1c10c83bd03d60ae404582f0a34349043a7519b826a273a856c6d70ffa386c3a8836905e6022c85650db84ce4b1286ac7f10f120fc26fdc5790ae2301a6e2d0db159536b6095836a99bf15f42bd89c4941f3b2c6e288070d2244924b9c68d1b2d16be4b985af241527762be857113b9275e40e87270f5a074c2d984a48b5f009409991a312e6141c2b481a10b5e275c5ff89e317964694328927493af141c2b481bb252e468c2989023009a0fec24c80d101ae032c6fd8fdf05960c141818a0f1be60cd44eb8bc118261a9430d89bc8b5f04cc01291a30a0e15a40d089731562337c5ff89e317962b3c8d285ae99bf04cc0128507234615a40d08973156214c4811812713ae15f480689cf03ae2ec40478a98939f15f48f54973804a04cc4b8c41119be24de298854517b122fe3298ed28fdb09b47b141b9879a3b02012c1b9004a482a3bdc5710af62fe2012c77b03721fb459385710266009470584750b1222fc20b893712e202a4862830523aa19ec34091ed04964b5c3088b28917f1dec3f681b914e2193c593857108ea205c3de8dad16451fb6099877b03720094705847512e61fb420b88bf0d4214246d9849f0596035c06580d509da136486283bd07ca2be434083c7082201f41248be30c964b8245fc9730fda02a409981b9082e1dec012864b07f647b424f835f0596035c06a8305077a0f9412f925d082e009423a835923da0b2c66b88be8fdb25cc099877b0372009470584750fda1a6434e86a10a12127c06b80d509b2105c6d9864b139e0f941de82b91a22475c30b90d50ae240a65b883cd178d273e3258509093e136406a850b0d421a6427d8e0b08ea2be481483c721aa273c39291d6a0530ef4688839d233605a40c68143096207aa4e7c817234240a245fc9cf21a91fb63f6864b0b7622fc3f886d71052436445a826d153629fc8bec589238d43665b88ac91da709b481348bf8ae22dc45648bc70d6609b41e688b50f1620ac86085a70d951fb623a83591da6335c32585bb0fda1b5c3fe87ef117e492a3f6c64b08ea43541e383bd05723fa43f687d520d609b42b88ac8a1ab15c4814d2e11831335e35d85c50d4525ce099877b03721e9c4b987a70c961b5c3ea906b17bf09b413589f89607011407a80aa8f4f15c42be89de8ef706e4905877b037211d466b802700560d7c24f80d701aa1e9c1658f9f01520c1412f86a7160641ac3ea92ea8f4f06e466b802b093e136406a80d706be0074099877b004a382c23a864b08221e9c5ef854516092f7e5ef85bb057234447f490290c211e9e2dd921d0c361e9a57cc69d0d322be266bc1330372009466b841723d93b4e01283591c1e06c420b8b069c1f0f0c70783be99af1dec0dc8475170a475c15c8cd71da542ce06b91dc9da704cc012841707f64b8c24f4cd788ea04cc3bd81b9170a475c15c802519ae142c90d4cd786b2105c66b83c2970b15c42be89868ef706e43bd920a946f15c42bd8bae90fb1a4c863477b826606e443e877b146e2e1435384110c9616ec7a290d7144b188c5124b858b76192c0128475170a475c36b8657057220243ea84a71da6105c1fd84b1082247b42e9906b093e188c12f826d01ae0354507830515493b4e3508509077a127c1e384ed0d4e47fa51bc5bb0c961a9c7a285710822435c3118a369d7709b44f9477b82661dec75d89728ef716ec3258ebb0dae1dec4b688bf84da22d23bdc64b08ea475c15c8b850cae04cc01284ad0d4e47fc1e3877b07820ef445f835f19ad3aee2dd864b0d4e3d142b88962938327041e04cf78ae226ca607c5c50d762be25efc5c5141e0ef434c83e515f30a4c30b4a0f804e0d7c8be83bd0d760f9243ec1b908ea072432585bb10fa126c24e80d701aa15f40148f9f13830ae480c487d826606e42dd864b039211d42be9019057225c42be864b0dae1f542dd89c10822174c43e85d8938311d432586c10f1e16ec80c82b9039238b41e3877b0ff24a1a3bdc6a10a12142c3bd83c4937b08947694973926e25c61fd84b1093e0c1406b80d511ef46447cf48b98d3e0ef245ac7d50bb1223e3128a0e8fb3408c1fd804d08390dce2be89b6837304cc2838569234606e41b9888f0fb225dc13688b48fb315f43ec48b5a046049c45a483f9be218423ecc133234606e4283856906e6223c41f84110fb226fc921862712cd1f6632587d925822a6a41fc64b0266468c0dc85070ad20dcc447883f258225da41fc1330a0e468c2b485bb0c9606e41b9888f08ea20fc5d98a9b011e09b44b8488f834211d45388843131a2bec8ea86d7103a4a0411287d50e4e46bc0ea45af811e474a1b9c373111e04cc8d188b9254a10442d785b10b4a15142a484ad204633dc6be819311ed22e62be8372916b4b24835488f8266468c97a84110afa15144bf487d8c4609b454747d98c961f621b9c133234606e41b9887d0c961b5c3ea853120d609b44b9487d83720dcc325883f0dae1f544f5906a907f192c3ec813286e706e409991a30c960dcc2dd86d70faa20fc20890d512fd20fe09991a308ea)) (q (ReplayFast.packedGroup 6 0x192c298857125ba104443286d7161a1eb43e287d524921762477c42b05e11b362bc8a4a885714c48e88b1282670bc436686a70266487c2158ac70c9616ec477442b8266487c178842b0af614c42a291fb08222f52215c6cd04da194c099921f05e21b5c3ea906b085504ce17881330a6214f4600413385e206d41df83c7026616c6298853d156904ce09985790a6216c42d29231176904ce32981b50d4e3a6c2c2813291df3d144f946cda1b223bc58e82f1036a486c1df86990d3a0f641ed86cd1b0f14c453646cd836a0f0c68882b91c1e008c00e83bf078e361c3298e110af24c0458c8b13219e162c06c86cd090e195c32c856b1e7a2c5a708c7f10ffa3a6441487ef0b0a481c8718fe891df387417888ef243e2d9e708865316ce10ac2dd8545215a2d642088b4ca15b194c85648ef9c3a0bc44778b5f96be2adc2958abc96bf194c5b385790a622d7a70ece1d21b3487c58e4e1d963a23be0da88ef1c3a04ca856c26d069e0d943b387d70bb1365e6cb906a9d8f2d9c708c53115792d9e2988ed316cd35861368b2b8dae2be63ea8e1b06ca1a442ec42f185e215c42a6928f0ff21b5c40b87bd0b124ca415c8af9034235846dd826d0d1e22d257cc7f110520efc1e391e70d962b0c34690ac8ff315c49478b2b14e22c8c2dd88650b0e14043e2932b0aa90bc612c87f9036a2c9c564826d05e206d40a1924a8ff309641df921f078e2c9c5648c1b18223b0413688290fa641aa178cc1b15922f1c9478a5b0676470417846c38c4a1b0a31cc3e506620cb43084259a51e09643fc8acf159216ec31c932b15851fe612c8ec70af24a3c360876b15f20d341ac933b0af2436440b87bd212e068427f85bb1b9618e43fc86b30c6642b456e4af9a51e3b1c2bc88170f7a1b043b587f11052096457c8b2b18364b1c2c4909716ea06849764af99d8e4a3c12c8579102e1ff43eb87bd15f2068484b92bf164d2be67638259251e15e41e182b90fe220a41df83c71d8230442c48e9b0d1a42b495c42599d8e15e494781b505a20efc12c83c70fe220a47608ac285a31a8490d4259a51e3b1c2bc86c10ea606d41e182b904b22cac5e5932d14bd09660da83c31c1e00741df83c7251e3b1c2bc86d70f720b4412c92eb0b0a049c74d868b0a290b469478d87036a0efc1e182b91c1e0074011825b1a220f1c70890cf26820f6c16884870ada46dc2c28ded09b61b3457c8659216a30529a0c1b511de3874012856aa67f1d343c4528f8ca6192c56750f58af2162484b8ec91c6d42c62c4894ca07f089c78a4ec7981a16ec99c8ec7181218e49958c049d8f2c6c5dd8c0d0b76236c55d9339036a3b1c2bd8beb207e2d941ac8d8721ea0efc1e18e0f21620f1c1ed82b91a22096c867905f090e15b48db86990b0a37b426d86cd0c2e1964605503f84da4b1c1a786b3264e1d8434a858509f6402a763cabb04da303499c87f1102e4a3c81388290fd218645b283590786383c81f82b91a22096c60593230d763b1a99ec0ef09d14cee59592c716e9436632990d9164d4cce07783111d3918de15c86570c6d2d7e55a8b5f2666300299cc6530c962ae26d1c34f1b454cde35885010b26419c3654d87804e361a052c0a503d54cd60da848b2162490a999c5711da53aee1358ebaa6630d3c35c87f4a65f06840f24e5986c2383a366d3231cb21b32996c26d06760bba995c571102e1ef43f888290d623b04770854f078e06841a683bea65316242b883bd07860f1c0d08e9b207b1a2c6dd47f98b121fc43fc882920791fe62c485710fe2205c41487bd0fd21b3484b8637078e1fe2788cf111d8142b613690ac96c315e45b052db8af24b6a7a6c5891e994c9e8e38e299c524b12992c5890b1625128f5c58923d54c8e2dd8636a3433a6c3468e2485e709b48d082f2826704cc2b54259836a09642b5521b836a486c80553218916490a858c141014a07a258ac5790ae22c52853d2c52162429a98fc26d263b365c853509d8ffa16ec84e531ba0760d9a91dc2830bd543d691d8e0e89e7136487a849e89d713ac2794635a1be18d27b3c05f1ecd4c6613690bca14306d48505317836a4a1a558c64b15614c562018446a6270cbc87e4fd58a4a3f52988c0d509f14c3e26b849aa61b1ef42ab530ba5d64c2602481e8a60f0de41de5305a58215b2477c3c311de0efa981c6af17ad48ee00e802724751446013802b0a214c062bd857916154bfe06585a0a5fb1fc441486c6a5f71fc441486cca5e3135c24c52ef869e3892976cacf06b20efc1e386cb0d1a0d941338a5ea49311e425284a90b520b9c9248554a5d707940f480f3015d425e27f9096a4070d7c1de478b87da480c3c5523b82964a1a91bc33b07d547868f0923b246d4b8e92183bc85a3008c12e82d101b14b862b88c08a5bb4b742a2852f16454b7658492c98a622c0258ecb270a622c72960c4d70b414a962c5858916394a76298891aa50f49041df820703c94a062bd8571161d49d692183bea4e724542998ac2a49725342998c109267152429885451265361e0d88e0e9ac32b247708ac299df0fa46b04ced99da361c2d98cee99db16ac2d48ceca4870d7c1b0802ca48307940f480f304712d662bd857116b1488e18f82d8a43f141c8d181b5243715b426b8e1d0b41482e3b5857b0d8147fe23c8638a07f16fc32c903f20ed) (q (ReplayFast.packedGroup 6 0x4f2e88f87c2a793236c2998fff10714f1e425900b114d4f162bd87f0a78722c41e6889c9fe3190c15c8ff0a7831ddc9dd53bf83463b829dec135215d4a3689788bd22ce104494688c6a7770d441d753b98b16162446e53b78b1622f29dac58b11c537de6fb9168a7670d4434a53b18a4a3f2a9d7c35707920dc29d6c3591fe540ce32587d30fd640cc991825f05720bfa9d5c05f00ba016c9d4c6bb270e1a7c1ce53a79fee0b3c45c48dba2ce14a446d53a58cf60c1a9d1c32b211a444a95fc609257d338e25d8ce2a0fb0c4483e46058b0a1812991c64b264500e607080389fa7037c7e950f3822643ca77dc0551df539de0298e769f9b07cc7e6513d80a644f2747c5e71d1e44327e5c17919c6113c6fe880b002600147e553a1808238ea919d2331d854e7e2ba86d6a73b0c94838531ba6361f0a9cdc5891c6d4e663218dc70c2d4e5e1be86a2a72b0d441e58764a7271a6434d8124a6ef4ddc5d7857f176d4d9e063822f26cd4e461e58e9aa71f1a7c34b8396a71b1c5c372538b8d4e2d8a9c4c6070d45145627f8514a70f1aec3095385a3d2183c332866d05bd4e0e10181c6a703178c51c537f86ba071a864c4ed21914df601681b124e94dee1828307068e0b7a9bcc2bd05dd4dde2b9857517554dd61a89360a6e70ae40d083b0a687099c9a153718cca190a9b7c68d0d954db6103930f04714dae1e59236a6d315e42bd8beaa4d349a416b5105a20a1a1a9b3c1c703cd4d962cf91c926c708541df4a73879a0f2c539536187960eba514c57914514d7e2bc8a92a6bb362c2b5535b8d0a12d2833c1b320cd4d5606b9354a6b30c7c16b5311818e4c429abc20b02d1398e0698e62a6ab032c1a553538416046c0b34fe1804e3f824a0cc111282305a9a8c58510494d3e08481588c0b130c302534d86520b7a160c63305814d2e2038496a6930cec52d47658eca0d9290fc6cb1c6e487a5b1c6b116c54d1e1988670a68b136c220501b8d66406a840c525210149e62c492788f870f2c1f642ed8f861d441765343a46e4d0681d8ebea6770eac48153358b122d12604d2f10ad913f612c84fd18113bf69628efd20354b2e0d683db045a058c10b52b98d764ba435151fba3f64ae2597c3cb165d44762c58b9a941700cc03644a98af612a2504d2cb1412282a627cc4f186a447467f42b584ce0ad2995c2671d7d4ca65dd83cb17294c861cc9319823e1a8a987c0c9018e0f8a986d2e90729315e226845b18ad4c06323866905ad4ba61ad92e89e4f012479352ed955214ec55d4d8984260672627cd89189d4ba61ae802ca5b3134427c52cb879a0f4c50d52bf865e0a628a7c055229d4ae65c083d3169149e62c58c109abb330469d8d5d18b635ac8ab8ce69b130ab41508c42925b19ec17f452d925a14b26b1cc5d1abe0a9c69e41ab835604ec11681e299f3358c6c483e919f12cde3648b370d8d498e6d9802d027e1462769c5851da5497e0b18198966f49841e58589166d493e05484b4a4971a841ca524987960f3459a52318a7a2cca90fc6af16e5486e1e583ac989f34b488e8c4e8f2f015c3cb5207809a052a8ffcb7b07a62d028fdc3cd07962cea8e0c7711055046608b81190d451fe635387f8a2f7032c06a8238a29308bc92f50e3840e0f8a7a2cf451a5a0aac6274e279d7e0f2c7134e299c524982310c6211d95436612287429c87390c75f50cf8aea479a833c50f0ad13d1615482b318853cf61e690f49da7493c899452d8a5a2eea496c92d0a5624b42a1892e95ff402c8db850d093124b65da8539125914b65e1852d12612a7e48c854b15fd242e54f85410a86242a54fca9f0a96243a763cec70a56150c4884ec7956a14e44874e1da59615042958aa09c2313fc2b988369bf72aec561852d1229361e8a483648e9f09b457c874f05dd2c6620b81b51631346698780249a1709b45074c01836a15b25b3c94d0aea24f25b1c6af18290e4e1d3839296bf032406383e4963b2b341368b2896331a84990856c9583342c68f86331a31250623c8bf2926f0c8c1f248f38d76183a474c3cd07d5235e3b59262906f4c3440b47f98d621acc5b647eda23e1b22168c6b10b26140483386c684b313fc96c413382660d841af86a105a2096428c8143028e1fb449b8549081a20dc92147ed91e6253c0168547081a2f9212cc2d102660d6435082590a9214f44a08b1926722d8c46b8ab91da637ec2bd81b50ada4cd45f447ad8a0227c2168c2d102660d6456087f90f5a1fb42b88b668fdb1eb456082d10b76192c09983591d8e1fb470e47ad85a22b043fc8d870f5a2c723fccac105a204cc1ac87f911d215c45af48e98ff20b44099834d0b62192c98c47f988560b463fc85bb0c9604cc1ac88e914fe2b0c35c82d124f22b22474c7f904b216ec325813306c20d7c13688b50dae15c456088e90ef6105c207802c95830b4409947f982661a843fc921b164d25ce4b985d491df170c8bd4865836a0efa178c59311dd04ce17881330ae221942988e110b122b043538653180138461788865026615c42c48e111c3b192c2a285310b622a8420891ff15593846353864b180309b474d86d7103a0f1c70d87c5077e2c861b281a1158f1a4c2ab4a6d8ca63582525c4ff11df201c40287bf1b6e4ba42ab46c38b76192c361486585e214c45368b2105e204cc47787ad8b76) (ReplayFast.packedGroup 6 0x3d1626e84469ac730543128a548def1bdc2744cfd899639ca65dc6651975336e73d913d002610ba61acc351a3a34f41518c5c986b336c15582a51869336e67f82b1188533568c991f3249531061e1820d077930fe7a28d629857336c6158c2e987b0a941558c3e984f33541558c2698530ac41528c28986715e42be895e986330f46208cfd186230f46208cfd18652cbe1e68b2ea85327ac4fe4c41987a0abc15882a5188130c61548c30a6071ac49814a9d8ca22a72a13c0fb284b010c03e52a1826a4a84712542387961f0c2d58e449b471ab46d14e09878e38229eec13527b9508623c91d69a8b1a9c6dc46359a8a471a2aac4790c9a18d42aa541f862a39daa0ec69b0d3e1832a0dc25f060112ae04784aaa4f715f493d531b86a24c6a67ec2ab05660ac467e54199d7e1d8c3c48ed8a82f14042ab54158afa48e611290d4a31b1a6c8c6521187a63a6a796c8211e5a43ea347c62504d648e476545d98d1e17623edd1cb21ae1f6c3469210a82700a4286928d8ada4a342b349af8afa26baa08c2f906460f0c10680d8a81f15e44e8540d8d7e4d8e3129362a81715c42be89a699ef15f467b5409a80e0b2c9715407805a06f493a5405859e45c4a01c30501ea02b23f6c3cb0fda1f0a094c35502520d9a41cc3cb10721f0aa00c585201d4ffe3e993fda24a1a442eb4deb8ac637aa9fdc65112e5056e084815aa7f309ac4b353f78bae4fd634883649eeb3dd421a47af8f5e22229f9c6e300d54fc60508306a7df12cc7ef53ed9d3e024a9f5c1fd269d4fa62dc909ea7cf16bc2b352d18c964b42899c65722654f96136891c825f2744097898c9cab03bc72a53e38d760e729f0c2cf05aa09da91dc26b1c851ade35b923a998734f4661836f1ad94abe15c92aea7bf027418353dd8b0238929edc5bb22c9101e203855f093d4c861ca839904224c840b451818ada46042b3539d8d46185c723939ca7b30b2c1e14f7d803a3df29cec32d070a0a5a9b1c26b12e534c626f939c9a27123c8db4d0789be135c7e74c4b841e4d8a56dd2e915b530f66838c4b1879341e68382a70546344a683cd07055a34c21a9c35306cd008e011801d25c53be69db82ad1df1342e35386531a154f5e2c49132a6e30f4c1ab83aca14b140485245658aca0f0a925c5c126e146ee3328fcea1830c641464b7f8d32492a5a3cb7f07a62d1a81ec4c9237538e619582de9b3f133c2224d919b620f2471c4d479a8e34746af82a11a79351e6a382af054a34b26a3cd0f055233fa363c5891b6e1ef481e86c69a8b447c8604d419a8235146c785e71b3d35066c88d410bbe351a6c8c5e30bc236429eaca0704da27e29dbc035276d4f4e1598072a7a300d40364ca5830a32929e7c03101214f360878158a79308341dc8f5ca78f135c88053c38a9a07029e0c3ff08393be677c833ea77317c435153b7855a01aa9dac45f087d4e36018806ca38713348e1535788ea159a933c01b24cd4aee1ab83aea51b083c0df5283842605b2645c087010a322a72ac3111caa41f2933c029083949360b98c78a4830c2c1a24e979d2e0be412e51f384a60c9c14b5189a48208140f2516782364d5a89fc0f9047144ee26a8401088d44be7f28431212b003c00a827c9fb7193c3314f75a576198a507c32f053925ce507868912e532a60738ca900dd3c26559862513d93bf625c84e89c3f1aa432c86c69bf742543654d2189ae125a678cec71bf532ee2e0860e9973013c58349d780b649d408d802c91c71acc77e48df8bce17846ba48dd861a462246dc6b31c3e38da469c65117fd233e16982c70265231e0288f08918717f47d748bd8066042c0e580e5034e4e3403648b19fb6111c98a802b07020a6a453c1ff0a3a4d3a44ec0fd00b208544d048918802382c82e85c1088d222626083f5085d217e22f8f8e84b70b6c16b825b0c81213e0fb8158909707fc7ba4839a7821e2241ac0e700dd08ee2e08ff681a31ac470f8ec080330064897823b00be016c02c853122ce152445e9023106a4ee446e81990ae2086420888c70ca238bc8fc84e30c3211ca00cc0d1019a1684471858b1122017c02d80190046217c13c826b1a42147c65d4769836a4a0a11dc23b11b608ec8f988d2847708ec3b493b91072222447188dd0ae2212c44e884f024e391489f8828909f23742b893c31097017402d884b078e0e741ac88a7079622c2425d12f117a017c02c8e45104a15244178619106a1f34239814309c6212c45882250b6920e63b493b90a62213c2998838909f034406685a1109e050c461484f80be016c4278cc09187064c89d8cb8909f147c6b9476981a203342d088df0ed2141c2b384750ad214c446193c9109d230e0d081270afa14bc4618411119e19444eb47698a0e08ec4718769276a212a3b4c6a70a0e22242b481a1024e017402d88b1044a273c92687690e4222741a68db724ce0e7246fc58b1112162c06880cd0b42049c45885ab0b4a162c2838569034244bc3b493b706a210449e388c7139e19448064769a6360d9c9e387690e4e273a11dccf10a6222c49e6823b19e21524298805b00b2222441a884b033208949468127249a237c35d889ca79b33c434c93b58a9214c48b38fff106933c634c8cf1279a44ea678d3cf047632e647180d1019a017c02d93b50b4232e428f8cf0a79f1a649e6d3c911c5))))) (q (q (q (ReplayFast.packedGroup 6 0x3752986c18f00b612ec25c84bf18fa31fc6438401227637c4a3c86bb0c1201d4986547b896e307c0cf837f07060ddc1bd8c7318f651ec72e82ab1902321425d84bf18fa321c2fa9314a903419425d84bd18fa3ee4641547b983e05c41b680b5096e067c1c1837706f631ec72e8c810976116463e8073262a1b8c2ee947a9cbb31bc72e810301fa31dc60f819f07d20dfc63982a728ff28c4a3ec531145539760b1805b02e20db42f98c1f033e0dfc1c1837718e6397463e840308be3e22a3dce692181397605a80c1096e114c2648c8701b20cac1928c7518ee091415382871cba01caa3cc4b7097612f425f8c7d1906321c2008e0100ee37b2a3bc2a328eb31e41bf8c72a09f3c34827547398f251c61bf8c6aa8df19dc643546b8b5a320a83fc4310bc6321281dc44b00ae31dc07782ad006a01bc3718e6928d631cc186823f28920a1c643836d09be13646418c7f20fe07fc0fd903b18d551ae2258c7701de0ab401a806f0dd61d74371879328d61774a368c8709be13646418c7f0a362222a36cc77055a03bc188909306820b8c63a546b9e1e31fc26c858d190d51a607c9065183e112c15680351ea5519e0b78c6aa8c7518c00e846300f95196a268c80a8c7032c231802b1c01518670080cb00f92276263889d19051c36102870c9ea703a40374de78086379c63c47f385c63d4a3f4d44f18e6092c07787f31d221f2426480570b1a1774849908918ea0cb48458c7b03fa31ac14d87b386fe31e22c6c44f0992200478784350f6631fc2c687e919050d0e319830b010e411c1718e950eae1bec1e88342a8bf01c415582b118e6467c638474b862e1d2aa2ec4d7080d516e8f9924d86f231e2830cdf118f908c68f483a9077231b482c90fb1cd641846418171249a07241188c6ea8b3118ca12545780aa1c0c13e87a5002a120a8a5c0872295515663a8ebd18d94cf66c58c829e770a3473c8e6900064fca747c0fd1d1e11242a94e8f9d1e03ac6378f3b18f13a3e6f28c85063613242f3945128961fcc331862f0eb244bc1a283d118f64cf474783f528a7470c63f545185520a841538c8518e2307ca278de51901513ea248c1f18f23ceca26c5b318dd512e2f384c91d221ccc218801522195126077831b054e113c81e51c3895a470aa23c209190550ae33a8c84913b12ec44e8c809fb7158c70547e7816217841548e750e721e143f3862f0c6631fc7ed8e0aa67b1784154830d00aa08f40068015000e091463a832905b20b7c17083b9068231b43ac8e911d5e41140378c7d183e4cf464184cb03f6386299ec05f0652136c10a889d20be320407c84bf266607bc63747e7878e1784154830d1f26132425f84cb098a31f46408c8318fe017c10a87e7048a31d41948fd7113a31bc60f933d228e0a323f3c4010bc20aa418682890fce375460f47e78e721f9c3148e4510621e3c3998759068a0fb499ece690dc64af60c293d28db31784154830d1c32021c042800d18ea31b436c828907720ca4170873905b61e1431786629c330c3402a827d0e023a7411e82450f920b8463a86632082386431783b51c1d476e2f08fb728553f6e0f680bf257a138c8b9906518de07bc0fa8fdaa2e7135402f85e105520c3482f8c751cea1ce43c286630c5e12b4942507d840207e47edcc830ac631b27dbc003001a3eda7ddc08909723c7a7dcc20909b6168278bcc6b20d23c5a7bbc4a11eee31ec0fc91c918d93dde26b80b1017a07b49a383e30c5e18f41d484e918ea3ee43d847e9a39231b40fc81f718f631ac196838b22e51ece1fa8c7f001e0fcc18880ef0976015c38187010df21e143a484a10f66198c2ee85e718e616a464193c70abe3eec63890470fcb424c63a47b38af60fd432691da8ebf0c4407784bb00ae11343af87b320fa0acc15482af183e31e46398c711e7639bc6378c7b03e61f9482283f3001e0fd438186f918fe1e142d684a11eee320c31792f08fcb1d7c3d9907d055e31c41598c1f18f23cec63782a918e639bc63d81f301de0c441a182e10976015c3cd8e910f923a4c7bb80870c5e344463a47b38f660acc15482af183e31e46398c711e7639bc63783e918f51ece3af85df089a0c4407784bb00ae0d04a2384310f363a443f287c90f6618a47bb8fdb267a15ec96a881710521fa47f78e9307a216447225447862203bc3af83410bbe113425d8057001e511c21a879b1d221f943e487b31d2618a47ed933d07a216442bd8e98a88f003c18880ef0ebe0d042ef844d0976015ca2387b30fe63a4c99e8fdb0af6163435883d11d35511e2ef844d0fc614c4314475f8bbe113418884bb0eb21d543af8e910f3e1ed482284351eee4cf41f983f50b1618bc2508c7f25e2320aa22c16d288731e4a16c18f08a6307a81dd04318d93d2e7df8c85054a31c47a58c789c2f17cc0408e6708d2006c63e942d02cd17ce0c78c788bdb17cc2f64cb788c2385a5a3c09d03d52a0691b903b23b92436328890c94eb2d1c1e683cb167129ce5398a7507a62a02616cc2d02fa32daa20d1fb246351041e583cd2461510629e91fe9d5b0394756543f977626dc09a8afaa87b2a4c29e8a9aa8770eac162543982f20572a1bc0eb1de950d626e92bf0c1200ac223541f810e507aa19c01d015950c626587cea85f013c210542d86da208a0a6c04d029950ae18d82ab1e3d) (ReplayFast.packedGroup 6 0x33f663882b1055a522266dd069030a081463747e78fce31da0b5c37f02d5283e64186c518f522c6292843480fb195c1b680c701a60a5c8f9829d049631d46388087062e01f467e94d9183d01f61b691f318ea0c5c04380d3052e092c638801d053a07b406388b100fa518c2248c7d0992147c66d80ed297922c660f814f1ce6321426485fd18f9101e0a78c85183e039463d81ed01a60144203836d233e47cc14e8c7118ea17f42fb82ad18fa321c63b84c928f23abc9e8844f0fcf1a0c6404407829e321460f80e518f6035410b8c71055a31dc63c8677190e101c63e85fd1161101e0f6831d0992101c2928c83041e31b482c80851ced101e89e8e7f010e003c63a84370bba424a10bc24b20a1053e60f80e518f6034c066814f190e3a2420382b118e231e4125919f21221f9c1c0837506da17743008c7d0d46115410b8c83041e31b41cd87131bfa1e74374904f00da143c004880108623204260905a880f3a240a78c87183e039463d81ed01aa034c0288f7106da39346388035141e0a5c8f9806b0bba181c304823d18ea1b8c7578e4718fa0c54a3c87411fba131c63f8c83080e083c317943b18d93dc660f80e503da3dc463880351e0e01ac63686e3041e1c24641851d28713dc60a78c87183e039463d87e718fa115410b807319061b8c10787091df30e6c6364e89829e321c60f80e518f607b40698c77061e0fa41598daf06da3dc47444daf983e0acc63d83e9061e03948cf8c71006a3be417082e318ea094c6de8daf05b231f42ee863d1fba31fa0a7cc1f01ca31ec0a78c6d041e44563628c829f7739cc7c9d1f3010e31d23f3c0d30c12422210bc0e503da115429284c70f2e3f2c18e830f1902321c33e8c76829f1f9c0f68c1f010a053c63e85df0992115436a8f930562092c638414f8432053c0d08217010a1f9c06a8657183e3eec01582570496094c63884470562182c7398e47098a535463f4fbb8fce307c7c984bf098a320463f840101aa117c7004f93821e02140f680d30df91f9e06a80c701a6033460f80b3062e0c741888c7518f631dc12990d3042208346378c6b18da05e43f38c71006a0ac47838f6986da0a5a3f3ce4d07b641b23c2c05f01b2417c184832d064631d46398c77010e09147b4828901ce445439c87e70f0a116c7c98c810c6645cc63f459186360aac26d84cf09aa320c6408c7f08b603a42c88fba99fb081c10a8c6f19fa320aa6cc01d00fa53642318c7ca9b3007403e84491cce094c63a8c87062e0a4c01385dd0992536421a94db299e31aaa6dc7991bfa05c46f38c6f03e244f40ac80eb01da416463b8c81041a13bc78c54d9804e533ca6654d798d614946418293065a08541f254d58c86101aa69c6091e89534618b8c87061631dca5594a4a99f08440b754cba83e31eca64945ba8b631d2a0fc30f063a507aa64c30b062e507e63b8c870206134c78c538186da018402b84bb01d2507c3718eaf0f2639a4a65938118d60a2c6398379212631eca648c748517115415585e305154e06030941f0dc61e4ca6584e308aa1864212837f18e611cc1559380a83f113c074817127a601cc9e88c77055631c4639824b1c9a0dfca0f8c6aa99712ec60f85dd089e10d4a6594cd8a3e31aaa65c18d2899507e0748321089a01740b884bb06da0de41c08375053231ec2ee81fd283e31c49e886e30f261c24400801302ad507e0fe904f009e09cc08382f7283e31d2a64c1fd28f1531e6ed8de728c905ae14b802702d553167a982b118e231e41bf8e4ca98711a464254c19bce5132a5fc0431ccd52f66ed8c80a97711242225489a91231da7b4c5e30bc231f47b48c86a9730cbc64380d701a61b14a5654b7864e31d4043832118ee0cbc64380530612035c06980ef097e1c0c37d87850e2e198c31986c518fe320c2d1854d0ac631b482c94b5875606a2a59c1fd00a60dbc6a68e931d561ccc008828e9a9b002c0068d4c9c0b03bc184832d065231cc63a944f28a231c473a8e050fe543e6147870f21f152c6635838b18f552aea559497183d52ae3048c7d0bee321406d803508aa0ac403786eb29561d7463b94af86160b8c1a05319871605bc08e9318a95703fc6378103291552960818c812952036c07d8c1f0206320407f8c6f294a31cc06494af18fa52ac14c54af81fe31bc07d8c1f0206320406d80cb018e3f2c29294ad8b42320aa55c02b0196111aa54c4b90976529e63f913b18f95296043817903e20c4c1518fb11ce644dc1b684bd097e31ec64191c5190d528e0b881792943059c635546786160b8c79b8edca0771494a334f5783fe07ec0fa8c6b18da31bc7ab903b183d527e3c9924d1b7a36bc63e85dd0bee10d422a8c84a57b112406d8c8120ca03f42328c6f183e4af4642549d897e3202a4dc2150b41526663c8e6f18e1525e07c8c6f01fa522aa4ac62f05bd524e009801502b21c3c14454918f321e6c6fe8e5b02b20044144548f8d063212a46cdd51901522e2d98c80a91319dc642548780b203ec06c54839906146ca415485875207240df54839906510c3c98e5d02e2036c217800f001231e4036837f06f63abc6398fd918f551ee0f9830f0f9d51e604383151d25397672e947b261b063463c4f25861a0c4c63b8f2518e939760c5930d1902397463d8387071e51e463e84c9113a0cc464354798806)) (q (ReplayFast.packedGroup 6 0x336e0668c81029e019c6398085017231b4105820d041e31ac63d8c830a3a52ca427c3f91f091e360668c81029e019c63981ed1bce08141018207183e31ac636905918f6021418c836f19b639da142cc77050351bc642414f81d203b43c6407d819a320403e94c1183d01f60a7806718e60c64142828118f6456c8b9807c829f17740a78c7d00ce31cc06a8cdb1f5e3214155884f000639aa405c06d001210c20a7c0cd1902053c635820518de0d16109946a82d731ec10a946a829f033464084bb00ce31cc28f814f18de379c1018207183e31b463d80e9104d053ea4580cd9d120334642846b029e10fc63e414f82d631ec1068c6d010a0854641821118d6456c0668c8500ce31cc0f684c70a4a453c0a7416b819a32140a7816b18d6081463780e5041631b4042821319060334642806718e60a9c0338c73063201540f686751b4a321ca18875482d7336c0338c73019a32140b582a7029d05ae0338c73019a32140f6913701ce053a066c06718e60aac1a280e518de0814101820718d631b463d836f19b6033477187111bfa001c72d86e902d6177486043459016019c63982ab03da3be463e85e308aa44bc18c8c7b22b60d148b9ce5f00e53be666d8ef8a2b7081c1088c6f02f231aa77cd07b18fe0224405884f80ce31cc1558ef91906117403986e31d5e1c247ec8c7b042208346358c6d0a3a4164427507b88be37c2735ccdb00ce31cc02a81ed1ce20214636820b041a39aa7d1c2ab0636476a7aad08d05bd39fe2e0863d0c1d202e0338c73055602d477c8c83098631fc4058449095a4c42405ce7f190e02d477c8c83098e31f440586e319b601ca77cc06718e607b41098215041231ac77c8c7a9cff02d4060806718e607b42658c8304260854735cf1718f5202e73487150e1203040338c731cd6177473a8289051a31d411e80111cfe31ac1b78c7b040e08546378c830a3a202a73fc1ed01aa034c105821318da320c2618c7f080218f416f849f07523e8a735c0b500ce31cc0f68e7f18f639ac6418213041231ac77cd18b18dd39fe10a8c831cd7130c89d8c7e941f03ac073878d98de379c60f434583da0844106821518d641648ad8c8286030c441a2416b80d601c407484551902167463e40cd840a080c6358e6b18d901f61038211041a31bc77c8c6a80cf01f40338c1f0f66283a033c07d01a6019c0b8816b18f1019e066807d040a31bc07280510426320c1088c7b00ce07b4069806b0dd63abc3ae8301052e47cc1258c7518e23d54a3c8c77099612f464384338cfa3202180c7b300f9033603e80d3019a00d4638824b05320a5c35d838902ca413a03ec06718d60c0464394c7183e10cc66d807d0f1939ce9268c7a93d317f414c443398d6019c0f680d3183e336c3c680e51cfe41ec6fe86e900e601ac22e8453006a321463e910918e10c06635806701a60c0414b8433257e0db463e89e9183e05e463782030412081c6369059190631ec8b9884a93d331ac33bcde702f631ba180d4c7183e19dc6378301288d19de60f8c6b043205e40cc8e728603092c638803504a631d4043825500ce07b46378203040e31b41e28c7b07560c5418086770cfa3214640845b01d212f4463430198ea31c463b830105c627a28b9c70b0e263a543ce9173047a092c1298c7118ea0afc17082e31c4231da8b9c299257e17742fb8c7d190a131c22a88b08f1b31bc1038c7b0412320c033878d08663dc63628c868f1b31bc1038c7b040631b403380d501a6033412a824b04a631c463a83c50756240c8a48957143615f40ec87290e4e1b043c682e913d249941804e7f983e019c0698cdb0a3a147c6418c7d041e082473f943518da31bc6428c8701ca442403e8f07006a31c2507c06701a60a5c8f9825528c631d463e8a0f18d6147c7b88215041e31ec63683c50756287a7b8cde719fb31bc2d58c82941f31d4108820b042631ec63683c519060eac28d8a1e8be717cc7334067a98e307c66d8066880f1c4c3ce8434829f1a0c63b406783da034c60f814f190a019c8449093053a31c467e8c7506da0ab4a3b8c87010e0c5c63b8c6b18f20de43418407190231bca5480e90406416473b4067829e32142fb8c8700ce31ac1088213141d019e0a78c850bee321c2fe8c7d0992307c89e8067190608541048f70a27b0e8463c4f71880e31ba033cc7d0a4a321c2ee81ed06da0574389879d116210dc033800f002639dc18e831728b631ea0a7cc1f03da034c73f82b10566320c6388c7918ee467c844837f06f20dd41b6838118d631ec0a78c6f04063884636905905ee39ac9258c750e160eac38b90fb03521b1463f854d09e6321a73fc213042a0824635814f18dd10ce06982990bee321495f8c7d052e0db42ee81ed08a239fc0b18c6b0a3e05743898dfd0f3a1ba42198435001212ec0388c811d13376c60f4e7f81a60a642fb8c85018e39fc7448c83042608246358c6f297e053a744d2bf18fa146c4824e7f842208546358c830a3a2412739cc1f03da092c638803519fa39cc63d82070422083410a8c6f18d6416464180e50a3a01ac72f81589ce7307c1258cfd04a631d412a83c71ce631bc1018c6d078a4cea739c25318ea0c541e38c1f049633f40438c71006a01440f680e500d639c4375875d1eaa31dc739867719063214109814f18d539ce263943518f9) (q (ReplayFast.packedGroup 6 0x3f863ad871b09d63e5408d8c6d03f20f1c1f38c73010a047c08e80b9004e019c7f085dd080a17b463e8c8520da436463a912f0b4218bc31e8c8318fe131c2a89456a1b307e405c8107005209141d5914b1cea06a426087310a9a31fc74a849f0c5e0b12836c06705520aac63b9487183d3f863ad871b09d63e5408d8c6d03f20f1c1f38c73023a041c01480271fc243648898c7f20da44bc6f78c750a9a52d2889c02909d643647a28c7d1f2a046c6368085017207e41f38c7300aa3f8438187a507ea19c4033862f1b1a120a86cc4eb1f2a046c6368085017207e41f38c7300aa00a408e811f1fc21c0c3d2875b0e360f1c08380271906436463f855121f60eac63a912f0c5e120c1fa8f58a1b331b48368569093d41b602a862f0c7a436463a4fe18e8e320c2638f599e8a31f23adc4eb1f2a046c63681f907ce31cc02a8085023e047405c80c30eb612ec25c8c7d18fe101489d475b8052047408f84eb0dd2046c63681f9010a02e41f38c7300aa3e54061802100ce12dc06c8fe119061d6c64090651e0603f46378c771eb2307a7f0c4bd098e320463e8103080a442c95e8c769f2b008403380db029e03642698c8089d700840338c8709d6036c0a780d91902134488a480b8c5e44bc63a44eb990e13ac88a8d0700523e5463e8c7907ce31cc2f38055023631b404280b903f23a4c7578e911fc24a0c0b8818f285a202c60f4fe187ce31cc2f38055023631b404280b903f21c0472d83c70036009c1b68fc9051e39e463a823f28a2444c6388c7727c241b2683c4c9098a529a275cc8700ce17748d786bb02da13ac64386c51906341c3a3c0670b4113ae08d8c6d03f20f1c1f38c7300aa047405c8027225e31d412283ab0e8e0afc1628c7905c218cc0c78c7f183e13ac8a582a31fc231c28d7cc87023631b40fc83c707ce31cc02a8085023e047405c81070052009c35185c1225e31d412283ab0e8e0b143198c7f09d6030c38d81a90a9a37bc88a44eb8052008403384b7097e132424c8c8118fa13ac7c44747810a02e408387471d2a1c6c37d81a9099213142a68c7d1c1631fa897c3bf05bd0f9e3d983e68c17180c30586a29e37120c1d494948627019c0b8816c81730c2401380b906260a5a6ffcc8120ca040c07e8c6f18ee307c0bc845527a50c4e78d8c871bfe31f418980b90182041c033836d06ba44bc2ee85f70cde1c7c642811f0a1e31ac2d18c8310963f0c3898c7f0f3a18f44588c75089a50c4640512f81720c2483fc02705313c6e05c8309004e0a5c18e8f1b18f537fe05c8dff1ce602e4014831d29a6321a78dd24d017137fe05c830907cf009c14b431381720c24013829701720c4c643831d1ce50e466ff815e862702e41848107004e0c4c26984dd09be13646408c7d190631fc1f3829f06da112c1c88c6b0a4a212c6ffcdff11110e4601380b906120f9c14f811b023e0e441c58c7b274644ba1f3c31309ba31f426c8c7f07ea137c64184d3190202e406081070052006c01085dd0bee321422684310f2a1c5c1f383a9248643ec38f812318d90f9e18985dd09b231fc26f8c8309ba31f405c8309020e009c03382df18ea0c5463d83e71e360db4632cfc318d50c4e05c83090042009c03380d906260b7c63a831518f60a64a55949886270c2401080b90052006c013924306260a6438fc60127110c4e01483a901720c240838067023e143c0918c6b093e31b463f86710bba182463e8f2d0177168c64140b986120084013806718e60c341898c7718ea02e405d8f1d05b102ee639831918f602e405d949b190502ee639831318ea0c6c643863d18fe18bc18c8c7b01760ee463683a9061a31dc03383090172521c60f802120ea31bc06081070052154487d87190e3e3abc3d2848300120fd463e91af0892336a05dcc7300ce0c6463d8313200a31d205ccc73063231ec184806707c60c6c64384d918fe137463e83f509be320c0108f2519020c4c63a830d18ee0c6463d80c1017602e4083802900360ea492183b918da154487d87190e3e3a443d284830c5e3194638823f0da600d460f8fbf089641fa792c31b190e019c2698f24a86353241898c72a7a307fc0fd81f518d631b4637811b00ce4c340b4533b8056111c26d92bf8b52320a2c8c5e10b21476e3198c74a31711947c450f9863614942f390f8a2b712fc2648c81102631f2897c31518e93e160fe8eaf00a6053ca3c8c750dc61e4c00580130f9e0c6463994c7183e424c2ee8609100231f23f2c1fd00a6053c0bc905921821b8c75787930e12055c00580131f0a321ca1a8c7d09762004a3c85dd0fc943060a78f0d00da1124227845b18fa32142fe8442a0b307f4029814f00060024002803502ae31c43898e7d21221e742ee880118fa18246438f85897e0c747494835854e20d277cc17104713b8e26e8067064a521a75ac3311d13019c1f24e6b864a3ad266dc0e5030a01b23fbc4250cae1a0c308478d8e7239a43ce86e30862002403843458fee31e2160d093053231d411e816b862e0b02066c08705c63a7203ece5b1f91019e03e8c1f00ce1124063942480fb019c06684591901019e0668c8100ce12f464182092899019e0668c810f1a31bc0b580cd1902053c03e878d18de019c1a28c6a80cf019c6398055019a32040a78cdb03da0c64749873306de0a3c008817b1ced) (ReplayFast.packedGroup 6 0x41c05f806518d61b8c384815900ce1474a56460b98f6417c63a460980ca31ac01080670c1117b601485ed088d18267ce810318f63c641b78c728bf30ee463a45ed80ca31ac05c8107096e136c26a84cf190631fc64081ff0112053c2f685971cf517be0bc8c6e8b2f165c63545ed80ca31ac26d851d1905063e0328c6b0172041c0c784b709b613542678c8318fe32040ff8089029e1474755418f8052380403284490bda37f437485f9183e17bc639818f18ee41a450793d30b2b230c642418f804e019c0c783210b2917be2fc8c1f0bda37f437487111cb6112405c85f30bde31dc05a818e8bf3379c23394648bdf112405c85ef0556118464245ef8bde01ba2f9c2a7106a17be00382868bdb019463585ed03fe1d1c64145ed80ca31ac08381570b2f19dc8348c1e857f1824343418f80ca31ac02980b9020e00a415f832506420c8c18f8c8718e631ec63a81fd010e063c749814f190238042328c850bc23f2472d84670e22307c8348fbc87af1c3c7e442bf80ca31ac05c81070052008403380d91026521c06d80ff1902307c637817903e2055c73b8dfd010a000c3748c6d00da0484091844908b617e4642416d810e019463580b9020e009c03381fd02da31dc15f8c7306420f5c78c948701fe307c637817907ce39dc2cad15b190e182414c43e786420f160138f68857f0f5c0328c6b06de09140b68c7703fa021c02980b900520084033818f0e8a3a4c162862f0cb6321c1928ee301b219c460f80ff0bea31bc642817920da39820b6c06518d607f40438053017200a40b68c6d057e31fc1e28c7306de0f5c0c7877f1d263f4425c84c318de32046418e3f036637621e2c3c507af136c26e8f7119050f160b68c6d0242048c3058fe0857f05b46368123024200a426a82bf120631ca15fc4d502da31b40328c6b03fa021c02980b9020e00a4122836f031e1d143bf8e93058a3b741eb862f06763f6c72b8c830e6a165c6fe90e8831f1ccc7b78fc882db041c0328c6b03fa05b40d480b9010e153415f818f18e60dbc2ca8c830052111c2ee8fc90e6a3ee43c08fd118dd0afe26d84d51906154463f418f8172019463581fd00a60ae40c7908b0f9200a415f8c871fc21774301905d18fe18cc331431386da0a6a0c7c029096e063c15fc609088d063e25b8c87098a224463f416d80ca31ac0fe808700a602e438c871b1d5e030c08f8c7302da0cbc64384bf190216741978c87097e320425b8065005217f46428dd51c02307c224906927a505b625b80290042019c06c84470c12321c25f92bd1c01047e38e87830e921c64399824506de0afc143833b1ec101960148065190e047c7ac801b07ce03240328c87064a31dc1978c73078a0cc463d8a0f017231e40c78c1f02da05c4a16818d00e61b9c637416d87ce0194643832f18e60c4c1958c75003603241928c77078a395c1b6806702d9063e0c78e66878b0a9c2f98c1e86270f9c0328c87065e31cc02a811b18da0cc463d832b18ea0eac122832518ee283c81e80d7010a02e408380290e621ccc74a87171d260b140d484c10c5e205208fc3e700ca321c1978c73065631d4122832518ee283c1988c7b01ae046c636811f023a02e42ee84050bda31f464282a921b21cdc1444065a07a0f9c08d8c6d010a047c08e80b9062631dc18f832118ea31cc70b873100ca177473a8f4b183e0aac64283c50bde31f21e2cc7300aa132437d814f0fee3202032ce170e620f9c1898c77064231cc02a811b18da0c8c63d831f18ea0eac122811d078a40f404280b91a0e1bec88a8c7d0bce44347a58c79183e03940328c6f031a24a288ac3e701ae3f8601484469c2f046c63683e7062631dc1918c7b063e31d41d5832118e6091481e80d70172041c0148e950e2e0b140d4862f0c6620562a6849f18fd0c4e1f380d7023e0474014881518e60c4c63e89038c16111a189c81518e6283c70b8c1f0992009c08e811f1fc231e408d8c6d07ce0cb463d832718ea0eac08e83c5207a021405c802706fe0a6c2ee83130daa50b44814fe18566321463c837f053617ec9dc4e1787ce032400d85f2902b0f9c064801b1c2e0a9ca2882a9183e31f440a8c849c2f283c81e83e701ae046c6368085017200a470b8c8309963f8460f8e8f18fa44542ee85e12986110288acde718de015450787010eba452c63a83291b4a31ea747ca0f0bce450c638944f1d1e320278fcf1f1f4617747d78c84a22701cc2248e009c2f385c25f84c91902217c63e4e1780aa283c81e83e7023631b4042811f023a02e401487010eba396c70b8c7b1fc2307c6f38da518dd3f8681e8055023631b404280b91d260f9c06b802900ce3f8463e85e7289639e41b694449fc3111c70085dd08923c7a70bca0f01ae032403383290db231d464282451c2e443460f8fe118f940f61f380d70192046c636811f023a02e40148021016202fc0fd81ef03f2320c6378c7b1bda379c83a832d190e307c63b8c73054e3f8463e845320793f860338785190a17bc2234f1b889640f460f43e787ce31ec03383e510170dec63c475b8556523a275c4b7020e009c26e84df09b231f46418c7f0aa243ec1fa8f1a87cf0f9c6398055023631b4042811d0172041c01383c703f213ac7ca875b0e363f8425b84dd09be13643818c7d190631fc3d2855121f60fd41d5880b0905)))) (q (q (ReplayFast.packedGroup 6 0xee42ee91e9053e18fc1c686a2848f009c18941a9818631cc0138c7b0352091c5078c7706420c4e18982df8bba0a62123cc7b02da31f4083806518d606a44258e7d018631cc0ff852500a602e4755947918ea0c9c08f8f708353030c639836d004e52e414b40c380ca31ac061836f05be31ea061c0c318ee05b463e81a9190e179c123806518d607fc29280b9020e0c4c6a68eaa85bf030c63b816d18fa06a464385e7048e019c8a3424782da31f40328c6b020e0c7c1918c7518f60dbc1eb884a8353030c63b83250352047e0348c6d0052009c043808918ea047c63f41a9818631dc1928f9500ca31ac0ff816d18fa149405c81071d560db41b78eb518f5030e0328c6b03fe05b463e85250172041c50780c3183e379c6378247190e06a40bdc17b1cf506a60138087011231d463f81a90c7a38e2123ca0f00ca31ac0ff816d18fa149405c82358bce514405d41a980d231b40b68c7d00ca31ac08383a9077231ec1b7884b1e9e3f42061ca0f00ca31ac0ff816d18fa14940348c6d017200a401382a70176179c64380c3010e022463a8c7f0656047e26c863d05be06f424f40c380ca31ac05c81ff18f205b463e8525020e39ec8aa8eaa81773f9484a843680d302ec0348c87018631cc0328c6b03ee02140b68c7d0172041c0108067064a3e5408f80d9290e03fc0818c1f18de32040bc84bb210239dc641836d0dcd047e0348c8700ca31ac0fb808502da31f402980b9096e136426f84d30e0631fc6418c810f3a0fd4292844b085d02ee0328c6b018631cc08f836f18f60db463b80bb1d11047e63b80bb018631cc0b68c7d00ca31ac0108067023e31ec0d484b70976227406c9065183e200c63741a998ee283c0348c8700ca31ac0fb808502da31f405c810700ce3aac2928c83034b137c2d0411f8176283c0348c87018631cc0328c6b03ee02140b68c7d00a602e4010802700ce047c37d882707ce069438b87a10a4a31d41d48c8309d60b7c06c862f0c7a31fc1fa84830a9a380a08fc16d18fa0194635802100ce12dc25d80d9190203f48328c1f22ae31ba05dca0f00d2321c0618c7300ca31ac0fb816d18fa02e4083806701ae0cc41958c7b18ea0dbc1d5811f07ce06a4263854d017501a60618c7300ca31ac0fb808502da31f405c85e7099201a41238c77141e3a3c11a8c1f06de1b6463d424780d2035c0b68c7d018631cc0328c6b03ee041c033831f064631d463d824507560dbc87c882319061cc438b8d8d035101a60b68c7d018631cc2f3806518d6041c010806700d2091c06d814f06260364640836f09a2133463d8c8318fe3cdc796424780ca31ac0618c73046a0dbc63d80691d1108d60b6823518f901a60b68c7d0992030c63985e700ca068463581f7010a014c05c81070042019c1b6835d024a13ec18987010e0639dc7558e791cb61e74292852728a20a3c6418c77002a08fc1238f0308621cec6408069089a0ada189c16d18fa019463581070042019c06d814f01b2320426884cd19063f0c63f40c3804e030c1898a0f22de31da189c1a10186168c01385ed064e0cb41908c7518f631dc18983e68bdb030c83f45a382da31f40328021004e019c25b84c9098e321c641832f053e03641ae81250a1e380a061c02701860cb41e2d24d052d030e0618c85078a053c50787e6878b31ec0618c850be217dc1e2816d18fa321c11ac4c900ca31ac0fb80850172041c28f8eaa834b0194635808503ee041c05c8e7702e2014c37d87171f9a069463781c904690f9e0328c6b010a07dc08380b91cee05c402986fb0e2e3e841d581c91f9a08d463743c582da31f464384c900ca31ac0fb808500a602e40838029004e019c1b683e718ee283c14b91f30df6035c63a8717075606a42a68643093e31fc87d80ba818706840b68c7d00ca31ac01080670c3217b41978f95018612dc25d80d9190241946ff810301fa31bc3718c77183e1c241cd817906da36ba061c06502da068430c85ed065e3e543008c6b03ee021463e80530172041c014801b0042009c03380c31bfa0f144258c8309be168c28792b9052d17b69c9941d0c1a1a74092418f899e32020b6c677183e17b42ee818f06da019463580b9005200840b68c7306de31ec2fa80b103fe07c40fb8151190631bc63684db1d7a41d463a8c77048a0a9c1448e690dc6444a2fac06518d6063c0b68c7306de31ec33b8c1f0bea17b42ee836d0172019c1f286d986460ca463b8c75141e0a9c8a5416d8cee307c2fa85ed031e0db40328c6b00a6009c2fe8ed123e60a5c6428c7718ea0cb450782b318f607f40b6908b07921d7492046778bda17740c7836d00ca31ac0138de718de07c436c8c7b06de31cc33b829708ce52dc64046d98cee01946358de718de07c42fa85ed0042019c21e846708d2525c6408c8501b2053c1988323065a321c63b86d918e519de014801b28c117d62fa867718f517d62fa8c1f017e17b42ee818f06da01946358029004e0dbc6398297296e523233bc5f5183e12dc014802100ce525c06c8331190e3754a4e45f580ca17d483486768beb12dc2f6818f06da009c0338719019217d464282b3055631dc78c8c728beb17f42fa8c73190e0a9c25f8c770eb6320238cc067052e31cc15582a7190a31dc2fa915b190d19de33b80b5096e00a488946e786de471463d4677896e) (q (ReplayFast.packedGroup 6 0xac4639909118e10e2603380531902531c60f84d918fe137463e8f0f0f3a1bb43cd8e5b1d22022426f8c83096e116c0a78325051631cc3038313298a01b46358171069745dc2f74313a98e307c0078005006a31c4726824b209e0db41c48c648517531c60f80671fb20a2c8a38c7a85bf019c2d694ac819b0cd464384df1906015c0a784b70496094c6388c75061603341188f56858331dc50784dd09aa321c63f82990496094c6388c75055e418a118c1ff040252c20b6c16d257d05ee99d89e882db136c7b9415f80ce3c640a9d19301fe31bc0818c81024731e41b6837f06f20e041ba8c6b0fca31ea08fc2a7061a283c00780671d5e1ccc03985f302e241a41b68166818731ac0fe8f16816b0fe465b40b381ca048c6374061941e31dc0a78c8100ce0184083881318fa31ac28f811f18d6283c63b814f1902019c0308107102631f422a80b5016202cc0618c831e06134402e8c7320da178ca4994910861030e08f8c6b141e31dc0a78c8100ce0184083881318fa115405a80b102a6030c458805d0bc631ca0a9c4550f321e746fe86ed02ba45741b6800528bd047e0728c6f029e3204033811e820f307c5078c77016a003c033832506420c7c6438c7318ea17841558e75020e31f422a878d02e205a48344107983e0394637810702474c34090c00f00ce05a2083c0e518de053c640806718d6041c08fc1711d49041e5078c77064231cc1918c7b06de0aac1928c870bc20c7c63a8e751cd21b8c39a8dfd029e32040588157000a01c4224843e8187019c06d814f1902283c63b8e6b190e204c06c8c7d099a01a41fa8c7e81730c841e2407d8e82019c19680b918ea18cc03e8c7d0bfa4424638904718ee0a6499d8813190102e638a8709098a195c23a91f321260db41bc838b1f9e02e463580db046102ee183904081730cb402e87930112019c2ee85fd0be217ec63e805707ea1f3c218931918d620840f88c8318de112c7eb8c8080fb0cb41e383f500ae1e443c98741098a022462f863308fe15d403e8a0f208e1f3c63890891c9e17741c5843718d607dc99b407d898a18cc3cf8c7700fa1774331407d865a1d048449193058231c41c582e118d652941a5406988aa4112032c02119f9014e0818e6a8043019c25b85a0801f05b463e806918da003c26384c11906472463f400f80d231b40328c6b0172041c0108067001e320c0a9807d0176321c08f84df01b2014c64090651e8e03f46378c77183e05e48b0405380a6048c637405382be01f405d8c87023e003c64180c302a60484639816d18fa01946358053017200846f38d310896307c63b8f7b02f61e6c3ce8e5b0dda17cc0a8807282f705b463e812118e6112c01080bb190e003c6418d3118ee057c6f38c1f11ba17740328c6b0172014c0a9807d0186047c7bd84df00d231b40148889085e31fc00a85631eee125a0afc0bb190e0484639800f190600840918c6f1bce34c460f82a718ed048e03e80bb190e047c0078c830186054c0328c6b0172041c0f8817a8177003c641807d0186054c0348c6d02da31f40328c6b0172041c00d802100ce048c63b8f47190202ec63781f11f96307ca4380fb09ae399c63f8171011239ea05dc0bb00fa003c641802100d231b40918c771e8e32040a9812118e602e40b68c7d0bce379c838844b183e135c9aa9083054631fc3cd8c710f920bdc8ed8662817701f40078c83004201a4636812318ee3d1c640816d18fa048463985e70186054c0328c6b017202ec0f88c6f1bce3c6a091c16d18fa048463985e7001e320c03e80c302a6019463580b90042514405d81f118de379c7eb8c1f2892320203ec153024231cc0b68c7d00ca31ac05c812300fa0b7c64385e7296631ec191832918ee31d4a288e051cea320439c879d210a416a03ec0d702a60484639800f190605b463e806518d6041c058814f141e320463b8609064a0c7c0af8c8718ea1c442f3807c85bf054c0908c7300ca31ac05c810706620cac63d8c7503fa0dbc797412382a60484639800f190601a4636806518d602e4083856318fe022409182df190e0cc463d81fd1e250b7e091806918da003c641856318fe15340a9812118e605b463e806518d602e42f394b3210e31ec319832918e9048e06b8153001e320c0328c6b020e02c40a78a0f190231dc3048325063e057c6438c750e161e84091415382da31f403294cc8243003c6418121064e31d41978c87010e02e41908c77141e01946358053065a31ec0fe87030f4a048c06b80670b35048e0348c6d02da31f42a6856318be31fa090c123024205b463e806518d6041c01394c7183e113c83f85dd086a1e646fe829706da43a473941238242003c641806918da05b463e806518d602e4013812302a6531c60f817918de06a463f82df0129048e09194c7183d048e0328c6b001e320c06180b9020e009c09186fd03fa31ec01383c4848f137c77641a989ae37aa091c00f190601a46368067011244b463f4121801e320c061806918da019463580b9020e0084013806719023f5c2688c6f01b207c407e8c1f02f2166c2b18c7f01121bf2061c02100ce036c0a780d909a23202007c027018631cc0d4832d1ed2030c63981a9065a019463581ff02da31f4292806918da048c09080b9020e009c42587130f3a091c75580870112003c63a8c7f086e) (ReplayFast.packedGroup 6 0x14c00a8c73054e019c3c2918b1909017602e80cd1901017605f8c8300a60054639830d141e531c60f82a700ba030c63d802118fa017c25f8ded190d03360108c7d019a321c262907b18fd033605f8c8300a60054639830d141e531c60f82a700ba030c63d802118fa017c6f640bf80a60054639830d141e531c60f82a700ba030c63d802118fa017c03384bd0996130c6408c8718fe0cc4740405d801e019c0664021801e019c02e80bf004203360b48e5d02dd02561b6800f00ce05c40a894a080bb0054639805d190201c4a638c1f00a60a9c1868a0f08a61b3a03ec4d11dd901c62f385e32856321a010c05d1902014c00a8c73061a531c60f82a7141e01c42ee807d190e50ac14584c7004101f6029801518e631ac02e8c81061a283c03384c9046a149499e407198d6014c00a8c73061a531c60f82a7141e01440388c870bce132411a88e104fa39e43e7800702aa4fca038c05d1902014c00a8c73298e307c153942b0bc6115447088dd1d1600860108c8280bb005463994c7183e014c153830d0976283c22786cf0bc63214a248673190d00560298a0f298e307c03e832718ea0054640805d18fa113c066809480bb01f406b88c300fa0cbc02992ad002b01f402994c7183e017400a82b308d6321200ac309065e321c1938c75065a31ec090844901ae283ca638c1f00ce053c00a86e30eaa01cc6d2817100e100560438a0f298e307c02880670e821e443e7820103f20f546418c6d0b3e0b148e4854d002a318463f414f865e321c264845f18f9033601a82ad00de1bac3ae94ae80bb01f41938c75065e321c0298a0f298e307c0668c85056601746388ef5024318bc319945280bb0334642805d001e092c65c824b00a6531c60f82b300fa0c9c63a832f190e01740078c7f0c66013c01683f907fe31f43248455147503360668f2918f9033603e832718ea021c1968c7b065e321c1848053141e531c60f80510992033463f91c307f612b46eb862f083a41f4027870118e21d2482340cd80fa0c9c63a832f190e13241968c7b00a6283ca638c1f00a2085c1a18c70812b085c638407d80ba014c50794c7183e0144033809519023a0463f8089019a31f403e84c107ea0acc156942b18e231e464390891cde467c1bf83110bba31ec63581fd1d263a442298430819b0254640805d00ce3cd203ec09519020174033807d1342320a03ed4c7183e114c2608089012a320402e8053141e531c60f80cd190a50ac643831100fa1b5446385dd006a4224638407da98e307c0078067046208040ff8c7b18d601f40b386e302e201ca066c053298e307c03380d909a6321c2ef831127a23a3204ac05d00a60cd4a638c1f00ce025464282b308b6036409082c118fa1d7c64380cd09be136414f8c8318fe0db411894730a4a0e4444480050f3a1bb402d4121990a014c271833502420afc63e41218bba531c60f845b00a6283c033875f190e137c26c8c8318fe3c3c3ce86ed0b5a4f4c77c8c6e812b014ca638c1f00ce048463e84bb029e17742fb85fb0be2321c188815f02da0ab46388c790fd239bc8cf837f0cc631ec1ba8c6b0c5e1b1435181fd1906025463f84d70abe3c2a0b6ca0f298e307c02d802f001200d44008c710f36092c3ae8f3104ed057ea638c1f0dc61e4c2c6414f824231f40298335298e307c033908918e200d4156805b0dd61d74a368299019a4372090c5fd02f5041e319874a80a7014c63b40cfa8f21ccc7e440b3a3e639341824061824631ba02dc44f1ea5014e02986811909014ea638c1f001e019c02985dd0756016c639815f21220d14638803500c231f42ef8455190e01bc26c84df0dc631fc6418793111231e42929471207501860b6818e80b7014c03385e10bc6321c63e83251ecd014ea638c1f00a6017463982ab10ba531c60f805300ba31cc15580610166016c63594c7183e019c1a5883281671aec02f805d0c32463402d83990c2231f4a638c1f270210ca030c05300c2033c7444061a98e307c02e8c730556017c63e805b00c231ac30c800f00ce31ec9d5831903fa0a2c89b84bb02e2528c64080719d4a31ba029d4c7183e003c02982ab056231cc6388c791c9a092c1c08375209d014e0298c87298e307c033807118e602cc79080d918ea041c73a8e690dc60484a63845d183d01c61c48053190e1864a638c1f001e019c78c84b7064231f4a0e8455029e320426684d1299631fc64183f500d21e7437683131c9a31c401a83c500e201841f3c17102cd0c4ea638c1f07ea01a43ce86ed0112115403386bb04620c4c36a807101ca05c48bb8c6e829f003c0a783c518e2393412586bb209d0c8626d8c830642019c40985a919010e26a638c1f00ce0e24639815f064242446388345078a31f4409816d19010d16a638c1f001e0394030834518dd0f5e7238298878b531c60f8455006a12dc00780671fba01bc63f86e309ae1e4c6418435116251cc81d438980a6321ca638c1f00ce0c6c0598f2101b231d40838e751cd21b8c1c48c7d09920a2a1c4d4bb298e307c090c07302e2048483440b38636531c60f84b701660a2c2c88c7c8517115436740b3a98e307c059806080a7531c60f806700a60c9464080d9029e12dc26e84d909be31f463f8c831e1e02243cd8e911cb60e241d58fdd006a31c4848828b18e50eaea638c1f0556))) (q (ReplayFast.packedGroup 6 0x31dc004802118d6005406d80cb298e307c02887cf1d2639c48a786e30e66001c0398289089210b42ee844518f901be0108c6b002a036ca638c1f010e021405b8c7518da457c73040618012016c0108c6b002a036ca638c1f01fe31bc0f88e6106da017c043808528a9017e0108c6b002a03fc63781f10206320406d94c7183e01443e786e300bd00260108c6b002a036c06580c9298e307c02882a720da0a8c63b8c8518e2040c07f8c8118de05e40f880bf0f9e3a4c3718e9100c200240028e77050620044278c7c80c3005406d94c7183e1164036405b804231ac00a80db0196531c60f805118f607f402d8c77020603fc6408c6f02f20184639836f226e0aac7d88c85019a31c2030c02118d6531c60f801500b631dc07f8c6f00c231ec7268c711f76018ea638c1f1c9a31c401a801502a6008463580ff18de05e40818c8103fa036c02882b11da247cc642825518ea17eca3c8eaf2181016e03094c7183e016c15682a7029e31c41258c7280b7005406d94c7183e01440108c6b18f607f40678e930e6639f43e7872b0dc6032c0378c7306de44dc73c85f302be1774031805b1ee631f2037c061298e307c037803518e20546125801501920a5a037c061004231ac63d81fd298e307c028801501b6033c3e786e30192003c0338e71294631bc832919f00de31c2067c015018a003c043808918ea31fc0678c71049a32e20a7c0150192531c60f82a7052e31ca067c061004231ac63d94c7183e0ab40678c7306de215a067cf9300c300846358c7b03fa005406d80c5298e307c007836d019e31cc0a880870112002c63a8c7f04a632e46388061190241940818c6f18ee05e40b34061801e021c63a8253011231fc00a80c5197231c4005836d004231ac0fe80db298e307c0308c7720d2059a037d4c7183e0ab400a80db019601bca34814e82cf055c72f93b682a30db40108c6b03fa005406d94c7183e01443e78e930e5639f40a8815f804231ac0fe801501b6531c60f8051001e019c6409065020631bc63b839b07d23f3463694851d5905460108c6b03fa531c60f8051002a036c3e786e30196031400784e300c231dc0828c7906ea0e040908c71006a0ab4a3488c7029f31f422d85948243092c8274061802a531c60f80ff00c1033e1b6802118d631ec0fe801501b6032ca638c1f00a201c489b8fb105560a9c6388c8518ee040c64080cd817e1f3c7498e770dc61ccc002801100da0a3c22785dd1f5e31f205fc087230a31d2038c0210b2d017e22c818500e50086007806702de51d402f8c77004231f4007806702de05a40b8801501b6032ca638c1f054e02fc0388c81089e01cc37185a1290502fe02f8c77061a531c60f82a7004231f4007806702de05a472e801501b6510c367405f801e019c0b7805f101631ea02fc02118fa003c033816f02d239740b8836d00be31cc05f85e70bc60a0205fc01501b6531c60f83191f6231c407f8c6f03e601448c280cf18e9017e00780670f6605ba010c00f00ce05bc0b48e5d02e20db400a80db0196531c60f8021190241940818c6f033e31dc1bf837b07060ddc6398c7b262a0a9c18681f30bba3cea02ec53100a714f45da402180a6008463b4053802a03fca264021a98e138c007806702d2005419a930d020900560108c7d00ba005426d93d11905005602e8067019a31ac0f88c6f1df2008463e94c7183e014c00a8c73054e01740668c6b03fa31ec033805f20be31d41868a0f017e1b8c3758e690eba39d41a087f30bba0b846388e49088d03360108c7d00a60054639830d298e307c153800f00ce05bc0b4836d02e202fc3718e69051a030e2ee8f72817f008463e94c7183e014c00a8c73054e283c03984491f01017605f8c7500ba008463e805f00a60054639830d298e307c1538a0f00a2019c1fc80c31d26022463f84d501b20cac64380cd0bba3edc08fc4491be103360108c7d011231fc26a801518e63ebc47085e11909030e0108c7d01863804061805d004231f4a638c1f00a6005463982a7141e137426a8c8718fe022422185dd0242386463d40bf817e320402e802118fa014c00a8c73061a531c60f82a7141e01440338087048a452c8458e930bba1d241fc80c3205a442c2208c7f190e035c3198e55058a0f2c79c8c7a8187531c60f8053002a31cc224811e817f01740108c7d00be014c00a8c73061a531c60f82a7141e019c26780bf01b20cac63a80c3229617742ce40c3817e008463e805f099e019c06c8331019902fe061802118fa053c05f8c7f190e008463e84cf00ce017c0a880cd20be31d4319801518e60174029830d298e307c15390e51ce9054605f8c7f0112008463e84cf00ba017c029801518e60c34a638c1f054e283c0338151229604843054151804231f4061814f8bba367a090c05d00a60054639830d298e307c1538a0f00a2003c033827d1cf2001c1b6836f1ce20f9c63540cd98f6133c03382012959030e05f8c7f0112321c0108c7d099e0174029801518e60c34a638c1f054e283c033844908ca047c78f8c850eb21e1418083d118f502fe0108c7d22760054033802118fa017c7408053066a321c05f833318f6133c02e8c73061a531c60f82a7141e003c2ee80cd089211947db80c302de3c7c35d907d1cfe382a066c02120c102fe0108c7d0802133c02e94c7183e) (q (ReplayFast.packedGroup 6 0x97c8fa466383961f0a324c2252635182e95d83ad088a1c3c73a411d823a533a304c69f0d361a848469384828b04f40a2802c8c0f058456d434582020d12143c1ef050d17f63588f6a8bf7122ca0945f98c9e4de22fbc575214917d6312923a8be7082411c45f18b023ff22f7c57d1fd5116e26091288807116c201432381ba4e32118c32321c5085e0bb88a683c3078410b41db83b608c22f6c0831915168e07b93ee80b301649d0459f89ae4d922cbce45243d1656325931c8b2312fc999458d8ca2497229fc64f263d149e32590a689d7194c8d442f38ca60bca261c573212d12f61ad8cd6804b18bc012449f8b162f5224dc0f31fbd120e22f8f8288cb03cc8b14447809638ea222c1f7279910fe17293ce886701241fd84b1083910c607086f2880700d41588f5287ff158c6f743e781c21bc21eec147027e23ba14ec32d05390f161fc8e6c87770a3418343ab8b160e0a1cfc3bb174e490a1cdc58b2421041603b809d02090e467b984728713141c7ff4383844a18d21bfc29304b90dee35883cb1db2447c36543778aee068c41b436f824e4cba1a5c5b90d6d0d16269800e86874ebc3fd8db0868344cc3434333826a16040e9432f8c96194c54c432b811e160c6df82f486430b5412e4313897e48aa180c58523050bde718837085e31ab476742df84d60b0216bc7f11d321e242d583ec858b169441242c18ffa1b043eb876b05650afe329826d0fa61d8c159d3f50ba90aae2db8689216e190a153c05f0d3a405214fc8310d95005600a860e8533084c2d0428f87963b02146c2751dde09e2145cd9b0c8d0a2625d8fca850f05fc45e428586a2361a140c61b0d523a8a0e2ce4510521ddc3df8ac7075d06fe0df81c5041e159a13bc04d24da107a139c4031c01091e015841e848b01247cb423b8096011c0f442359e7e4d1c1de4231822a080c0e0421781e601140564201a4922d0a0fec6530e9d063e323830509b2440a0bdc02b05ae0b74195917882db172402f415f808201fa0abc2cf0609054e204849c82a309ac1a88ea2829f192c84e41238246353c69482a318d1048e61e8c4d05623422090c1210246309c0a785ad1871053e68282ab1875048e61482b1054a31242d68c468243048466c8d270b5a3492090c12102460a8c67085ad1a95048e61785ad18cd048688d8d4881ff46ec9258ddd222d033e332823a819b19a47cd40c18a920302062c4cd095e126a061c4d720dd0306299853f180902f605e89430a52252a05fc35926fd02f629e893e81774f0432040b9994a30b204ac65523bd01ce32a808f0b0649f2038c50105e101be1e6923680d70c1c12f906a80cf402c6008c4b25810196167864680c70df41f24061805a172416a805f891e191a02dc57d281d00862bc92e0802b1a7c34b8394801f0cc4839400d80b2498a004c049160d001e07293b0800b12247e7400380060db489e4003801a31cc0108c6b298e307c0048c6f02f2000c00a80db001e001463b810506220c2c1878007190e31d463d8c7d2856094c22a93d300b61b8c7a18c6c800b00346398003004231ac00a805f18f6001463a94d118e2092c05c400580be31ec0068c73000a008463594c7183e00246378179002a036c007825300b631b4783802f006a31c417b827280bf00540818c81001a31cc002802118d6531c60f800918de05e400180c1017a036c18e9059190e01ac3718f852269016e83c8b47208100360048c6f002a000c0628f251902032c16f40058006005406580c9000a31cc186831b20da0a12002c00918de000c06094c7183e019c0028c7b061e507c63b8c810246018a002c00301820012004c003002a03fc63b830f18f60c2c63a8311190e0c3463980c1004231aca638c1f000e31f400486e3293e14941238c828013005407f8c77000e31f4001830f18f60c3463994692931001e001830f18f60c2c63a8311190e0c34639924d1b79000e00a800329020194001c05b000e31cc0018005a49a0084635801501b60324a638c1f052e0a747278c71055a0ac463b8c85020603fc2fe8c8118de31f4a6b8fca8007001c639805b000605c463c8379073d000e00280730dd61d740108c6b03ee31b402d800718e6000c02f8c7700120e141c6800d18e2018463a82530175018600a80db295d003600a80c5001e0482004c015000a01cc3718741004231ac0fb8c6d00b6001c639800300be31dc06480671d7a31d4a4c824128cd001602d800718e6000c0108c6b002a036ca638c1f00a239c400280351cee31c41b6815080070084635801501b60324a638c1f00ce021c04280b70006002c63a8c6d00d60ee4371870907ba055a003d4c7183e019c0038c71047e005406d80c900b6002403886e31cd20a1c1b6800d0e82018463b946718ea0a240108c6b00de3af477d81f718d900360038c71047e002403886e31cd20a1c02d801501b6531c60f8051012a00343e74071800e31c4a638c1f006a0024010801501b641a4035400780e2001a006c087010a003463a8c6d22be0a1a003c06118ee002402d802118d6005406494c7183e019c037800703ee07fc0f88c6d190631bc83280730dc639a405f8c7d2892321c8e2836d07c6395c2fc40bf802a002406580c5001e013c1fc802d047a030c1444073802a008463581f118de419406d94c7183e1164039400780c2) (ReplayFast.packedGroup 6 0x294a6a7c53d0c4a29262988a4887271684109839285331aec14c839c9a9b3d7c05090ee9a971834301860108e649fc70686869a630f641ed80d89a53189451549fd8c4a27f2693c5350a962412692cd1f0a32103c0a24d1f882e30a24d3c5c5134d345e2cc85a11a13083c2b643dd8d3a0f7428c49a78d3a170c4d34d078a8a1894682c5311469269e0a28518934b26942c989a6814b0504052409b896a159c04d8832902b0bfc40a83029467188c3128a350a5628ca122c24509692c4e106871093ff192c91649198c4a27fa48bc04d0a31150e55887f08a83150c2a089168a73341448c8539162534162958543123533f6335843d0c21133e267827299f7085406c4847908e340a67ac41518d50cae32a832a818315dc0604bd1881a0512597c293270d04960d98124937304fc016498f8f121b6246dc58923462a8a399c25f15b5182e1e9939b0b12068c1d7882884530f4c9cd8589105218d489093270eee08a41358ef51b6117362c4834f0d5a4e6c673882510521744892451d8b9a2cbc6d3898f1b521ccc11283570d5a0fb43c586351c660bdc3c4861b0c4a14742a4860a8e670d5c35689b90a9214c42d588250d96236c30d862510521ccc41549b98c6a38cc28e89b89697132c74e460b8eee182a2e6cb2f16962f444c78cf506ae1ab43c281431ffe408c27d92c9093e1734412449f8b12127a67ac53117492f4629e853117a133ce05481e6969714c45a54ce187a636dc7538ce11c6d03460aa80d099c3161467092ba99cf16247c34ce18342460a5bbc3d303462ddc2e88ea88b9b37ec2e6932696ef068c2bb8b7699b347cc41f4b77902e3a9c75c4b2f965e2cf459783d316ed1356337910709aa3f3a600cc011f9d0b7684682dc99af192c5f24cd38b7642b2662cc290a3132e62be8992996f0af47f44cb3997e31546b58d69196635940198fd4996b03246f1493f927e07a2652c7d92141324696290af04be049c431d03710c6231a57ec57b15f9322e9a991888eb31a74350875890971aac76740198032212a643c0192359321600c91fc90670064419471180321c42223c019088d051600c81448fcf00643f346078032181a1eec01907b90d1600c8344873f00641cf428b80320a2a061c019018523be00c88ee819b00640664c8380323a02004c0190011320600c904e98ff006465c400f8032003a63ec019282131ee00c940898f3006495c4c778032501a63ac01925c531ce00c8d3098e300649be4c6f80324522583c019160d31b600c926298d700649744b1980322c62633c0192485319600c927498c700648f64c618032434a62fc0191e41313600c905e9893006483a4c4780323c7261ec0191fc530ee00c8fd6987300646f64c2f80323e72616c0191e8d036600c80d8805b00640164c29803236ca60fc653183d309e4d78ff6983f09b43fd4c019be2185a54ec65315392f36328864b17992f567ae856a892309ac2dc834f092248fa5dac09f26cd2e9e329864b154d2d1e2e0939895b702a41824a398c4a186c51c4061882e0182563c019202a06f4807848f07720a2c3228ded09ea289604d84b491730b3c45c80648ed31da46004a0f8d423002030c019083a40540de806093d308f482a49af8032366a4d0c09d10011e163d98784931f14c45c14963803246d480582cb106524fe9c181ea82cf039c0b34939803202a418288c7068e0d2481b81e923fa13b4927848909ae121c49c85af26f524e601382cb270523ce14988f29253187c89c49038a9a125a46ec089010a32d23a2c34f0e89231e0548306816302c403648c38ca216e46fb48bd9a2e179c68f48b1a2621a7480748a785aa0f0a44ec04d26112246167901307821a7c1ac82151dfe3fda42ec85d0c3e189c5f1485d947a187452e48578d3e1a6c350861326265072427cdf506ce1a4c812484b8232145c22346058a7a29aa003c60518c636746c78cf5000e3312203c0d71c01057628f840702b920d604180891921157e2af84d7269507366738c9f039a334a060c1a3266d02f606080bc9067143c286802c8e231a7438844078992101a020c04104f1209e0208f40904733ec67985e719c1208603284d91fed205602382789027032c06385a0901717241668642900705f48b9815890030b3c18147fb8b0204d48a941258a1e04923a7c5b904d61d3a3fbc5af20051fa602184208fcf4ba49cb47e58d3a19023e4c08706163a4a3d9c9330a6624e23cfca190a7a28423cdc45b1e4622223c6c9cf0afa40323c2c9331296151c5ed47838d361a7c3074781a2d612d23bfc6530ca22aca3afc6530ca23c223adc48f1f9d1d6613986168e9f187c2eb47498d5e1624365474781c239ea17bc2f707d90ec615c83b0875f1ddc3df83af0d2636ea3a2c6ad22a11cbe045941a807300e4743872e8e770f2c3c5473984d6258a097c0e3025d1cde04585ee838b16240e2473589b2125a399c7770ee2182c1b8471d8ca20b7a38dc625144907160d1857703891c664c783cb07a62642097c4a309721bba096c581201a0cca095c719025e04b40958b1a8e33250c47f813512391c4609288ee8e1f3b5c9ba46fd87964dbc9b046f38afa268a378c57d13551b9e1e492ba8db308943e1459586a209ac2ca46d58af226ba367c53d17111ade8dd91172495192609a8648862b0c6418a8d2a8cef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223c4f287ad251234a24f2c5310d823a643c785ab07da34a24d3c53116691eb62bd87ac92bb15ec2bc8b5492b71a1c726861092ab14f499c471b8afa1c6a4a8c5790afa265a48cc57b0afa2572447c0150c4a28223d6c015111d1c6e2bd89948c7329ec2958a7c893f2b5c2958ad882a7054c24f86250afa254224fc625093e0a6431c871b19a6254c2c18a008e3729142c189648c731044619449f802a15f44aa4153893e194c3128152893f127c31286390d5a25444f289f727b60d3c9ee8e25024e27bc81187ad13e518e600a862513cd127e24f88bf159627f224fc49f002a189496189fa893f00543128a16880f089476d42998a8a28e414c871b2512283214cc545002a0a64589871b1232127c4ad825f141a0f34203449f8e36151431c829914662f3424f495b8c32256a24fc0151b4e329424f495b918e02a433d8685016620fc25a46398a8a005428e4407869e4b143b0876b0ec62064682876d10221e2476242998c32005451985450532101c5e6895a880f186400a8a330a8a2c4c28e8785134e101c34c86a10a12142c2838d1f237e0b2c1488c411f3d101e30c8519122e103c0a28c6705960ef462083e5080e18e214cc51d16a2264c65c864b167a089414c85850b121fdc5a6449f879a127c74c4b7f82ba408a589c545174e005428e813312b62832565c8171b6e471c1e685ab1e29256e38d83cd0c4a49ec4ad4a0d8c4a283252bcc5718b211546b84a538d4e1b22526c7610eda3852307c8ef0c1d283600a8623141929262bd8aee943f31bc0f54a058af215f44c146e18af61b842fe412582c204ec09249dd9066159a483d21d108f16149ab47ed8a7a292216cc2d9063e47ba38fc98515e61b64572471181ea4412303d2f10b5d180e27a84ed01b1180606580d5046d17fe1e591e68b87193423c92448a8719443258bfa89ab194c3258aca8733211c8a0439390261e021c5c40d18d90e1632893c48683194c36b42b18ba21d9214cc7f11c5e435441484e3066a0d0214ac61b0c4a1524483425b8c36189429e8a4c802b00540c6c531031906668c184d702b9063630d8d6282d3188c51c416584b619120aec5072301054e32589f682433aec502410598aa0ac468a40778a0e1a8a00acd4f1a0e00540908077042a363410a815d02a501de0908d071a9e00540b28077052618041c58379020a081c2068145033501de0b48d071a9e005409081650cda19ac30c818d082a11cc9c3918d11de01dc0b0813d162603620c6cd071a9e00540908165087617fc082820708c6497c0a28517097904160b48d07002a353c09081650cd6199433686570d4e1aec1f18359020a1fdc3518db50822105461483c707860ae4165818d10521b220c6c7eb0a864c8c4ee41699a0e353c00a812102ca19b433584f7068a3eb40b483791bb606720b4c1211a0e353c00a81650cda361c106866b09ee3eb430c8d9b082a4e1c8c688ef027a1c420b2c6bb0c32269c20a88f302d1054e30c81531b0e1a1c35d8cfd0c1e3124a43869d0b8a170c20a8607028a06620a9c6bb0c320a544d3860e8243341c6a780150c3204840c6866b0cda168410983852752105414986011852054c0b2418d8c320a640aec6190d7605720a9cd870b32083c283856d2046105409e8b068243341c6a780150c32054c33c812102c60e1493f93a9081a0a4c3008d9c8243341c6a7801502a619e433586650cda195c30c80d900ee11cc21d94350bfe0e1420a84110932181c6ce8c6b200613ec5bf818d024219ec1c941218c32036403b8411077a0934298812114a6290484d8a5687271a9c1c985310b6616ac6768cef1a510e4e30c8c2b07261fb41cbc5311a510e4e2988a1e870b10eca1a8cf527c5054e6838d4f002a1aec30c815d02a505a6306843b1b39057630189a70c19054e35d86190c1e1e0c1ce841502c223ba00acd071a9e005430c815302ba0e4c0b48293070a0e5c38f41698726353c0a983a70c324e1c8c7869d042205a4089851887271aec6838d4f002a19ac3368153074e10eca1a85ff07264c3c7d68cf507310e4e1ac932082a7341c6a7801502ba054ca1a82930c320e4c1cbd27f18510e4e6838d4f002a05740a994350c02059630c927f081a31e20aec6790029054e6838d4f074e1aec30c839516fe463421d891718d500561d38d071a9e1aec30c815302ba005410a81651a9618420b2c43d0b41057635d861909de526c1c985990b420a4c2838213271e0e5c306835d0876245c01641539a0e0e9c6a786bb0c32057406b80d509de10f426a8d6b283a16bc1f1839722ce460c208815282bb341c1d386bb0c3200540b2815d1a96341c6a783a70c0605920aec0151a0e353c1d38165070a0e2c14a86bb06da18646c38207041a117c306918303da11242ee87111d0602e49928cc11ae605746c14711882a1c420b2c6bb0c3232ec30786110f0617141cc91670422117c3438edf188e383a00acd07074e1aec30c801502ca352c6838d4f0c320e9c00a8603852610ec30184151b3b30a463c41658c320e9c00a8293052a341c6a786bb1b0e366ca0e860d072e170c0b284150059366e22f8d06802b1aec00a4d8d8cd6168214cccfd0f060a626c3c4ef09ee03620a9c66b087a35ac0a9860c820b04140994d6b8cd610f4270410598de036462381049acb0cd440a4a538c4a) (ReplayFast.packedGroup 6 0x22c25d3c65721a12dae2c1808f23392d661de8c4107c92d5e91e8bb696ab2f2c1e68b7494f729ec47f4b519b1248925a3cd8b07252d0e41985688fa306d428684950ad917562dc85e90fa217520bdc5c702f628ba100c20107a649245be4b1785a628ba56bc6510ca62aaa55cd40305fd2a9e8ff83cb079a2cca4f9c9f323f529ee112893094af03344ae4a458b16305251cd3010c8128ce2c58c16945f12343234a0189ae19124f5d3050ad109267b68248929336644a48c6893073dfc12449338cca46ec66c924a8f0b19945a345e39306310a2a3c5470f0914de69385368a8f24cc2a3417d82fa32f22f0c9eb0bc2178c6bb49eb9a6a177c69f49d793f214c44f849c9a49618b24c1cd35089e34e24aec9af0c850b9e67f8c9705ce34aa4adc0330062000a29bc9090a6e29624a4c44f1b4123f66cc8d8f0c66355a477ca5711dd151e2a3852f129523ce8a6914491df31746bf844f1ae9211e6bb8d3f0bc636123eec7dd0d7920d62bd857117e9073641a858303991fce28387f307f615b22fdc3590bf631aa3cfd04b11de31e2331c6bf243a211c37a458d836600b224fd3750cc63b0a0dcc1b9093e14c45b545558af229ea24fc5550d7e16340dc88f3093e4d8c3cf48f38822369a38dc53116ad16360dc858d0aaa257438d814320462d622aac64b00461552277c7f90d7906e627788f3245a06e40118d0b0a7a2ae42088545154d23ce27788f311fa48b44a483cd0d5a008c90986bc9293008c35686bd100e1d8c25f896491fb48b435680230d7a201c3b184bf145d23ee2988bf091e713bc356802311e61af440388110ec61e3c0dc8c91245906e627788f30d5a008c35e88051b6e23ec0dc8bf091f7008c2bd865123f123ce27785311781223e62393df01b121768738fbf060d20d64c08575130d209e2bc8ae28fe7141c60491828b1b16342a48531129116362a484ef0a62248a2aac7f91d9d13be01186ad21ad12fe13592c4893b15e456b44719bde16ba21fcb07249d10ee4f5942904d22992218c471104d05a60b4885c880b037421f428981ca0a22201c5c511e50e1e08085f286ef021441a411d870e047218dc5812541063e0c78642862715f495141518c4a054204ac58301290c361089318801b010c00642af86220c4a123c01d048d0aa6075947a854b0c2c3f942998aea155214bce1d25d90a46329932c84fb15fc2c6423f9d9a322a0e6c577161d066629e89c882bb057424c80d5206206620dbc65314e50636041843082df15c45c841538af215ec51f41078a02164c1bb41058a7a4942059c0b3130615fc4c040b38b02160c58540ad833e044c0ce4023831a054c14885dd002a0e84011866d015a223c1ef81cc815b008c6a78153053202cc00a867b082a09e40568e130173083477f40ad851a09e417d9202804702cc0568153052200541d082990046223c1ef81b68167353c0568153052200541d082990bba02e444783df047e00540a9861905220a646a780ad01720f7c1d0888f1a2a35a42ee8d6f0166184469982a5221e39a4371846308063152059c01502a6186414882991a9e02b405c83df0742223c6b48d6f097e1a1c20a8349068e177417091f3052e02cc56d8d51004e00ac11e85c5020e1d2c06a843d0c6605bc3068d670d3212749788fff0ad2399c8758105196502e6011867b274a23f417f40238c321a1c1a38783017233f43088c470876008a05cca4523e60a5c1f29202815b054c148801507420a642ee80b9111e0f7c05681b7047f19b40e6c67b1ad20b846ac8a39146603bc699823d061a0aa20dbcd690c321124343895b1ade0d1c1a48ed51c9a10f425f80d9193a34cc0f680e31f46118c62a40ad815a19b400a8153052202e41ef888f074234546b485dd0cf60b846ac8a39146603bc1578d33047a2c5a056c01501720f7c6a78299111e0e8468a8415082200540a98619052202e41ef83a10532223c6b48d6f097e1a1c1a485dd09de041c0568c471a6632740f6831b054a08fc04180e304f902e6202867b1a9e0a6420882910c32054c00a8d4f080a0d1c3c1834907420a642778107188e18446208c4b250a0be416587f7082a23ec6148a01036e23e46248fad039a399c05c440582a6353c14c84050822464400a841511f60a3401582cb256e2d7c63a4405802a054c14886190d0e19b451c8d4f05320c1c17f82cb082200541d0861901e2105405688fb18522d7c079802906c2101447c8c7b1a9a275c7018175264a35723c1c6a10d3643f43c1429182a6005430c86850cf22c4c51c91f305222052154c2a91c0d2c5e1868e0696274ed430848fd8596028c1c548fb881a00b247ccbd10a31073699281cd1af223e447d847911f929d602581e2948b47cc14b8255188128e68f9829704960bfa011cc41035a0be40118c4903cd041e30c868702a6311c1a385dd05c200548f9829704aa00ac11e8c410932223c1ef8d691ace35bc6a884bf020d28ce71c8814945b14f4601482788ce209c3084a1788e610ec21044ef89de035c3358cfd0d0e0a5ca1980b2941b06ec506856b0d42312a506c1bb0ad92806014801b18ea319416381b701b127f62d7856a804718640118783077d008e8f980231da127de2988b4293e7186c53a49e78c36189451649e58a7a2c5a3d6c1bd1cb1054e14c8d4f0822054c0998ab10a62)) (q (ReplayFast.packedGroup 6 0x141c208900f0d5616142e3882500c229ca2e9c7d30ca6342c96a8b850a0e174c80a86ab082e06f44d74639852e1a9c35e88110f1e201c3b182810eda1b548fc88530c72265448c93bd25f22a4a4cac96d12ea25a44a8c3cd0b99246697c8a6490a713c40dc848f08161e0420980c716be214c63b88e985aa31d2429c1b726a22f523c5c58511611b5636a928912a11db63298d0b140a47e22e9c507091e4a340138a390ba51d7e02f86ab059a20ca39bc48f00ca22e434e8ac68de715f4379471b8ae215f44ba46f38ae2266a367c5070d5744c480786571da5129e112878a872f00a40e042818166097c1cb86cf0502186c38d92c50ec23a9c0dc8c45094e15f429e85490a621aac925824d0572188c12f875f0b96033c6d1851d171213ec47c893a894f14c44e142818166097c87080b304be342c0dc8995167e29e41408b5b2496033c15c8d8c85030a04253834d06a2204459882cf06251b3e6df8397872e15ec05986510d57097c595463b8a622da21cbc39703721944059825f0c761db431292f510a50e5e1cb80b304be1944765880712e64bd43f8468f86be0c8225fc80710221d8c3bb878f093d0cf61ac89ee8533164c14c40b3867a02cc34784bf26c624649b186aa897f1a3c0598015097d1a3e059868f06b20cf400a864b0d9e2ac45d889c5044a1a9c765878b137a201c1e383350e460efc18381a10e6d1b3e3478653067a360c2988aac8d1f02cc34786ce8d57005476786ab14811b3e00a91f925561bcc1e582c48d1f194c325868f067a02cc00a8ecb11d220443c789a30d9d27b62a282ae9347005476588110f1e201c3df87770ec6268c4a9849f175e4efc5d649a3802a254c954925292a714c45c546cf93462bba347c33d0166005495a868f25a214f45f4468f8c5e4ad419e80b3002a1a9c76591f91022194c3c7868f1d9620443c788070eee1d8c47489531346127c36749a38db22b82347c35913461a3c4f789ed13ea29a24f7cff3259e45c24d6c13525151a3e5d58aef026a1a3c51349a3935a25bc7f99171078e260619a86dc92a72eac577925516f123a676588110f1e201c3b189ad1346260476c87c31c4617d475f80eb1de5220e04790c28edb194425fd2f523f10cf605982a58af60a9219cc5c118f10a9632881cd802a47e2059c9530166503497a40b392a60e840e680b30c4a06e43538ecb23f2201c402881113de1d8c3bb8db70eda1e3c50983cd097e471c93088e907da2604442888309960cd419e8339043645c43e78ae107be1d546d893af054a3452509c95303722b542fa8d9e839b02cc4a98b3f0d5a18945778e85097d02ce6e485830ca2254c50993630c4a06e405981cd12f23b2c1e68805102233843c7897b246e360c4b44dc98ca2254c31291f89427254c509940d0b0625f2509ca130d5a254c32886251d9d284e328895326c62b424fdc2b92435254e4a985311481254e328896128fa246497b895292c314c44b049538a62284a429c62f13f6214c4a98855044536fe2988b0c933314c44cc4d4598564bca56cc53115b1088e95983cd1ba6086c1118d451d320c4426590aa9b3f360c5984a9f81a60ca464e45418a822a7a6bac6530ca229a21a5c61f06950c862e4832085bb171416e4b178b8e2c5a517c5c7145d292e2b98a4a87371ac41cd400d881a003263ec0f518f927be6cf89ef1ae90a6628082989b6b15fc6da4dbd80ca208424b4db58ca21fc26d9cc4b0b4136be9cd93d71b530f1c32b93a68d131a247674da7802a3b2c96a880693eb194456b868f026a25ba3c2cdf10f0927be3568e848167503405946058c3627d22edc5db0c0a14f42158d0b13dd1816134826b0c090a5e8e78d0b052d367e3298d750ca212fc5344d9b892616ba486c65312193406952912a93bb2c1c4ee4c458a622fba61bc1bd0fe51dce6bb839c8eb3035c3b9437f9a02311461b415d96fe408c1fd815c86b7006c0a3893e85bb0d6c1bf42db8d76344416d8dc905ba035c3ac4d998426460a6c7c2d518ed36367118b30829b0b5463640ad88de067c056814c97134dc45c440fb81f60c1a6c4c5452591063e167818e9b07501402481569aef424c9834d758ca2194c53c49ed8ca2194c4f646f38af61bca6b9c665249646ec8f98ddd0c2135c6166818e9adf4d245644d6b9dce11ca488c91124e5126606a84989ac7253423c893c9abb40b488586449ab32414628c9090a662962622cd01188a0a846284c018b8230026abc2ef267e48da6a8d13b1e8a19126a6cbb3179611e45e34d4b8c561a1a694cb950a522e6a555c57b0af22aaa693cabb0a522b0a68fc269224d341e5b2852916d934162a48531124d33f6561808f17e524462a48531122124162a485311209290e2b8857b148533be3f68a590a5229424e8c9d10a522762676cc1d0c3e297a2c3c5871b9d336619a929099a727842c18bfc8bab10b42ea4cc188f246e265cc529181532ce9688ace994b190c32285c7092d0116a02804502ad32760668642991700b424a828a8d131a248934a398b6e28e2634c5b90bd51b9e3738c091b61316615c82a696f715e45bd4c578ca21b02615d2891595302615c81a1054d0886113822098071bd432c90331051234e32588d297f716241c14a9d8a8a2a725fac9af00ed08864988221136d2fc65f28bcf08f22f825e8c5850cae) (q (ReplayFast.packedGroup 6 0x231a007c1b9001e13c40908619126605a2090c1c50372003c27884f5052a06942778807100a36dc12d86850cf208a41d2808118ba357c1d282751a3a0ab409085710a6e06da114c1a509da375c1144295801e13c428e862304b60f7c1d082751ada347453982691411096e00784f1037219d431685c1237644c46eb42298c8219144678c6f0e3e02944d741b7a5aa2a3c53b917d1545003e0dc800f0c3207140db825b2496199449988cf22f21a1c2098e6307ca08a212dc6250c3618144f38a150ca630aa0dbc1b90c32188c0e2851d036e0a542e0924b0cca1a1c8988e63063e3ba4710926903cd06de0dc86190822096c2e0924b0cca46ec34391310912398c62f9359004e2ed2007c1b7038a06e414b829b001e18b49258665119e45e429c84171101003e14d8297074207140dc81b7034a003c2a085ad882e103c114429b852e07140dc81b70826102c1148b5f1f820a6c3328d4a8537071463381b9045209d414e832118da14e214bc3a1038a06e40db81a5112a1d7c316800f1ada0a6c1148417052d0a6e13a8d1d005645e458b829b0cce19ec6378d5f1a8e33a41f49428801f35fc8598b5f21e23f046c086870b5a003c674475f89de201c3b184110ebd22562e0924b0cca46ec3a288cf091231ba0dbc1b70bb7151428e41b788220f7c1d085db0ca606dca1e89191ad115064858d0b0a812206633814d16b121fe3b187770501214e16490c4901f06c41e147ed8ae22eda3afc42b020a4b1c2d841a5a02e1a740d24745814a1bcc38fc1b10276079238cc7ed26c610aa2edc6a71b86176a379d1790c860b54016453999e2342c29c41a5891e44c46898a0d0349182e6c584b48b9b123c0d7856a86df36f449f82fb0c8e190c26c934a856300ac91342819d860dbc9dd40099efa499c004422991d231c2111cd0b150908063298d1e838b0714100861903720a0411486650b8246ec067924b22620ae411184f10d0e0cd415885cd0c1634bc38f826d0e35182e95291208b9b2b6437982d70a6229f216bc65304da3702158c1b9045219940e280cf050217048988cf713ee0ac445f853115290ac66a2865314c9088e0dc82810b8244c4100861b0c461864317883f04fe0ac416b86ad044617341a783cd044a0bda2e6c9511375088e533897f10fe2e14440865304450b5e14084a114ee264c5698b4d112e1bcc44c865304da370435382250b12339c97e8e2f07a20aba158caed167a2a3c67b88be8453071410086250c3606e414089e704520b5c50a85cd0c160d3c1e682b08c1725444ed45cd93122fec59242d789e2123c39b840b0f02104c0648b5f18ce363c5ac4229840207144f3861b0c4606e41408b05169e0f3411485cd17b908a639b8aa5251222fa0e2c60b038a0804311851d0c3206e414084f104520b5c33285c124961a1c89882b9066a1c646c8940b0e3f0f3469785d11ba51c663128a1b16ee1b562988bbc85af0804114860b038a27cc4f3834f05634a2411282b105ad071610081c515b108a63058201038a188c28e81b905021c6430d86190c5e13c436a82290cca492c34382b9066a1c7c6c889a522411c7e2e689b28453276c4d4822913691b5630d848f237610444e6852b13a90716140861b0c4614744cc8619037213c436a848f13ee07143328687066a269c112941507e217449a041c593e62ce40e28b6e8dab189430d81b923762852305c28104022b6436a81b90c46147438f861b0c3213c430587450cca1a1c952833522411d164f98b25038a2ba2305cadf0c162bd238fc61b091e46ec20889e48dab14c44c24639881e141c03045d389121912253c2cf22e2055c51780a718ce31d48598c7c8403174c0dc82810daa1c7c10080cf0d4e1af440288111b6e1e3c1cf83c7094e38b436e833522e2097c870899b0e922672253c5d30daa0a0410081b9073e0f1c8f58824873f0b3c51793a71fe60f0433d839e84030a042e986d50e3e18e414084a10d4e3b2c4038805101e204439187630eee36dc3e6878f04022cdc3a2857d093e129c1128fed137a0f341e886c50b6a22544f647458e322094298858913a5080676588051b6e201c3538cf723f21d7c100874521c20d3c09385cf10a61ffa100cecb100e1efc99a8b45165a20949df82008ebf1c644d9939b13211c7e35386bd100a20446db871f03720b3c517878f0ebe25e4253822506260f1c1f883c1066a0e7a3afc1b915ea36bc56846398daa174c3af86a70d7a20144088db70c72265244dc15713de029c63346398d4e1af440787cd100a36dc40387630e460a042508639132e129c29e82251fda26f41e683d116ae37a444d89ed27ad265e4028db70a7a272c8be89968c7306e431c858927ae36a441249958f1e06e4167899512f2089418983f106be35924bcc97922fa261a4cac53d15e11d7e36a871f0ff21af4408878f0ebe48c471681988e3f1fe435e88110f1e14c438f49199d9620443c788250b5a0fb23afcecb100e1d8c31c853d154e17345a046d58ba60a040dc8737091e2dfc0dc82810ba61cdc8f0841328821d7c412869d28011aae9308bd1238d1a561678b588c732edc5a293bd1365174e14086390d4e1af440381b90ba61aac20886bd10221e3c36a871b23f220143b6874521c20d3c09385cf0d2a214e27d85188edb151453b46d594c224644b446ab8372) (ReplayFast.packedGroup 6 0xfac3c782e88603086414042e990622f241e583eb28321e2412f87771f164eec15c81a106021b041748acd0afe19445fe457f95b623ca180c2b904be2f241e588f306022b6c58e430197fa15fc2ba8c0b0602306247dcbc910620a3c60a430186021a52479cbc907962ca44f0830b1062291434a4899879619de05486770f121d8c3bb8ec324b64eea33bc7c31db2086419a8cf3118e068433b454397fa162460e85431ba21a2c673470f96523054387918319711c3e5e481a1036a2e84387828e907f2f243b48865228206d423a86a116e60f042b483cd0d660ae41678585183a1b2c9698828858f0b1c181481b837a322a3f6c50126611f6e7fd86911c491f664cf813516c91d3e2b18d208dbb134467d4255865a0de4768825516b20f7a336c1ad2221188e0438fa68c1315342cc45f9913229c22a5d3d504d22f7c53844f380460f82267c48d20a5131628085931f69125e158849686e31acc1b891c11c6d127e9e5828e891b1edc3b1841d8b0226b21aec35d16010e8e19d83a282a30f2c0a8861b0e76388c68583e1104a1b7407581f5062e2d2a1aec35d17ae2f6c30d93030d7a201c3e9874f14690d761ae86570cca2f645ed86a7004606e41f086bd078e201c3f5932305722e941e5903917050f7600a8d0a86bb0d7451a8bd9160216ec325826b17b6008c8f843a384ce17e47ad932a86bb28d45ed862506ba2a84353880b174a2c042fa8b83274e0b3c1c5c3c7130220521aec6251a162c02149c44f05250c2e3c7876b0efa127a16dcba907962e1a156c2cf1f3d0a4e4ad806c83fb162c1bd4199833227420d5d29917d5051e4b0896681ff28c41e58a2280ff067405e407780ae02242608e92801b10541c5400983fa00240dc86bb001a408c004807706ba00d68fc864b0ca223ea006c143027e051c00481b90a2e0a5c1d38035097a09e4583807f0a2e00240dc814300ee0e9c25e800d028e049c315867f083a0fe44798bcd23f22bf49b187db147501fe0dc85dd1a3a01fc30481aa80ff36146bd84c51aaa206c120922d1a161d2a01ac143001206e428b83a7028e04fc14b81270cda12f433d8f5504f200343398d1d1aaa357c62e82e30616090407382ad006a32a4750854b0fb62402006c143028e003403f407780ee00243f681b880ef0f7403b840f082e31e4007407780121a8403b8417001e30a414982db082203fa16dc4f31e5503fe20b8c29249e04cc16d827505b901de35084f1099e105c614800f181e0a4c33a93868013170492580ff0d76002416a83590d4601dc61483a3082626921d1d24b00120b542e080ff0d760d643518c29059e01dc20b835d153a47e21aed281281a290a004c0ff23760fec1d186bb0b82002467a8077134900261d186bb0b8246ec925848d097a1a8c19c835d028e002463f8623059206dc18381eb113a124c1a48c848c471aec14a448d8d761994283862305290e8e2e086652376492c898848d0fb2188c6e3883f0c560e8a41fc4170671188e2e0880b0c451f668dd848d0b82199489888970806188e0db8d9c87471a6460040ff8b8219948dd924b01fe18ac8f9800f0fb2377430b8699122e3df463140ff8cca46ec925883f01fe318c12982d5197618441ef86991bba3ffc2a485310c460e8c661892283fb18640118015249646ec332800f057203fc631880b04a632ec58986990d0e3ffc2a48531066a24440fe891a81ff051c48b90230d3203fa41fc60504a6104441f49a58c5603fc35d8d72934715e45b24065a0261a7c03242ab8d2227ec15545c38aea170a4cec26d06a2365a4cdc3b720ad266619d8d5692ff07ac4bf81e881f73d7c07d8080932f03247d2473181ba4fb43984995a7ca2452263cd35098e34ea4c9c01507c126468028edf06050a6652e8a5f0b7e0a624c4c33b0655261661e830692ff080c8bb497997a615fc5e7429994b2291c52d829914bd25461e383cb22822e8249fc659245924ce2df8ffa9233180c25a488184d629723fac61902d21aec9258881237516de1678ff306260f1c90b42d186a21ac42be81a30a020b449df86570f821f1c3fa877d0b6e3fc2485c9e3026a3032482c57d12cd23be2bc8c0c91d315e45284899957604d44bb48978d76492c6e38cba912b11d46e746cd8ae21b32440cdf1222d1fb6283879f897a18123c2c41104511d7e13592148d2b4e2c36546718af62ff22eac26d0ba9188e8b38d9906dd175630e85d48c0b103c2a0c41718d914e62bc8b1a8a6f15e45dd412586ba0492277d1d116350f9e5f1852f18290e56807913100be4054409820f190d0dbe28389ea86b714f45f3431f8afa15c429889d282cb12240b243198af21fb214dc1a502650a5e1ac879e852b1e148dd428d8596480a12dc25f024e24e2114c14307123ffc20a840d0d3a142c614836f1ae106de051835a83574d348f483948243034c06a8670805f4854916400f8372071400780a9005e20041a3867b0d2a1a7c7fb402f838a003c05482e103920f7c0d584f109ea1474311867f0d0a231c862855323e60e840908c3f194235b469e8d5f005e0c641f341ab838a06e400781b70d020d24927848d09120e840d5851d284a380447741ab8742003c0e281b9036e19ec4058681249e12246238cd5069202a4209843f04f206ac7338c35120906de05488c7009e0a32090c0a9051a)))) (q (q (ReplayFast.packedGroup 6 0x32f400c8cff1e920bac10d8c4f067d006607e81010032067c8b34019823603f408080c71f3204741c78c811e1a09446f980190ac21442010c16300b601bc0a9816f057a364419d802080df01bc41f402182c60db401081b911d105be0378021245901be02d816306da00840dc8153056a14da02dc05b02a60b84010813302c60db40dc86e68043149c0b1836d02a60b8402d806f0536003c010406f82c6054c037831902de0f241ab8b1504da1d942d3932680df058c293806f091e0f4c3648657116219142c282b91c6e3b5c9b8406f82c6149c0a98b7b120e01bc88f86aa82c7058c02d852702a60b845b0829b0e1e05fc1e58881268612720bfc8ed02c705fc02d852702a60b8414d82ef002a1b34373816311d20bd430f82bd05d2225c47742ef80b6149c0a982e105360bbc37385370d9a14e41a8826d1d5214fc71381a118b223ba177c05b0a4e054c170829b1d96342c4028827107e36dc39d85a72255058e02d86190a4e054c170829b05de058c310815310fe23bc765857910221cc45dc416380b6149c0a982e1053605ec24781b3237618b42788413096a0a2c63589af013e371c89880cd072a02f42e681630d3238f41ce462182a61b0c31086cc8e631e3c9b546cd8dce0f2c29b46c382a61b0c37382bd05e91b0e0a986218d4e1b0a17ac1530d7e14dc134899885df016c293815305c20a6c474890714520f2c39d85a711f50ade907919482ff1b3415b80210632149c250815300b607240bf8b14856f005401042b591de0e8c474417f84ce1afc19d817f0d7a188434691dd0ece1cf43a882b5056e0bbc17a8fc900621cc20bfc33b04ce1afc40388110e9a1d8c0bf82f4920f15e450e487f80b6054c17081330af22e4a387c5791665155605481b3091e44c440586450d3a1a7c34b82c9202a1c3c640830682a7054c293d3690af60d6a1f3c1e9057249ba116c1b5059e0f9a0a9c55502a6016c2bc822d004214dc43f8b650a721cfc5ca81a5036a40742938c0c90ff08b42aa8537120e016a116c55502a61afc43f805b0152242c12f88c726b6121c1168c4692171afc4b9842a8a4f33cc0938527043242bc12f8763118e1e24932487f962a4d8c36643b19d961cec1e58807102208643bb878f19e60fac19a81a1076243120a9c1530a6e21fc02d9369120f14e448388990dcd0ece76187611d4e0d4456d88c705720cd41d99233034208646794907a6d2008402d81b5203a45046798127078e08641f687890ec60dac13588e890ff054c01093690a6e016c4d1887f036a40746798127043214e485787630f120fb41f883c7066a21943b488c70d421a6c1b0848b088d21fe0a989a300b64da429b86e70a721cfe1e486768dcf15e45ca41538dce18940a946e7802a003a2aac5a510fe1a9c02d92db15560a6c39f935f07961b2c414877711f6155437381b891f70054412487f8af22aea287c829043221fa0d9c1b30a1e4052476c579168122062bc8a10845b016c05481af19e607a4776822d20ce481a43ec2131b1505be2bc816e8e7f15e454246c98d660f4c36488290eee4dc46048eb886ab1afc4838e1e80b7016c502940d186505fe8ee836b06aa0cec3c7873f1db60adc0bf85791f2120fe2bc8af0854732ac61082a3195d1d2e485922c8e1f493c61685668ddf44441e3927a8ce308943c7872907e2336492344078342444216bc2e91742101c2a18bc905ae278411286710c96307439b839f18320f1c1f687871b6e1d2a338cbc905ae2784112857d05d22e84203854309420b8447687f10d8249ec95987890e520f1c1e783d116e60fc4888839f06b2068460e8313139e17bc2dd82b9006e03847fd865b0ddd150e20382e117920b5c4f082e9174223b45fe8cd3044a1944360927b25661ca41e383cf07a22dcc8888359275a06841898c1d0bde0ae404691d7029e04bc3628e2e880f0b5c4f0857d14ba2b3416b89e11792101c56692d50f110f9e44891b485af2ca43388bc907ce2b342a182b905ae0cec52e454387ce2b343878c190b1219c42a1865304da20fc40b86c10cae1ef43b5864506ca11d443e483f8ca609b43608ff925f90f9e3878c190b12150c1748ba117920b3c52e826b264e2dcc8d583e70cce033462389a087cf0ba45d085430e1e30642c48bc914ba09ac9938b7306b2404c0d882cf07ce4eb41e38671184e202c209881517fa0cd43288dd28b3f461c2cf86448e1f150c1748ba1036a20fc56688910e1d20fe5e486710a860ba45d081a517fa1954360876b04da4b1c47d895116e519c62a182e9174219c42b881a51831165e56d90c5232219ec0278c268a87307448d8bfd0a86302c13e88811651150e60e891b17fa19343388385102e20a43de895b23ae0ae460e8bfd12b60ba45d081330a8630640da883f0fee0f0c1e3858506b2165a2a1c2e91742150c96f900692b70ba45d0847508f2428460c491b85d22e840998c1d1236302c4ad8571183215060da8b19081e0f0c165854092b710440b492d0923714a460a490185960b5409948fb9e2a1b0410c876b234e340a479cf151ba61b0410c83350ed640dc8e988c68e9730542c986948b1f1b043be90a904be374c9578f8a85d30ba4594457f8b1e1d2a174c2e91d7e1dac47d42e997920f2c1748f8b0efa23ea174c25f05d20cd415c82e305fe2b32174cbc90796) (ReplayFast.packedGroup 6 0x114c08e401181ca01e465680331a76085400c81e109a231346958cdb0dca3a7c0088c9703a2024420282e71a5a004c06940118dca1c1437187411d5e039403c8cad0066014410a801909a2313469583c7015e34dc01f8f270b4630e436e8c2f05c2072469f90bf061234b40b586230586411c00881ef1ef1040e224844b01ef3e3c69a40e39b4a0aa43aa40dd88aa040a062c079195a074406d40af815e34ec0628079050e086a062c0af1a7611d46218183018a039c0c48d38815f037464b84b109ae02bc06e8c9700f200647ef8eed03c902be06e8c97015e34ec26b8563220502be057821a818b310c0748182815f037464b85a30032037464b80af1a7607740ce40af895e158c107874f018a00a400f85c7038e02bc7598ff681bb037466e85ab1a7603dc06e8cdd00f232b40e8822b01b5037603c8cad007e07b462180e31a6a114c19180dd1996073c0bf81df01b5037623a81ed01ba06a469d40e388ea07b406e8d3b1886038c0d48cca81c7100403c8cad039e047c07141fb803251620f6c079050e01e46568d3901b6073c66581a9016902060c5808081bb310c06e81839a6e086c2c28079195a310c019803f0032133425684f9089201b437187930e12085c65e91c3090611ac69a84c71a7a146c144843503da08442f087971a6618f418a410f8f5e01b2034ccff05d601a2069c6831a7901a6696868501b5004e06d818701b601e46568037007e034c191881f09421b8c37287930e0a043c696804f00f232b401f867d1a7e0f1469a806907e6004c8ac942e821f0b8402782e51dd634aa06dcd3900f232b401b801901b60fe40878d37094612e407e844908b2115c6218d3d00861bfc2d493451a75043e69c80b51a72043c06d811f07f200640c180e380f232b401b803f0646034c2508ddd0e9e15340bf8cca81b734e40718079195a00dc045803f1a6a112c25d80fd0942128c69b83fb0b66337406d874f0abe4f1c66585190a9a07ec621817f052507ee1fd87e882ff01e465681cf02161b8c37287151d3e069c03c8cad039e00640fd81f91a7634cc26b8c61189205fa115c0790456310c143c3fb008611b420d422b80f232b42d98d390b5634ec42f8dd71a6a1534229828683bf15346eb419f81d608aa0c3cddb1885060ea2c8c4282ff34ac2028d2c82ef118c7c7414b9a7e0c4469640f7a392332a069c32301ba3b9205dc42b09dd01e607b80bb089201e401f804d08da117c6218d35029632f428f80d31a6e05dc4448c970f32168c6fe81df02fd034e6218d35197a147c06983fb0841052e03c80f7030e33742d5819e81ef01e469c804d0b6633740a58cbd1a7216cc66e821b1a7602ec224803f056a34d428f82bd08de310c07b8ce30a9a37f42228ccb0ac634dc3cd81770942060a15ec2b5017634e42d98d6b19b90ad669c85b319ba086c7dc8d3a830f01340a5c113029505663c98709085e004c0ac414b830e052a10dc5a91a7107862d98d3883b70d3c52690ae81a700fc25984ad192e060469b40bba3c201e60698d3507f201e469c80bb0b523e3469d418589ba1a1a07bc03f19c603dc6fe8cdd088a076c66540d380f234e422580bb030a0d7205dc0bb089201e469c8411081a11bc2308c431a6a034c64b81e1021d034e06981858a3e32f4879810e81a700fc19186e30e12060469b85b30b52337469d90f30e9e05fc65e40bb817601e469c80d308e60644087c5b319b9034e05d8143089201e469c803f0032104428b840d1fbe118c64b8c4301c60c8c37687b501a644ec7a28d371a7e128c78240d391f210f425e80b51dda2d4205dc0791a7200642d985a919ba17cc69d407980f200642418d3501761124236846b081a34f40c28dd72386133410d828901a6043c69d9183190a06762d58cdc821f07b4621803f0e9e332c104821319ba32f40ce80e5021e252c3128802851318bc69a801901b203341848d3f0bc213247ba421b8a3e146c65e819f90fa34ea0c2c0bb08da310c03c8019090634d428b8d37030a34ec2cc8d091b1506263428d2c830b00fc28d85ab030233740c1c1e1192d02ee03c801909060134988899709f2320c26980bb0cfe34f430885e10046150a0c0c45302ed05fe2228cca82fb114c28f81778f5e0c8a03cc40f00f212842598411095a34dc0bb81891f1234d40be8451020505f665e8d350a3e0d720bbcc97007e310c7c48d3508a60fd426083230dc61e4c3c8842f08b6146c2a6816280f301e466e807b096610442568c43192e34dc01881771a6a16748dd867f0d0a34f461f845d004628f20bbc45307ea130466d86e30f261ecc217416f928e186c4a541638b3234ea081c67f1a7901e6278803f095a34dc1c385170ace34ec0ed8ccb0aa224d42978944807f00fc66e810300f1054e33e8d2c823b4ed469a4103807e33740818ee71959040e01f8cdd02ee1c3465e407980f2310a07ec0e30dee024a03cc183195a43cc0be403f82e200640c28c4300f232f40b9803f195901e603c81811959020600c808080f30614621801900f103de28f82888033204c00c80db9a7202d62d48d3a80df11742298d3d016a34d200cc0190cf234fa02dc3b91a5500660818d2d062203f4621805101ee325c01880830202337406d93b51a6a13242298cdb0dc61b9437582a90f9e3a7c3ae8d3303ea07bc0f88d3b1996)) (q (ReplayFast.packedGroup 6 0x2460d986cf082e26ba040c1a1078e444203ec9d9085a26fa03dc0a907ce2b6a03cc6a90fba17aa037c9af153d01b6051830280b70f2c4c940518cae3fea017c2c1005d00fe4b3834f120a4f7497783ef14a100f60998033a4f6259a009c011002500666a48da10bce364a008c8df108d000601f8079195a02bc69b801119ba00040098c4300660064224845f07f234e4074806d0dca1c1401e84a10946325c24d81c900921194665810b0272144c210403d807e004c6218019089201e465680330002117c69c80e900da1bb43da80af1dfa34da00cc00107f24ed47008d3909b602d2009c1fb0003004466e80010032004c0c5807a802734d4621845300f232b400c8013015e34dc69a803f11121e743768a0b01ce062200cc0190022337400084490102178a00cc019002233740e480db192e34e4000805101d200f2028c0af1a6e004c69a88890f3a1bb400c801119ba072406d8c97000201e4656803f141600f675b8c428033004c0008d35002233740578d3700f232b401f80191a7208cc62185e3006603a408740198026004466e8001015e34dc69a803f0466310c0c085a3192d004e0088cdd0002081400c8237039234d428d8d3b002601440248c96802734d40088cdd00020814057801321da410c2b6851b02c5004e0088cdd0002081400c80131a6a146c69d82391886114c03c8cad006607240578d3707ea015c044803f02c200f40288c9703ba332c0858d8b1a7203a41fe806d13d200b2028c01119ba00041028050807b34d428d8d3b0392004466e8001040a00f464b80519b16036a01ec01119ba34d428d8d3b015e07742b685988027004466e870d000334d465e851f007a000403c8cad197a04240578d371a6a0fd4260805700223374044805b1112014438587a11d3e116c23f854d0c5e01bc69d85511996004c0e481dd192e00dc04980e1012e1b4469682e1047a0aec9118d2a8027004466e820303fe01e46568109015e34dc2608089007e070c22584511a7234f47df85a3002634b43a38c9680df32f400080510e163a7c38b806f00fa07240588091199502c60e4801119ba01e465681dd18e6325c696803701c2024a048c01119ba082400c8c871a5601e46568109007e3bc47d083a91eca34ca037cd35015e34dc1fa84c1197a000402d843700a21c2c3d0847f0b7e116c4448449007a01e4656810900ae022400c8d3f0bca18c42a98cff00761b44121806f0a9e332a03ec01119ba082400c823680df015c0578d37011201e4656810907ea00ec368801119ba082400c823700f232b401d87051d3e004466e803f0392077409b8c9704c2025a034c3b9269901460578d371a6a32f4000805b111211241fa84c1007a01e4656810900ae022401f801902b6457422293eb06da34ec6658d330aa633fc01d805108fe1e8c36982411d7a34aa028c019187202bc028405b80f232b408480af1a6e0fd4260803f00321e543cc87a11bfa11fc0ad915d088a4fac1b68d3b199634cc61c80519d7a42fa01eccbd1a6a02bc69b8079195a00fc621803300a2016c01e888880b7310c69a80dd0bc501466218001197a34d40088cdd0a4a34ec10480511b16178a028c079195a00cc0578d371a6a130401f80511a7203a4780806c80a3004403e8cdc807b1e643ce8dfd0dda02c49a74001997a000469c84a11a6a00640288c9700b6310c236851f25b234ec0ff835d007a11440708d3d1f7e34b201ec51f00f232b408480af1a6e1304044803f269e39ec389879d1112114401e405b815e34dc01f817c80a332f40008d39015e34dc69a84c10022337403c8cad007e168c0ee8ccb03ee1a146968ddb188600cc07384530a3e01b40ac86e28003128403c8cad021202bc69b8d3507ea015c0088cdd011200fc00c84a3192e012424d908f08ca072466581f700a203bc69682f905fa34ac67f851f0002090400b405183ee01e465681091a6a004466e80af1a6e01443858e7d0e2e01dc0d383090aa234ec1048c3d09be34fc18883171a5a0be4695405183ee01e46568d35007e147c9a7403d9a7a1a0c33a814a8027006418480d909a634fc18e831700b634ca008c5ab015e34dc69d8011098212e469a885f1a71004669d80110026040c69c4013802634fc008806f030d00460098d3f002234cc0f980af1a6e022403c8cad007a310c01980e519b60144374830f062a1cb46968069192e16cc17c8f271a7100f60098d3f002234cc69d821900f2006404880c5007a0c546438213033601ec0f040c59a76015c0bb8d34812303b40758090807b34ec0098d3f09be004469981f3015e34dc0448079195a006438087cf0eba1cac0348c97007a03140e481cb0156332c170820f01b20c947a88d2c818b07cc0578d3701121f3c395803f033e16cc048cd2d0cfa34e2034c1f300f232b401f81d1018a067c0a94013802234cc0f980af1a6e022403c8cad063a004c64b803701be0314034818700a3014404840699a7611240348c4308a603da034c013192e031403c8cad03a2037c0088d33063a07cc69d80af1a6e022442f8d3500ae114437d8d3d1d3e37940348fd2802734ec00c80130892040c69c84d11ded004e0088d33063a07cc0578d37011201e465680131886014401980e50123394c66d40139a7600642d98d3909a212cc23684f8802307840c381e10022) (q (ReplayFast.packedGroup 6 0x1dac9fa41a7a776072c76140af836a02ba0cfc1b1145e26bc63a80b90c85067632985d48337249c298892a83174a2c093893904be4fda0aec41102b9062615b9236830f15c42c492fa830719442bd82de8303123c68b900e82ff1f4c13593fc82fb141c850900b036a05f41fd92f111224c2a0bed01d053505de113849e818b0314303416b89ae366a0aac58302a9045e08b8c2282c7171459741618ae614520afc20d13350016337800482b711bc42e41598892260a0aac6550955054e1ba8d76829708fc65f4137821e28f2091cb87137e2ea4112849e823f0054765411da3220702087c53106b903ee0af80fa821334c49d641038c9a428a07bd2f500222e1207ac347058d03a667e89d881cf2e6c4958155167503966c38d4a81432c9c0508b2281c315ec53640dd84d6296a069c26d215102860508b10809318bc4a680490a02161a064c26b121103160088470816b0e1440340b1a53a2472056c72f0bdd02ae319922c814317dc916409ba3e6393c17f409394e22aec2fc884e80c304d442740499ac6253a01fc7d915b900f65888093164d006e2c186550dad006654683cb1535004600c8417081e0044283841100c2319c14d87f70156312c5a340198042004414d8019084a00fc04d801d003e013c02184130092006c01e91c30b5e0b641ff8e0f07820d6442b83c7037205a4058403d8036004450684b526b619e430180ad201206e405083a1251e0f1c1968c3f007902b62128327186218440b480ad01c1006e247801b141a12d416986028137004414d809b091e006c0628a0d05a6180c1c9409b807e026c015841f09e202d42e280ab00220a6c06440b5813600ac20f84f1007e00642128011053602d459780ab019312d43888780816b109405584f106be004414d84b50f0203d406480cb0d0e2d6411a82530c26204c800409b8022026c58389dd141a004414d8b468137009c3d6403f816a19fc01f84b50092004414d87810ce6186400c842500420374062809b0ace00ac34c869d18ea094c30b80ad01a60b5a056c0210159038616b8a59085a28f206ec0110cfe0a6c01f8781019628342d040d3a51e4fa205ac0110cfe0a6c01f8781019628342d0801105360f1c0628619016902b635386bd100e25543f8403f8ce600642128011091e122c01f80ab81c216ba01fc01d082618b42d783ff28ba383c34d869f0c2e4e748ea40198042004414d80ab0c321a04339867f015a007400f804f0826012431684b50eb616bc1ff945d1c1e0d640dc803f0742152c65980190676343a056c0d3018a16bc069929713ba0d7c06280ab015a19fc340861900220a6c2b387810d32032c07280dd078e02d206ec02b18ea344412680dc81cb118413940dd86fe33ba069c0ab00220384506867f05364bfc3c040ad8cfe004414d86db1bbe12d424788130b5d02ae008829b015a1b6c6ed84b5091e02ac2d740ad802202b4055c29b1026034c05580dd01c3123c243848b07fe526c63240dd941a182a056c01105364a5c06280ad1a2246cc0dd80d313ba00ac1af824b04ae107c63a84f1065a0f9416e838d0aca12d43c08ee92209034e20991e0818b123c00d88b1141a0b5433c809b019900f601e8a30816b008405885b10ca600848fc40b1a51e32cc00c92e5007902b6008829b04ea02b434e86a123c213c42098833064209742d784b522da30c467740ada01e4f9a01fc1b91432297c4fc8a070c9e00fa050c1b90742152c68a8ac116a901fe2a58d1c8037123c153816d0c8a206c0dd8669019a180c512401997960dcc9684011802202c403f80190152029c00d8fc51a2d006600880b1015a0bf4053801b037a1a0419a807f09b6137c27684b701ae03140548fc5141a028411b87370b0a153425080b50bf60a5c1de83c701b6034ca1384490822037400c882505ad00666a08019104603b427487b10f42120422d88fc81bb005467682d70c3e008407240d3877a0f1c2c280d3082200848f180dd002a33b416b80e101cb49c451840e18cb2048a06ec02101ba048c151882505ae50fc6a08dd30c621d2a06ec021104a4b4452f40db871a0f5a069c169077a0f1c06d80d31292209416b865914bd036e1de83c70246209416b86950cb220c44f183131795034e4128a3c816b0f9405a8c7a815b004406b80c50162029c50682ff015a0f941588c7a815b004405880a7003602a403f8fc5018a13b426f868705fe02840de8a0d046e17ec14b83bd04f20ac431682510fce104405680bc818b004405880a7003606f4165802d016b102c20791e0803715b435093d910650046243807f0ac6123c00d867b068e311c3408215189644441e08783074247cc0dc913b0002004416b401b8036122c03f8563016a384c63f40b5860e0bfc05382cb0059006e03f848b090e009c00d949b18ed01fe39b85af252e46dc506856b0ace400c34c869d0d42143405880a7014231ec0169119279202d433d8c470d0a3a5c2708255048e0c34231807e816b46dc2b585670a1a02c40538c7b27920f1c050911920061a8434c8a0d0e6e0bfc8f180b5048a031406986870cae19ac279825f00420b5c06d920d01761eec0cc40db981a16e43258f6281a719cc23084e0818b34c41d090ed033602f205ad00309e24782058ca0d096a4d6c1638602815f283c1e140978046435a049c5c32459) (ReplayFast.packedGroup 6 0x97c4f7869f031d06963b1810510124b140d285311191069608293fb0ca200549cf889e81a71ddc0dc80d3034a08344628215114a1cdc082820d01a623140078015034a20443c788d5110e1efc3b18105010a022410b825f06ca25cc34986bf0ab5083606981a510221e3c3df87230372041404280890106021c7f3820f0436084c10682110be20b3c007884d002a02a486286811935084e12f81b90e6e084c3b187d3020a0d940078691002a175a10dc089010a1efc7f387770e4606e404188cb110a46c42f888a3045a2112107c089010a1efc7f387770372041410780b3119608b445191b11109083e1078217837204140db8211067a003a107c1b9020a0224041848f0e6e084c107800f0152231c92780151945084e3bb81b7010a021c10941a58e9a06dc04181a510de430c42d41a58e9a06dc0418087034a13ac8618854834b21ac4338089010a1efc7f388730eee1c8c0dc8083236217c443481a51079084e80f887a81a704140698105002a1ea4109865110221e3c3bb81b9036e02140418087203e229410b91f90b062124116839910de049c1798886842f1944404939f11a908568d888868427022404186512041083e3bb8723010a020c8d8820e84231efc3bb80850112083410991b10421084e3df8777114a46c410642119fce22aa106c08501120832107c5f1108108364438fe7111906e60118104836f041429888b282df1dd476c41059176041442880851fda1c843de81b702de23aa0dbc10510a222ec7f687211d4e06e4456801111a21c9c2be865110390416449810511d6083c3e3877d036e46c445641b7842223d408288eb0ae2083443c820f0f8a20740db88a10106021c1ac8589059e4eb42cf8651193202a44684211820a23ac2b8820f0f8a192c40e420f810a05be77088e4820b083443c816f115a08b447a81050f121fac7f74105836e22840b788ad22820f1c1068879020a22ec44983991c6a049c41d8143028200844b18585234105be45d8893041a21e40428087236205bc9108777024e097c3c48863041d0836449820d11d622ec04280890106021c43090070676099c176420d810a021c449820d115a48841338860841b22ec17081b711420a6c8a088d1078e19542bd92e510c106de44981b710f20844456820d004215ec2b888d10a8223aa106c089010e08348eb88f4841b084445688bb045a0834475421191760214043873f041f23442bd86511fe906de0418087036e1d9c3a884ea841b0f340428089200e3b249cd42099ace33941f48d5a83ff079c8c1820906dd07ee64485e72276323a0dcd1b1112506de86d886082df1de48d841058022194446840b98372003c02980b90122034c029876d038a04142a28a8f00120f34552861b104904162c281c50a8a236c28e40b9a4ce3df42ed8065086631fc0ab4065859e22e403280b90c8903de34e850b0a0e14240ef8dbd036e00b2029c53101ee003c0dc81c501222a5402982290a9224ba07bc00f0372071404880d301ee14c40fd40f781ee14c408280d302de07140dc809100122afc102861b079a3d34412416f8af619440e280d3001e06e411480090a9205bc178410581a606e400781c5012214c40828a8704523412082c53101a6003c0dc81c5012204140fdca7d04521524491410581ee19440dc862f01221ab42bd83850d82262c767876f0efa18941a140f7838a034c00781b9012214c455682290a9224ea069cd4f01a6194401082f10209034e007835a812307fc0fd820d01a600541ee811f100e20143f58db701ee083c2b88af50122141c916835500122bda107cda701a503de06983dd002a0834353865314923b3a069c20d01ee003c069820f0af62de2107c1ff041a003c0698a370a0e07ec524826d1d7e1d847ff8ce10a92247a069c20d01ee194c107821101a62b42108c653102e083435381ff117e33841e98ce715e9083e59688bf15bd083607b8653041a005410782110a622b2c59a42118ca61fc441487892845083e0ff81fb041a0054007861b041e408c0048834841f083400a800f03fe07ec0a1857b25121524490420d8d4e1af44028db7100e1fac3298ecf1a1607ec07b81ff0af615c400481cb15c22b9c57480910a0e198c91641fb81ee1a9c0fd8653038a00541ee811f1d9e20146db897d12f6072e2d2912a81ef1a9c32981cb038a00541ee80f71d9d072e0ff82e1026608140e580150c3608340ff8009001e20d445f863a841b072c30d81ff001214c458f41cb8ca607fc0e591f8840b141c3e881b500ce2274633416581ae05920ffc0bb00420f7445f810483f707240e280150ca6342c0fd8269002a15f44258a0283f707240e280150ca615f434441f781623b0c0cd41ef938e08945d941ed937e2d4c1c18ba883d7186496841e598ea0e5c1e041e19dde0c1a0efc02b0b920b3432187350c8d00ce0198a3083a3088453d41cf851a04ca0aec5b90c3e0802021c0431989025e127824d115e384a01ac021005d008e0118a2d0c961c62011c5310a8a0d742088097004600d204bc1cf0a8a14c418f835d0042141c8118411081a057466f80b3186e111c3528096839f00840e5c5490af615c42a2853106ba10445f683891275071e717821903d6022c86541c38ca20e1478a87890d8a07061f8902b1c5d06ce1a79327079a448415083708353))))) (q (q (q (ReplayFast.packedGroup 6 0x4b65d48123155204dc13389bf06762624a0c8bcf00222e1a091cb0902462f3c09681ed041319445c38209215107b62bd8bce825b08340918be5175207b40da89fd025a1fcc4bc412d8b0a048c5e7864d0fe220a48e38b5306b204b20f6cbe502462f3c32689bf0b061b5c3dc831b17a61fdc2c2812d06b207b2106c123179e194406782d7045a26fc2c187fd0fae034c09b419b96122e1c44c8ba882472ea40088b8706ba048c44c8b08825b00445e7819b1fe60efc4328be5034226fc3268ba9044a2c24096878d25522f4a0cdc3c7041a019c0cd420d8b32141c8f0420984d604da082c0ef020907ee1af88a683ef4ddc3f841f5a54e45d20d5c35b035501fe13a807e83a30f2c2c741b98a8a043a0dbcadd0506281a0d2c011018a16bc2428c4b0b35054e0a9825c833b0d249f8419b975226fc1ae82251e21063e0c7853105ad063e0cd82d7023e20443c788070ec62efc58f818f14aa4d8c13591230ca2192c1b28b9917de304c1a68011059e27bc2cb9009235623da0a2d261238e132c1e6834f0f1e1dac36f83eb07da4b1470a80eb03ea05120cdc0b905ad063e58f8abf05ae194c0c740bf84da02fa0cbc0110311063e9b18a54831309d4059417984462b8a071c1b311c6148424840038006038a00bc003002d0546001815082eb000c1574167800639920a4c0030b2105160019142827f000c8b0412b80061be208dc0030da1046600187028227000c369410580063a72065c175032e006a064d0b3293502fe32982c0816f1ad40ce40b1a4722f1a043c091156d01ee29e8b9080f301ec3ba88628093189c3af404183c2010201cc2cf1036404a00dc9310162006c4a680bf129e021c3258039009215c4360878f0ed63244492889903360d640648104807302c405f8049007210442a34039816202fc4a7864b0036253447f85770d821e3c03c81d107e20c3c02484a10e52250c09587fb248e09ac01c4087817e253c48a80b1010e04cc05b819a810f02fc4a789150c9e006c4a685710d821e3c04340bf8196066c00d80bf16ce24f405881132496033c15c89150caa1b043a982911211044e05f893d05ae194400d80bf127a25349cf87d501623564069c61f2529032e00d80bf16ce24f40588651019242a205fc0bf0336006c4a683cb019623fc0d18577266e252a065c0bf03360f2c058801b129a19dc48a89950ca615c485440bf8036253406580bf059e24544ca865301a60d64082c01b129a02c42b890b122a61b0440e81270ed61f14590928681a7249435983cd19cd02fe0658597122a006c32980d30226190c08283c7079a0f041de8925035a02fa089c94d0d3e105c1e18943034242c470841058036253432b818681a7032c2cb891524960b5c5178c75078e062448440cb8196250c00d894d11fe15dc05880d3122a265432982c10d821dac96384110fea2492069c0cf073e0b5c1e38079223e1d22065c8ff0036253405884ff026a307c24689150f120b3c06782d70b7220b44928359235640244f79191055902de1d189088113049c03d408783a23b6c484401b810e066c008893d0162194400d8915011223fc2c186d715f209ac6284089802202c411680488037021c0cd8011127a02c4136808906ca0dac1a68127262e02c4136865111fe2be400d4089802224f4328920a810f242405883cb06a22a0448a8087127a19dc47f830b10620a3c4a540878ca202c41e58351150224542bd83cb0b1e02c2042cff3059e0f1c189829e8107437c0814079926207441f64049927a253c0248079128501264a7864b127a15ec360876b127a15ec4a7894b0092141c81187f3122e049c08a8149036a07da03cc0c904f9002e5c3936b1751001e58891bd1319000e0828003100e047c0034003800e000c08f8104800f02e4082400380060414298888a8007000c3bb91b101a61efc3b180850112001c1b581271152157481188aa800f1ddc8d8800304d62162001c003031e1ea43a680890106021c275886b0ca212a2001c18f04ea034c20b80d3081e1d8c0698105034a063c3e9808301961a44005820d002a001c00183630bad001e0dc807905aa30a40428089000e12c465383631991002e0dc807905aa00b41a7800b016e02140448127027e0454089836b0232394436d8b030962331c46e8c25199e05e40b3411983720b540168115028a02140418377191a18f431f83a51926367408c88e1070207ea03cc691023606dc25885ed022a00b403c820c836f06e40428089010e33343238115135d046e08d84b10112021c68683631961046e0418087192a0d8c0014079820a00540dc80270d1e172416e86f304fe238432b807881970414069880d0fc206e4065869d0a1630a437982d50d1e195c13f820d002a0b7447086a918d1032e069876307de0d9a003c1b905aa00b425882091e4e104408290f7077206c408d916b0db645b410680cb002a0ce422080070d2e1dca003c1b9036e022432088130ce6001c67c4209836e02140448cd121ee0ee40d8916d041108360078104834b103c20b8c66831f06dc408878f0ec606e4167818f145e226c0dc8737036e0b3c12f836b06ca049c1a690131fe631041e383ed043240dc08e418f83721d8c08288051b6e063c11680b304be013c1b2834d20263fcc0de83c7184e195c529418f836e20443c781b9034a) (ReplayFast.packedGroup 6 0x2bcc4d881c5023e201c3b187b703b6104420e917483b72f0c0e2811f100e1d8c3e98af300a62eb4059865104be0aca0b8caf31786076c0b8809101722a5408f88070ec607dc5e081df0c2a3afc0938b7d059e06cc4bf830283ef2f0c05c811f100e1f4c00a81f718a5014e00a805283ef077c57941db82e214b40ed81b883bf09ac51541db9362104405981c504be047c40387631b5a2bca0d4d3ad059e042461c8a008317408c0ef41519db20b8c90d40fb8366200205bc1e726e60c0a056c2cf077a2d6485983311949021e0d9815680bb097c95740298052017405c4085815203d41ac935b123243140f081ad07b644ba02ec02900ba005403dc6a721ad017603d805d0052021c014852b042101ee02e8029015a01ec0428091016e076c2d683c71e9a23ea05bc029015a024408f8807002a0e143f88aaf058a0f1c2d64085826602b203dc05d005201ec54b83dd15e901ee01480ad00120174353807b10e22a24562815114dd01ee048802880bb02b402e8029001201ec04280dd016e2f1206ec0a9025a432409184110016181440581e10c5a03ec33e8248816f02b45ce8899245902162088137082e103c107407b8052047c03d808501ba201c1c28bf6810b01ec014811f100a36dc1528b8d051e2fb203dc029175e194451b81cc80bb00a402e80ad010a0084014811f100e1edc3b187d3002a02dc03d8137245a062c60340b7810a00a408f88070352037405b8bf683532e346da8b9081bb077c01480150d4e0b3c1c593ac810b03740568029023e201c3bb8763002a3afc761825f024e24e40d4808503ed06a601480ad035219445d741a9823e201c3bb8763002a021206ec029023e20146db88070eee1f4c00a80ad15ea48b41e583b1055645a4587407b80f600a205bcdb5180d00a659380dd005101363288f630352315a014c04d00522fe43288b27016e409c5b840b7964e00a45fc8651009a42a45cf80b7183616ec026802917f219447b140b7816e01340148bf90ca20b3c0ef93ad102a38245e340b7809a2c9c0148bf90ca23584564404d8ef600a60148b9f178e0f2c056804d159219dc593404d964e00a45cf8bc707964d0c52d4029815a00a409b8ac90ca62c9c136804d00422caa026c0ad005204dc5648b27081e105c636814d0b92492c32182d70cae304405b8411001500a6056820d026600a4107804f009a24e2107c0a918ce083c0d2935b03c100a609980a901ea00ac014801f087e13b430181ad19e607a4637840f24d9083e636841e841b04cc278924f0816031206cc3591a620ef41df82d3035a036203cc079076507b6408878f100e1ddc3e18ed9286e486a086c61905bd02c60f6810c815b02b436a8bc6815b083c4ef82131836192c93d87a701620c3c19a820d173e35bc4ef864b24f60f1c59392cd0f961b043b587290b76089447382e1015a0ae47fd91d720520f4436286ef0b6a06843c685ef026204ba109c20f041a2e7c1098ac913be08545b883ab182108561ac85b71821084e10787a713be194c9a480b0841f0834011820f038a047c4028db7042602444ba93ad205e274a109c11f10221e3c71683c7275a14c4108c0911579083e2988b96841b08344c38b27044a071400a873a841b083475f876b1022083c08f81c4841f083475f87630f121b644ef420d841a277c112849f182108360e28739097e047a056c3bd07820d340d080ad06c9082611284571c5d07c62398391087210820c4c023031202cc1ac93ad20260f6c08e41db8ca2194c557405f8b92009c16a835f03f6017c457417384d633ba0a2c0911d8d04fe1e58f148107020c26141118c3202fa033c50700cd02ae1e585890d82373c67381870efa11d43468657075a3f3c0554079824e01e2071c58901c504363f886c110520512071c4ff1bf5005e13586af09220a0c1a783cd002e238c69780e303b60bdc330865f02e6044409f4017879a0d3c35785b920ee38a4414882b106209c413285d10ec61ffc3b887df0f1e17a4857810d20360fb41fb81730a4607c400b41ed8d821dac3f888290ede1abc2dc916524c242bc1e6901b238e3c54973810d0cc2197c0b98521027d06ce04e80a3275a0d646989013104206c44d740858e760864042405b8d4e047c4028db7100e1d8c00a8ebf2256388c02d815104ca15fa095c30f01de04aa0bac48f0aaa19e49274137859e165a096c34710a5048e0a18a1e821f1a9c0a8408587960a02005c10f001501862c08060801704b45d4812306b2002c5f088c10ae204dc4df8225036616240428be50c961bbc93d86c1103a205c71781a107a21e3c3e286c7200e0fc423c8174810b033c5b1808483672aa40058be10ae229b4584413780162f842b8812d1612048c1ac813715521624329826d103a42f43e286930d1a36ec0cdd01119cd04de58481230336033c16781690b2e04dc0c18bce8337002c5f08571025a2ea4584812317ca192c2c4881d0f8a066c23a8bf111e602a41e380f50cda24620cdc00b17c236ac1ae412d96122d4c0058be1175204dc2c481b282472c240058be10ae2048c1048bce8247048c554800b025a066c4df412d96122e1c5f0835d020e0b4466b412397522c245c382db268604da005cb09024604b40058011036a04cc3e881fb08322274636400b82462aa41368b871d7e1d8c3c4800b026d)) (q (ReplayFast.packedGroup 6 0x16d41f883d10cae138c0a48335021a1a1a08fd20d12e208f4162922f042e089455892cd0f123b6c08f42c5842e08f40998215079608f49169343023d078e41486ca801300240f141b7801206da161c0091a4d0afe0048d0680ff002403f41f5801207d2003c009000d0af6004911c81970024065403f801200fa00dc009003500ce004803283df00240f740a180120282074c00901d1039e00480e6807b002401e40938012024a00cc009003101f6004807c857700242a540ff801203fa14cc00905310ade0048904856b002451942b38012210a157c0091a990ab60048d288557002437842a9801213f2153c00911a50a960049278854700241b942a180124a3a14fc0090efd0a6e004943e852f00248fd429380122502148c009265109660048258851b00243bd428b80121e9a144c00923490a1e00488768507002445b42818012301213fc00916d909ce0048b9a84cf0024591426180122e0212ec00917d5095e0048b5c84ab0024559425380122c42128c00917e5093e0048bfe849b00245d9424980122332123c009138d091600489768487002457d424180122baa11fc00915b908f60048bca846b00245ba4233801223c2115c009182d088e0048628844300245a4421b80122a6a10bc009159d08560048ba2841b00245c7420580122a320f6c009167507360048b948397002453f41c5801226da0dcc0091355065e0048a2283130024523418180122b0a0bfc00914b105f60048a7082f300244c6416d8012281a0b1c0091431051600489d882830024528413b8012236208fc00914bd035e8338028817b141c01440b9859219a465240b3988e083202dc411103101068738de10081008e16689c902c5002605c811f100e0e140044015a0960ce2004c015001214c45d64015802a002476588051b6e008c317805b01ae3b2c2fa835103da390a02dc05b0012254a02dc023002a002405e805b01724eb41e383e10cae202c0599235005102ce1ac82050072013c0594015802a02e205ec0b90a7a02f206ec22d0051035e1478b0c817b002408f8807002a0e14585817f147d02d62218df12375024606782cf021206a45178d5d001f122433384ed09c100260dc800f002a047c403800927fe097c02d8413081631ac0bf87d32396024420888110f1e008405e895f22ea12fc05a40bd84be20443c788070f6e1d8c246928b12b225941b181ed13de255a05ad175143a27bc52740918012003c08f88070fa6005402d80911272097c9fe409180b60024007811f100e1ddc3b18089016a1fac093813b0282185412f8adb0572231c05484f126b64e9421f8475101624047f48090816b104405e409184d62882004c009028a003c02d8091091e004406e91bb016a105c21540b58bf620cc80a900f072a06047e38e3d0d2e035c1eb839c8123003c0a2805b023e20146db8091078e4eb405a800b082210aa06ec2cd02d9002602d8145001e005404883c7275a002429e917507622b8a004c05b001203720b8cee100510516007811f100e1f4c91680152395043e06685d2816b02d4680853515c902d629a80528123047c4028db7002a264c72292350cae05e203dc567005101c68c1802880b701ec0be807b038a047c40387b70ec6024403880210fe2192c02d80b512d6107453140b580f607140488071023e201c01087f10c96016c408878f016a299436c8968816b01ec0e2811f100e1d8c04883511d7e17d424681ed12d901ee03881710ec602e400a811f016a024403d810f0c9627fc0a28a8a821f043c38c407b80f62a62087c091001202d405c811f100a36dc00a817100e2043c5318a6513fe072a087c18900e2192c26a832f10ea043c54541898fa6472c6e240b5832e02440b88071016a0e1454140b5832e02d431780b9023e20146db8171031235d40e5c1cb0fe1065e05c8197082201c4048862f0a7a016a0cbc09100e2065c2988a86832f362431780b9023e05c43b183511d7e17d40f6843a83131d8c0a2c3511d7e448c0f640b58172024408f80b5152101c6048819700e200842bd85710afa00a4102821512dd01c603880b90122073410b814500521944008890d0a662ab20a2c54d028a151400584110311085e0e68217005202e40cb8359023e005404880710a9224342c4923514960f1c2d6890e842f01c414d8549121907360e680b8832f02e408f8807012201c40cb90490a92244a0cbc1330122065c38d4215882218e2038c53d00e20244900407180e205f613a80b3082206e2038c17d0a7a02e40488021002a047c1ac91f915ae0a6c0148071156905f60a180b9026605f42cc92cb042a103c2d683d9082e31b40a680270516295c244809f143d085605c811f101200a41ac80911f521afc32880711559084e1038c49130905e63c5802880b745d400a8a6b10da016c0bc41e3a7f22632034c30300d2078a108c411041f14bc005420d85fe0b2444741f786b208b480981b3005206844008e410f121e1c3df8db719d636ea0efc5710b12339c40b868b0f7a36ea0b7c16f26e9076e261917480a7014c0dc8bc280a72f0c0298171900e047c05c4053978605c449781db03be10440298af30fa60afc8e58a9504522f020efc1db1786014c57991750d4e342c7658a95100e1d8c3bb8db5175a435c5e08089026e2df2044cebf1d86097c04441db9786) (q (ReplayFast.packedGroup 6 0x192c1dc8329057200bc0188289021a0f1c7fd90190cae1a1c27b86dd13fa00a4157847903de3c52018c02f059e04342dd864b05960ca415c8013007a019c010803107b6361c02886868063026c1d08d47006a05b2017c2cf0596004c0178031007b0bec13c804b00d100c6017862b2126063c167810d0c960b2c1dc832900ce008401883db02420e8400081b7006a09ac6278469117900d60b180b128fd00c618380a30c320344086402f8c56063c30c82cf05720f1c144810d0c9600cc017893304d624fa009c207002624dc1038013069200c419a83c721fe00d41ac82cf019a202c80980870c8a06c463f4035821a019c32580211ba607d2018c2310027081c009806d0026081c01880db0c323d9480290c505fe205412f880b054e019c01a40318026081c1a2867f200a0f7c4c890c505fe077412f88150562100c4059293031e0a9c033935d007a0084050401380260e9c009804306060ee4018819303d1010e02183d9002600c4103809d0366077405180a9047204340338fab032a0b2c03780b901861864068c67301a216145a182a48173008400581eb02b101be6c3841880870e840094031840e32d411b86010202010a009c2070062004c036ccb507c5004e05c8013040e00c49b683e3261e019c036806f0452499a05cc031040e0f8c80290c51969004e018801300db081c1f1900500da32d2009c021040e004c01883df01b618649b683e3200a4c3c3ac8cb505fe097c90a810d00de049405c40db9eca1a1a018c013040e00c465a82370c02010e07982130606200412f82b90085030e50b81f0808704342dd864b0086449c7fd86192099010e1518009004100c60958013040e010c061823922f603cc4008303076a019c03a8813021a07242d78aff0052106422482a51af235f462d8c9f08f611e401880fc818731bc85980fb0026081c1178c6f21660d6403a810d00ce030c06d91b700520a946bc84790355036e2c28c390d0e186420c80d181ca300c0c740c381860092021c013040e44fc63790b306b2010c03ac137034a493a021c20701f244fc63790b30322004c02191e100ea034406d862b031e19cc1dd81dd1f563ecc8498001117a05cc05d40db8d0e1fa41fe86571872033433582b101b6402c6a3829881a311a40c2404380ce062c0214013840e040411b801301a204ae19480f505fe01b40ee8fb281a3081c080823700260d146c386031906106403382cf0c89004e009820704320f8c802832d05fe097c33f8c3f28fe05b49ca81968027081c0808237068a0f8c8028759065a431417f8eb11bca10c42338013031d028616090a90c3e065a024c04903110026086864b00ce01ac14487fd0fae02242dd8009001614bc05040898b0a1fdc1524009821a192c033806b05121ff43f787d70d821ca42dd8009082a0222004c10d2046049c3f9906b0342273c00440a785121fc4414881d0f9a1b043c7824903de093412885fd1d82162c1f8865b07a214bc09585b481430a241288053028a08248b44089821a0a243f88829103a1f1401482a5014202241288053028a040c8e3927b057209fc1e391ab03c90226014810d103a1f1436b85010bee4cc410a825680d70434325806700220a2c3fe87ef0fae1b042cc85af00d6029c008828b0822002c20785a320d64b44633825f0c32189c044916d028e0c4ca3f40898b76192c343863705fd01ae9ad806a80cf019c0548089002216642d7935b03c21812044c067021a022403cc4110016043403c852f04e501e6054807904ce0f2c0fe849f051e0cd410c88290eee02da03cc35100f2097c6cb40898b76192c121826100a61ac42c580d1052e022441486f5031e071c75f825b1d85071e05487611c364ecc7d484fb0052105c20781ff097a1632044c7630eee0222068cec1243220ac15c87331169019e086864b00ce034402e81c704420984029857b0735071e02e81c704ce085c13941c780ba08f408fc11f03da0a3c1c28828823f15ec058405d852e094c126820d04a2095c2c5932703fa017490c40d180ce0434325811f038e094c12882570b160f341a780b10c6a03441468219003606d471541c7823e019c086864b0af6071c13380b104fd071e0e383890a66006a0e3c10d00520a94799411f80ce1fe408685bb049a090c11080530af60d3c08f8029055e131208fc1b50fe5019e08685bb0c96047c033822b021a192c2dd811f038e08f411a86b10c320434325857b0b16060c07f8e9a8457043432585bb023e08ac0e38233047b090412986b10af6162c9c84233821a192c2dd811f0456071c1198235841a0f2c147850f093d08ce2bd810d0c9616ec08f822b038e074440e82bd0f8a1b842fb8657038600a411383890035071e2dd864b0506093412182610d6215ec2c586e121320d448548e9b0cba196c093803b1b9609941ea81c70a0a140c27381668457043432585bb023e019e1ac806700520a3410ac8171b6e1ef476080811dc1047e086825104ce014c2bd87fd102e1fbc3de81d104e60d640338029054a0a4c08187250ab10436906810d12e2093a086c11f047a1944916810d042a085e1e581718af6163a086c10d245e08f411586b10ca20ad42bd8e9b102e02c41e387bd046a44448a081a102e10436328823d0b061fc43e58c570f1e08ac08f82e104660ad4112927b0dc2) (ReplayFast.packedGroup 6 0x460128657006a004400093a6806b009432b8243048200d40378029008600f42bd855504a5010e121824124120f2c03480431d3501be1e580690ae2339c345806e806b090401a80690fe220a412183cb1d82099a012c025005215c41218069030e205c1e383cd07961b1c11f8407048100960348081021a48240128253008605d401e92fc804b15ec040810d2412090c03483850049020612180690c5e004412083cb006a48246dc403585c200f401a8020804b00946dc4075847a099a037c0ab271501a6034865302f901a6121806d008601a41c1823f00de00049d6406f80d20894120849f04cd01b6325810c80d3192c086824302f2194c328817d04a604b409b80a902ea09048648029008601a49148123003605dc133406981521afc27f91cd00c631bc92c40638aae1f1c3e2877d105e1bf2021c58b04cd00d6033817c804b20a40314011821a192c2dd8069007a1ff43f7802505720044014810304a601ac05d401180d200f408680250572053c32b864b0ffa1f5c0bc82430022010c11291cb0c32070a012c64b007a207439387f1105205e4121800107820ef40d08359047e1acc1e691c70b0a009467380292006004401a825f253e17ba034c2430002002491480690ed200a403683c1077a06841ac8f3d047d01b600080690ed200a412180092452073c08685bb0572233c036823f0d660f3407190f5069a0684897406d800201a43b4802904860024914810d0b76444404281a10106094a034c001039e04342dd864b08ea03142d78409080216148e492d7077e0f04888818f0d36233c11f91f70d662e9a032c5fd04cd018e1e383cb24c209049d6823e80bf15d466040558f1a020493d4051807a0004360876b0e5238948a9812906a61a441a6825f077e0ef47f9867103420ae4086828303a6075c3ed9019043a037c046865b0cba11dc0b3404384a6091c0218257049a0eac12840479db60622021c359008e00f436b804315f1011e153829f00023fca021c26b031100f6144828b00220a2401086bf05560adc15984110016189c01cc26b050900be12282250435005e925818e8027094c136825480030004009806b002600041e382a70012022403392ab216a014a000c02f0026000400b924b031e00f41ed8359078606842dc80391002055c1a48c472122097c0d48c9d019a171c3228d5108ea124c014828d054a15646a187c10c32466201cc02f0026000400b803d06b20f0c1ec83db078e06cc6c180f105fa011c02181bd00722fd44ae824b00c619cc61f80328087004c0178001002e00f40d98d8307b20f6c47b403d805e004c000801721662d7c064803d008608b4880806480874adc6c1403d802642cc0178001002e03d40ab8b590d3e0edc3239183092d005e925818f00221044005803d04be16e430e81370516449a000c0130002104401e813700be4142000c3c700020d64328824d04a2162c2db81f7048d0006017924b031e0e8414e800100aa06dc328824d0312005c12b4013805e0f1c021801300a2492c0c780690ca20934124825d04a6062403a8017010e095a034c02f00a2492c0c7801305fe0cd40218021078e01b4037822d00d101be01080330c3e230a034c02f00a2492c0c780130b720bfc1a383c7010e01a45ac405180860a9c017801305fe0c14045834706920cd4037805116b2032435083b70b5e15ba028cd3100a205ac057406f821a16ec02182a7005e004c17f830501160d1c19a83c700d22d6402882a900520084152802f078e010c08685bb00d20f0c0d085570f8a20bc00982ff068e2d642cc8d19060a01bc051867b0d02354c1bc837d0c1e1a52034c34d06b201a2027c4e50015004e021802f078e004c925818f0b72013c328824d04ba094c3578075045a00a40718589069a07dc0564075849a07bc2678246809f492c0c7825f0b7200847b14013878e010c12f810d054e00d400981b51c2608ec13c40138026057c027406d9ba60932009c3c70086097c08682a7006a00bc00983c300da028c53a406f86c2203a01ac021006a09f4025406d86be09e2034c029054a09643fc8dfa809f00a402182a7004200bc1e181a1054a096441b4043802200bc009804319e643140af868500e9010e021801123220ac404b804f0059010e021810d0b76192c0088029004200bc1e382ff060a0cd4045804b09fe0144034834d1ba6372c359822080d30d1c5ac405180420f1c1ac83c30d82374c0d08729038a0a6c0eb4043805e010c0ce84a707b6043c0844043805e28bc00980430d421a6c34f835906c2045c321882116be01641988fad00930e8406540438022310408e83c2807b067404884a6805f00f401782f9059e0ed40d2935a807b00bc17c83b90026079c16782a7005e0cd41e382890fe2374c41480319d82014a017c2cf021a0ee415c8051054e16ec0188029005e0a240a791d7213e195c23a86190d0e28349ae402f80a200bc0214031859e0144153802f0016043416582b900260f1c2a6828d00d2043415c803d060e022c018804904a501a62a6828d284200d2028c02f00160b3c1dc8013078e33cc086806b0c9614ec025d17524f64ac2021c2cf00ce106201ac1ef1e2a0932018c5bb0c9611e42118102805f0b3c08683b90572004c32585bb005e13c4679801105163fec32b81eb0d0d00be167810d0b76)))) (q (q (ReplayFast.packedGroup 6 0xa043248052803f02f4068840d004e007a01ac1bf011500b611281b8803f022c97880288003002401a810d0002007c01e8011005a1a841df81a10332192c3608729006e0a048cd8052805b00d40168009003e00fc0cc40458a52051201fc01f007a043401b8053021a192c00f803d0d821ca400885bb0162089401f85850b5e02240d08333050100fe112801f007a00440008e2f007e04d402a82be807f089400f803d0d821ca43c7801105c204ec93b8359222201541f88f15077a0684098830f07a20ae40ea812f203100de32586c10f1e205c6db858b0bfa1bd432b818f03ea4784112862b038100260168035021a192c00f80bd002201ac00480a7038a0fbc028402d806e03e40164037805a000401f8359077a0ae400f803d006a043432580450342053c32e881d0f9a1b0439488170f7a128417081db00b24ac409d8049009617bc11283d1006e45fc6f44059803e00f401a810d0c9601140d088170f7a130a016c001007e0d641de82b9008a068401a810d0c96007c01e8059049a1b5c3dc8011001200b40b0825c80b3192c02f4049a5621e348ba403f808a068401a810d0c96007c01e8011009200fc36085890ed6476441b4049802200d408685bb0c9601ac06a800900a5011601a810d0002007c01e91110782004415c804500d60312022c01f007a00d4086864b0002444400883bf069a1b043b58367007f00f401f80b1053500d6000801f059e4eb445c93a71fe60f0433386a10d360d840228063006a080c105808101e228bc02c8048806b4e9c33380cd188e00d44004063859e24b2022c0cf031e00049d686af1fe60d849d38657003e004445c8063094e0112031c1270d360d34350825f088e0da403787610b1240d201ac2cf077a0d841e088b9018e02649e1806f18cd00b612e8135048d00ae92e810c804f04540df84992061007615d8df8802b15c42c48063075e003e34581e2801b003400f800f006a005404682bb0ca61b5c3ea85d90b1220dc0d0889c802b007c099801d001e023401380150d360d6463385c1249646ec33288cf080247da00ac01f001a194c099800f006a0074046802704f618242c482bb2376346c23a83a11b9e13ec00a401d831e003c01a801f02660034329808d103a1f14013801d01ae13fc35790bb09860d340cd4027804e00ac2e4802c803b003c01a800d003e04cc63685c714da003c01a800d003e023496a88290ca620743e2813300ca162432b864108ea36ac133400f811a162400780d709fe008400f8133001a194c00e8895237500760c7800f01ae0084006815d01ba05b2007c411011a007c0998609014a392c0078411003e04cc302801d0b9207ec16a81ad033e402464e809f01b3048c2a340a5803e04cc92582d50c0900d6010801f026615c401a407f84a6004c1b2402d805a0b544ae864709b2240a021c65304da004c8678266806b010c44e8043006a07ec4dc92ea801b007c03f800d01ea035a006c0a5003e01fc12a804f026603f406c82d50019036606c8359011a0ef41e183c70342077a03fc01f13ae03641ac813301f6105c207841118da053404b85c91392492c03f827502a503ee00f82c281b3029400f808d0b12086c0e585b30c69029600f8133011a162410d80fb053e03640e591c7105620bc3ef87cd1bd20864113801b014a1c7c4d787450cae19940c7834b13ad036600f813301f60a7c06c808d0b12040206cc4f509da0362080c01f04ea0aec04686091a4503ee00f8133011a15c407d835902fa1ff440b87d71b6e1ef408091bb0d76170423a86a309f6431a080c3590b1215c400f818f0e92034c1e383bf0342505c4f840fb803e03ec10d40fd803e0a7a07ac0f502f903ee0e580b102f903d600f829f011a15cc15d8b2a81bb194c04685731ac1035e00f92050282035c010815d031d035e00f9205011a04cc8dd802108ea1624329922904da1b0446b8dce811b010c00f813301ae0214046808b09be1f9206bc01f026600d40fd889d18ce00b46d980d6806b00d4037808a81ab15c428080d508f2161a06ac2570d724592062c5bb0c961b5c8eb847904ae1fb4128401f803e035408685bb018a010c1538001077e019c3508021011611d44e040d581ba031606280d5059e00041e040d5803e15c4062810d054e0004888801101aa11e412680b104ad03562dd89c0818b068400f80c50b12035415380671c22097206ac5890002033c45c93a7031e11d432b86af24ae401a062c6510ae20004062810d274e195c3638816818b19442b88dcd08f2401a046c0430119007e000839f039e03e405480f501aa06942d780c506c2472400f843f187633ca06ac0a901ea246425a80d5035a13c40f48cf318de09da07cc001073e01aa079c4bd11f103c6158890281cb00f43fe80e50f56129400940e5807a1ff459587ab04a605f40aa817881c709ac00882ba81bf063c30f947e81b7049c068c0bd0a31032e12980bf04a9032623a91bb031d030e441816c8173021c04640af889210ba056c4490445002e213800a815710a400540a3889a002a050c44f0015027622b800a8137114400540978c4e002a048c42d001500a62b48028811b15ac014408b8ada00a2044c56f0051021e2478028810b124c0144083835e00a2040c1bb005101be24a8028808706d401440358a1a00a2012c57d248d) (q (ReplayFast.packedGroup 6 0x18b46ca4023801e008420880a9025a432406c400f80160084208810d00ce003403d83cb06a216ec010899d050e06040228d970d6200cc24f92191bf609ac132827101d61414281811b0eae52ba005c05b0041000e010802708222064001800b001e008c44c8027801e000c006804100ba15ec0138041001e000c006805c804f01040138023000600340058651023e0e6c11040418006003c010842500ce03dc02086bb2376170433284bd0c1a4144315868108660c1a020c0210006003c033802700821e1400d804900160934a3f80df0305009e1288651004d01260bb8022804f008c001800b00a609442bd80268083008c007800b031e02440298251079619440b84023800600340208023004209cc0c780910822083432880650dc2177c9f4404180060034130802104e6003c005829707be07b40208143057a3b04993882904be0e1449c820c80830e94073814a8047000c006800b0092000c0068261001e0084020820d00f2000c006800b004201041068023165615c40024023801e000c0108411084a192c08680230c090106001800d0016194457c86510942019436b400f80060034005800f0ca609b4020826100ae2cac01082730122063c15e932703da01341068571017a1e7a026c57b0099015e010841101c20832020c00b001e09b475f87611b6e0d440108041001e015c005826d0ca60a1404b947e80af002c136865300421044023824d0af642a2023c0211d7e1d846db835100830f2c8fa8a81034205fc01dc6b10d9616142c98070801f000c006800b0392006410d8205001e0602019c37b02de16142c981a100e1003e1a880570042144c24f81fd051e48640bb821f01d620a43b18777070a3afc76193bb00fe00ec0858411027202ac38387c88017002c008817c8017000c006824104860f2c01082670ca6015c034823d0af615c424f81fd1d821044075821f066e20a404880ab001604643f5818f0f4a001423e80588007000c000800f007a004401981c5049a098432883510042014c712810701b500ce00180110002003c01e8033048e06e432881d08067000c008800f007a00cc01bc30b1062315c14782508067000c0088001001e00f410686510dae065c0718af880571b043be86d71c36069c78a40038066003c14f800304360f3c1e8803d0d821e3c10d817d002e00ac01783f0805705f41358255007a015c01590cb01ca13040c6402b80ae12ec0824017807a2caa001c00f053e00f400186d702f209b457c4003801e0a7c01e8003049a1b043c781ef008d000e019800f053e00f402b803703e61ff401590cd012a1f5c25d80ed07ea000c5b582b928f23a443f1804125a244e400b810c808312ec05180af015a177c37040378066003c14f803d011e015c360802b219a02543c7872909760fd40ea81d903f2042c01b826f04c6044c02083f128fd010618780ef00ed00de3fe87d7219a01cc1958f6320d603bc2de87428067003c018c037053e00f440b8db7006200f414f92e5006500de14f807c801f010401b800f054201bc03ec21b24f60912037c0370082003c150810d0b760084208803d0066025c1004069a5aa4792007c021082200f40378069001e063c048919502fd003e32991bb08ea021c2c492d5001e373a037c7d5007a0d04034c0210822083c0c04041808200dc0108411007a1094968810d00d2063c04893e90ca60602034c0210822492c33285471a4a0b54607829680830084208809a806f0084208809b00de01a4040801100421044212867f0ce61a040208037181e205415c8f8b24321ddc029898f028900de0108411007a063c9c5809100fa014c185858f044a20c432588390d9600dc086404180020f7c1d08d6901423154020815a810301bc01084110796014c0e28091031e0084029801128fe038c2ca8ebf021a1d843de93bf000901ee107827280d301a4037c00100420844139406b804202f4038808b0b0a021c0368e9a80d31094034818f002201ac0e2806f00220084a3f80e30b2a3aa408681a3000901be00082970d7601bca3f406b884a0004034818f002201ac14b86bb01fe01be2ca806e80d7109401e8069031e000403586bb0022163c325806f8d6e0432035c3df074235b2034c0010042104401e809100fa09cc133802100a60f2c2ee830b10621b0434a864b0b0a04342c4804a80cb15ec1064005800a0152031c03d041e03a486540618af6062202ac0bd010e345c025c08700950146107817e809702f403d40458b160602013c3cb0d8204fc3b5877d0601008605d81f5008a012c0138021102e3a9c3f8878906a242a402881512409014601080272152205c75387f10f120d44294815103010116022800d0559011602581f50042009c049804525624b34028404580c20112025c05500c600040254063804e07d401081d080ab00040fa80550399017e061825280b332dc08640558796009c010858e80a31e241128edb0281012e2948272809309ac0cb402b84d2057404a80c9005500fe0348e2728320ae46b2402980f600a404280830165009e01f80270ca2097201fc0270ca24a6a00ac1a3002900de0d085850b1202e2013c6530586009c00082ac804f000401b8053007e009c034403f913201a201bc0010a5245d4148849f051e07f410c822510520cd49588777015202da013c273028a) (ReplayFast.packedGroup 5 0x6a005c007000a002400180210ca20a9c14f82510002003c10680c1048e1e1400f4007800a000c01080bd000e194414f8251000208340058fff003f05dc00d400b800e1944001829f0002083400780150021001e005803d000e004400086c10ed6008405e80090006007400d8415003e0344093813d06d600d412f8b07059a2ae2005c021000e019c0088001000a000c0128065001615ec128400b879602f4358803300160cd412f82ff00520ae42c2926a804b008405e8fff0036001c000801d800a00742998022800f008405e80071ffe2444003800d004a009c002800300e9009e0068005000609b40238064804b008405e80071ffe006c00680050d821e3c1138005027e3b6c0cb4007800a00f43fe87d70d821e3c01080bd0012000c01883cd07a2001c143818104aa011401781cb0dc214cc71783f1003605240798929031d001e01e86c10e5229b40108005000605e400380db0049007681f80048013002404b8050801f001400183cb041900260018021001e0024006803d0196000c14f804f00c5003e0078003003a01941208a6d040900760078003053e0074007857b000a0f2c001829f0042094412980130015003e0018f7d0022009c015800f032d00ae0088005000600ac328818901c600fa015c1d10009009e00186bf00ca00e4030400b80163aa200ac03d000a000c01b8031048e19442c7400f80061c74106400b95f20684415803a800b014c2c58003049a15ec002800104c21944358824318ae3a6c3b58ebf04d603fa002c003049a086c002800d04c215ec62b876b2172090a002c003049a071401e821b0ca2014c3708657000a138c121826d06560cd40888686800b0714866821a8007008420888190016000c0028015048900160058003004e00840028589007a1044107800e802b000c013803d14d9003e0c08653017e089404e8e2e80170004007800b002a008e1e58272802b0844010400f80020014001800f00a607140608260801f000401080050822003c107801504e5003e00780010006009c0028589028a06e428086b106a20a3c6fd88290b96173c9ff400f8002000c0138005007a003c78a8023005a17fc0a24005800600840028009004e00f4208820f14da0602013c02108224b72002c02108224b74010841100f60084208800507962062002c003007a008401386b12716014c0a2800500da49ea013c02100d606849dd877d10621b04365864b0b0a012c0864023807a3c54015802c801f014c0e2810704c1000e010841125ba008c007800d0042000c02a866702c9000e0108411001e0034011817b016a000c30485890a8e3ffc34c829502d2))) (q (ReplayFast.packedGroup 2 0x10c85440098002002c004817d0576005a004c03d0016001436087530006358402f8178800300440008009007a002c00791e7002a09ca007c0010012002c002803d0ffa1f5c40b87bd1b6e001c011800f0b26465c6d585f70cae11d40868fcf031e034c07f40098002002c0038009004215c40338785003a) (q (ReplayFast.packedGroup 1 0x15d40098255041a011c129400b801e0004004800d001600148f385ff00323584120400f80020024006800b000e001400182510046060413982670aea) (ReplayFast.packedGroup 0 0x18005000e0004004800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36008 : (runProg 6 (evenMask 217) (s36008,get4 s36008 0) p36008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h69 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u114 := (R u50 Z2560 50)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R (R Z5077 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5753 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652⟩,⟨⟨(R Z192 u84 84),(R Z4267 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z924,(R Z5222 u96 96),Z924,Z924⟩,⟨Z1895,Z6896,Z1895,Z1895⟩,(R u128 (R u120 Z2922 120) 128)⟩,⟨⟨(R u71 Z369 71),(R (R Z4752 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1125 u118 118),(R (R Z5354 u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),Z7494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R u44 Z559 44),(R Z4941 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1376,(R (R Z5519 u96 96) u124 124),Z1376,Z1376⟩,⟨(R u62 Z2367 62),(R Z7766 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z771 48),(R Z5111 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R u98 Z1763 98) u114 114),Z6746,(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,Z2675⟩,⟨⟨Z289,(R Z4363 u124 124),Z289,Z289⟩,⟨Z971,(R Z5249 u107 107),Z971,Z971⟩,⟨Z1924,(R Z6999 u28 28),Z1924,Z1924⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z430 65),Z4802,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z7549,Z2202,Z2202⟩,Z3451⟩,⟨⟨Z599,(R Z4966 u96 96),Z599,Z599⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5579 u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7848,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R (R Z5139 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z6807,Z1814,Z1814⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4505 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5281 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z7254 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z477,Z4864,Z477,Z477⟩,⟨(R Z1205 u56 56),(R Z5433 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2256 44),Z7612,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3517⟩,⟨⟨(R Z647 u69 69),Z5002,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5621 u96 96) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4183 u84 84) u124 124),Z141,Z141⟩,⟨Z869,(R Z5193 u90 90),Z869,Z869⟩,⟨(R u98 Z1847 98),Z6867,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z337 7),(R Z4603 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R Z5329 u90 90),Z1076,Z1076⟩,⟨Z2024,Z7421,Z2024,Z2024⟩,Z3341⟩,⟨⟨Z522,(R (R Z4912 u84 84) u107 107),Z522,Z522⟩,⟨(R u121 Z1280 121),Z5465,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z7724,Z2334,Z2334⟩,Z3563⟩,⟨⟨Z689,(R Z5049 u124 124),Z689,Z689⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5685 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2620,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z5088 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R Z5766 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,Z5227,Z940,Z940⟩,⟨Z1900,Z6919,Z1900,Z1900⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4766 u84 84) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5361 u90 90) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z7500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨Z574,(R Z4947 u90 90),Z574,Z574⟩,⟨Z1381,Z5532,Z1381,Z1381⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7794,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u48 Z778 48),(R (R Z5117 u84 84) u96 96),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1770,Z6780,Z1770,Z1770⟩,(R Z2691 u56 56)⟩,⟨⟨Z293,(R Z4387 u107 107),Z293,Z293⟩,⟨Z977,(R Z5256 u124 124),Z977,Z977⟩,⟨(R Z1949 u34 34),(R Z7072 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u57 Z3020 57)⟩,⟨⟨Z446,Z4821,Z446,Z446⟩,⟨(R u71 Z1169 71),(R (R Z5410 u90 90) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z7566,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3458⟩,⟨⟨Z625,Z4974,Z625,Z625⟩,⟨Z1447,(R (R Z5596 u96 96) u124 124),Z1447,Z1447⟩,(R u48 (R u44 Z2459 44) 48),Z3672⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4083,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z827 1),(R (R Z5148 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6815,Z1818,Z1818⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4519 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,(R Z5290 u124 124),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z7314,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z487 u90 90),(R Z4872 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u120 Z1224 120),(R (R Z5441 u96 96) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z7625,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3524⟩,⟨⟨Z652,(R Z5012 u107 107),Z652,Z652⟩,⟨Z1554,(R (R Z5645 u96 96) u124 124),Z1554,Z1554⟩,(R u121 Z2551 121),Z3756⟩⟩,⟨⟨⟨Z161,Z4199,Z161,Z161⟩,⟨(R u50 Z877 50),(R Z5197 u90 90),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1854,Z6883,Z1854,Z1854⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z341 7),(R Z4642 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1083,(R Z5335 u90 90),Z1083,Z1083⟩,⟨(R Z2053 u56 56),(R Z7451 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3355⟩,⟨⟨(R Z541 u107 107),(R Z4921 u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5476 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7736 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5059 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,Z5713,Z1614,Z1614⟩,Z2634,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z5092 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1749 98),(R (R Z5794 u107 107) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2662⟩,⟨⟨Z268,(R (R Z4306 u90 90) u124 124),Z268,Z268⟩,⟨Z956,(R Z5236 u96 96),Z956,Z956⟩,⟨Z1908,Z6926,Z1908,Z1908⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z402 1),(R Z4775 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),(R (R Z5371 u90 90) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),Z7515,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3428⟩,⟨⟨Z583,(R Z4953 u96 96),Z583,Z583⟩,⟨Z1387,Z5543,Z1387,Z1387⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7822,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1788,Z6793,Z1788,Z1788⟩,Z2722⟩,⟨⟨(R u7 Z304 7),(R (R Z4434 u96 96) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z986,Z5264,Z986,Z986⟩,⟨(R u98 Z1957 98),Z7112,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z457,(R (R Z4836 u96 96) u124 124),Z457,Z457⟩,⟨(R u71 Z1175 71),Z5420,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z7586,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3500⟩,⟨⟨Z631,(R (R Z4982 u96 96) u107 107),Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5604 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u48 (R u44 Z2467 44) 48),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4115 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z5155 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1826 44),Z6832,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u62 (R u50 Z2789 50) 62)⟩,⟨⟨(R u71 Z329 71),(R Z4547 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1060,(R (R Z5314 u90 90) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R Z7356 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨Z499,(R Z4904 u84 84),Z499,Z499⟩,⟨(R u57 Z1242 57),Z5450,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z7643 u28 28),Z2310,Z2310⟩,Z3531⟩,⟨⟨Z663,(R Z5019 u124 124),Z663,Z663⟩,⟨(R u63 Z1563 63),(R Z5663 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u50 Z2573 50),Z3775⟩⟩,⟨⟨⟨Z165,Z4221,Z165,Z165⟩,⟨(R u50 Z884 50),(R (R Z5206 u90 90) u124 124),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1863,Z6887,Z1863,Z1863⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z361 71),(R Z4713 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1100 u30 30),(R (R Z5342 u90 90) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2068 120),Z7471,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3373⟩,⟨⟨Z546,Z4927,Z546,Z546⟩,⟨(R Z1363 u28 28),(R Z5486 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7749 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3575⟩,⟨⟨(R u7 Z710 7),(R (R Z5064 u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5721 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2643,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5100 u84 84) u124 124),Z758,Z758⟩,⟨(R (R u98 Z1759 98) u114 114),(R Z5830 u124 124),(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,Z2666⟩,⟨⟨Z285,Z4323,Z285,Z285⟩,⟨(R Z966 u84 84),(R Z5243 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u69 69),Z6979,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z422 65),(R Z4789 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5378 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7525 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R Z594 u108 108),(R Z4957 u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1391,(R Z5554 u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7832,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5133 u84 84),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1792,Z6801,Z1792,Z1792⟩,(R Z2744 u61 61)⟩,⟨⟨(R u7 Z309 7),(R (R Z4462 u96 96) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,Z5273,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7199,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z462,(R Z4847 u124 124),Z462,Z462⟩,⟨Z1187,Z5426,Z1187,Z1187⟩,⟨(R u44 Z2252 44),(R Z7592 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3506⟩,⟨⟨Z638,(R Z4993 u107 107),Z638,Z638⟩,⟨Z1487,(R Z5613 u96 96),Z1487,Z1487⟩,(R u57 (R u50 Z2509 50) 57),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1836 44),(R Z6843 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4581 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),(R (R Z5318 u90 90) u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2019 71),Z7409,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨Z515,(R (R Z4908 u84 84) u96 96),Z515,Z515⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2319 u61 61),(R Z7688 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3547⟩,⟨⟨(R Z678 u30 30),(R (R Z5027 u107 107) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1590,(R Z5676 u107 107),Z1590,Z1590⟩,(R (R u50 (R Z2585 u34 34) 50) u58 58),Z3782⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4247 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5211,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1879,(R Z6891 u28 28),Z1879,Z1879⟩,(R u128 (R u120 Z2912 120) 128)⟩,⟨⟨(R u71 Z365 71),Z4740,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R (R Z5348 u90 90) u96 96),Z1105,Z1105⟩,⟨(R Z2078 u112 112),Z7486,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3382⟩,⟨⟨Z551,(R Z4937 u90 90),Z551,Z551⟩,⟨Z1372,(R Z5510 u96 96),Z1372,Z1372⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7756 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3593⟩,⟨⟨(R u7 Z719 7),(R (R Z5071 u84 84) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5730 u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2647,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5757 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4269 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,Z5224,Z926,Z926⟩,⟨Z1897,Z6898,Z1897,Z1897⟩,(R u120 Z2923 120)⟩,⟨⟨(R u71 Z370 71),(R Z4754 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5355 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z7496,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390⟩,⟨⟨(R u44 Z561 44),(R Z4942 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1377,(R Z5523 u107 107),Z1377,Z1377⟩,⟨(R u62 Z2368 62),(R Z7767 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z772,(R (R Z5113 u84 84) u124 124),Z772,Z772⟩,⟨(R (R u98 Z1764 98) u114 114),(R Z6754 u28 28),(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,(R u50 Z2680 50)⟩,⟨⟨Z290,Z4379,Z290,Z290⟩,⟨Z973,Z5250,Z973,Z973⟩,⟨Z1928,Z7025,Z1928,Z1928⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4804 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z7558,Z2204,Z2204⟩,Z3452⟩,⟨⟨Z609,Z4968,Z609,Z609⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5582 u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7852,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4074,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z819 1),(R Z5140 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),(R Z6808 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4506 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z5283 u107 107) u124 124),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z7255 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3228 63)⟩,⟨⟨Z479,(R Z4866 u124 124),Z479,Z479⟩,⟨(R Z1206 u56 56),(R (R Z5434 u96 96) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2258 44),Z7615,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3519⟩,⟨⟨(R Z649 u69 69),(R Z5003 u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3738⟩⟩,⟨⟨⟨Z156,(R Z4189 u90 90),Z156,Z156⟩,⟨(R u50 Z871 50),(R Z5194 u90 90),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u98 Z1848 98),Z6872,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z338 7),(R (R Z4614 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R Z5330 u90 90),Z1077,Z1077⟩,⟨Z2030,Z7442,Z2030,Z2030⟩,Z3351⟩,⟨⟨Z525,(R Z4913 u84 84),Z525,Z525⟩,⟨Z1296,Z5469,Z1296,Z1296⟩,⟨Z2336,Z7730,Z2336,Z2336⟩,Z3564⟩,⟨⟨(R Z700 u110 110),(R Z5052 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5700 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2623,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R Z5089 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1739 98),(R Z5781 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2659⟩,⟨⟨Z247,(R (R Z4279 u90 90) u107 107),Z247,Z247⟩,⟨Z941,Z5231,Z941,Z941⟩,⟨Z1902,Z6920,Z1902,Z1902⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z392 1),Z4772,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5363 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z7502 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨Z577,(R Z4948 u90 90),Z577,Z577⟩,⟨Z1384,(R Z5533 u107 107),Z1384,Z1384⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7818,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z779,(R (R (R Z5118 u84 84) u96 96) u107 107),Z779,Z779⟩,⟨Z1771,Z6782,Z1771,Z1771⟩,(R u120 Z2698 120)⟩,⟨⟨(R Z294 u69 69),Z4391,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z980,Z5258,Z980,Z980⟩,⟨(R Z1950 u34 34),Z7093,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u57 Z3021 57)⟩,⟨⟨Z452,(R Z4824 u124 124),Z452,Z452⟩,⟨(R u71 Z1171 71),(R (R Z5413 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2245 44),(R Z7568 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3469⟩,⟨⟨Z626,(R Z4977 u124 124),Z626,Z626⟩,⟨Z1461,(R Z5598 u96 96),Z1461,Z1461⟩,(R u48 (R u44 Z2461 44) 48),Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z5149 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1823 44),Z6816,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u62 (R u50 Z2777 50) 62)⟩,⟨⟨(R u71 Z322 71),Z4523,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5303,Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z490 u90 90),(R (R Z4874 u107 107) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5445 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2262 44),Z7630,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3525⟩,⟨⟨Z653,Z5013,Z653,Z653⟩,⟨(R u63 Z1557 63),(R (R Z5648 u96 96) u124 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u50 Z2561 50),Z3759⟩⟩,⟨⟨⟨Z162,Z4211,Z162,Z162⟩,⟨(R u50 Z879 50),(R Z5198 u90 90),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u98 Z1856 98),Z6884,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 Z342 7),(R Z4643 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5338 u90 90) u124 124),Z1088,Z1088⟩,⟨Z2057,Z7454,Z2057,Z2057⟩,Z3357⟩,⟨⟨(R Z543 u107 107),Z4923,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5477 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5060 u84 84) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5715 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2635,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R Z5093 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1751 98),(R Z5807 u107 107),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2663⟩,⟨⟨Z269,(R (R Z4307 u90 90) u124 124),Z269,Z269⟩,⟨Z958,(R Z5237 u96 96),Z958,Z958⟩,⟨Z1911,Z6931,Z1911,Z1911⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),Z4780,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z7520,Z2136,Z2136⟩,Z3430⟩,⟨⟨Z584,Z4954,Z584,Z584⟩,⟨Z1388,Z5547,Z1388,Z1388⟩,⟨(R u63 Z2413 63),Z7825,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z806 u112 112),(R Z5128 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1789,Z6795,Z1789,Z1789⟩,Z2735⟩,⟨⟨(R u7 Z305 7),(R (R Z4435 u96 96) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z989,(R Z5266 u124 124),Z989,Z989⟩,⟨(R u98 Z1963 98),(R Z7128 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z458,(R Z4840 u107 107),Z458,Z458⟩,⟨Z1177,Z5421,Z1177,Z1177⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z7588 u28 28),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3501⟩,⟨⟨Z632,(R Z4983 u96 96),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5606 u96 96) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u48 (R u44 Z2472 44) 48),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4125 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z5157 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1827 44),Z6837,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u62 (R u50 Z2790 50) 62)⟩,⟨⟨(R u71 Z330 71),(R Z4554 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,(R Z5315 u90 90),Z1064,Z1064⟩,⟨(R u71 Z2013 71),(R Z7359 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨Z500,(R (R Z4905 u84 84) u90 90),Z500,Z500⟩,⟨(R u57 Z1244 57),(R Z5452 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2313,(R Z7649 u28 28),Z2313,Z2313⟩,Z3534⟩,⟨⟨(R Z675 u30 30),(R Z5021 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u63 Z1566 63),(R Z5670 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R u50 (R Z2581 u34 34) 50) u58 58),Z3776⟩⟩,⟨⟨⟨Z166,Z4223,Z166,Z166⟩,⟨(R (R Z911 u84 84) u90 90),Z5208,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u108 108),Z6888,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u128 (R u120 Z2909 120) 128)⟩,⟨⟨(R u71 Z362 71),(R Z4714 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5343 u90 90) u96 96) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2069,Z7472,Z2069,Z2069⟩,Z3375⟩,⟨⟨Z547,(R Z4928 u107 107),Z547,Z547⟩,⟨(R Z1364 u28 28),(R Z5501 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R Z7751 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3579⟩,⟨⟨(R u7 Z713 7),(R Z5065 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5723 u107 107) u124 124),Z1659,Z1659⟩,Z2644,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,(R (R Z5102 u84 84) u96 96),Z761,Z761⟩,⟨(R u98 Z1760 98),(R Z5833 u124 124),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u50 Z2668 50)⟩,⟨⟨Z286,Z4329,Z286,Z286⟩,⟨(R Z967 u84 84),(R (R Z5245 u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u69 69),Z6980,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4790 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R Z5380 u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2194 44),(R Z7528 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3446⟩,⟨⟨(R Z595 u108 108),Z4958,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1392,(R (R Z5557 u107 107) u124 124),Z1392,Z1392⟩,⟨(R (R Z2449 u107 107) u112 112),Z7834,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4043 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5134 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1794,Z6803,Z1794,Z1794⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z312 7),(R (R Z4463 u96 96) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1030,(R Z5275 u124 124),Z1030,Z1030⟩,⟨(R u7 Z1984 7),Z7212,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z467,(R Z4850 u107 107),Z467,Z467⟩,⟨Z1193,(R Z5429 u124 124),Z1193,Z1193⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z7594 u28 28),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,Z3508⟩,⟨⟨Z641,Z4994,Z641,Z641⟩,⟨Z1490,(R (R Z5615 u96 96) u124 124),Z1490,Z1490⟩,(R u57 (R u50 Z2512 50) 57),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5170 u84 84) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R Z6845 u28 28),Z1837,Z1837⟩,(R u63 Z2839 63)⟩,⟨⟨Z334,(R Z4582 u124 124),Z334,Z334⟩,⟨(R Z1073 u69 69),(R Z5322 u90 90),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2021 71),Z7412,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨Z517,(R Z4909 u84 84),Z517,Z517⟩,⟨(R u121 Z1276 121),Z5459,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),(R Z7691 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3548⟩,⟨⟨Z679,Z5031,Z679,Z679⟩,⟨Z1591,(R (R Z5678 u107 107) u124 124),Z1591,Z1591⟩,(R (R u50 (R Z2586 u34 34) 50) u58 58),Z3783⟩⟩,⟨⟨⟨Z189,(R Z4259 u90 90),Z189,Z189⟩,⟨(R (R Z915 u90 90) u114 114),Z5212,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1885,Z6892,Z1885,Z1885⟩,(R u128 (R u120 Z2913 120) 128)⟩,⟨⟨(R u71 Z366 71),Z4743,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1108,Z1108⟩,⟨Z2083,Z7488,Z2083,Z2083⟩,Z3384⟩,⟨⟨(R u44 Z553 44),(R Z4938 u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1373,(R Z5511 u96 96),Z1373,Z1373⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7757 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3595⟩,⟨⟨(R u7 Z720 7),(R (R Z5073 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5743,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2648,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R (R Z5080 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R Z5759 u107 107) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,Z5225,Z935,Z935⟩,⟨Z1898,Z6899,Z1898,Z1898⟩,(R u128 (R u120 Z2924 120) 128)⟩,⟨⟨Z386,(R (R Z4759 u84 84) u107 107),Z386,Z386⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5358 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z7498,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3413⟩,⟨⟨(R u44 Z564 44),(R (R Z4943 u90 90) u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1378,Z5528,Z1378,Z1378⟩,⟨Z2401,(R Z7768 u28 28),Z2401,Z2401⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z774 48),(R (R Z5115 u84 84) u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,(R u50 Z2681 50)⟩,⟨⟨Z291,Z4383,Z291,Z291⟩,⟨Z974,Z5253,Z974,Z974⟩,⟨(R Z1945 u34 34),(R Z7043 u28 28),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3018⟩,⟨⟨Z436,(R Z4811 u124 124),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5392 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z7559,Z2207,Z2207⟩,Z3454⟩,⟨⟨Z620,(R Z4970 u107 107),Z620,Z620⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5589 u96 96) u107 107),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R u48 (R u44 Z2455 44) 48),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z5144 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z6811,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4515,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5287,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z7281,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z481,(R Z4868 u107 107),Z481,Z481⟩,⟨(R Z1207 u56 56),(R Z5435 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 (R u44 Z2259 44) 48),Z7621,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3521⟩,⟨⟨(R Z650 u69 69),Z5008,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1499 u125 125),(R Z5628 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2548 121),Z3739⟩⟩,⟨⟨⟨Z158,(R Z4190 u90 90),Z158,Z158⟩,⟨(R u50 Z873 50),(R (R Z5195 u90 90) u96 96),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1850,Z6876,Z1850,Z1850⟩,(R u120 Z2852 120)⟩,⟨⟨(R u7 Z339 7),(R (R Z4615 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R (R Z5331 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u48 Z2041 48),(R Z7447 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3352⟩,⟨⟨Z531,(R Z4917 u84 84),Z531,Z531⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5471 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z7734 u28 28),Z2339,Z2339⟩,Z3566⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5057 u84 84) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5703 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2630,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R Z5090 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1740 98),(R Z5784 u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2660⟩,⟨⟨Z265,(R Z4283 u90 90),Z265,Z265⟩,⟨Z942,(R Z5233 u124 124),Z942,Z942⟩,⟨Z1903,(R Z6922 u28 28),Z1903,Z1903⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z396 1),Z4773,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z7506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨Z578,(R (R Z4950 u90 90) u124 124),Z578,Z578⟩,⟨Z1385,Z5534,Z1385,Z1385⟩,⟨(R u48 Z2408 48),Z7820,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3884,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z785,(R (R Z5122 u84 84) u96 96),Z785,Z785⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,(R (R (R Z2716 u84 84) u114 114) u124 124)⟩,⟨⟨(R Z295 u69 69),(R Z4415 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z982,(R Z5259 u107 107),Z982,Z982⟩,⟨(R u98 Z1951 98),(R Z7097 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z3022 57)⟩,⟨⟨Z453,(R Z4828 u96 96),Z453,Z453⟩,⟨(R u71 Z1172 71),(R Z5418 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2246 44),(R Z7578 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3472⟩,⟨⟨Z628,(R Z4980 u96 96),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5599 u96 96) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u48 Z2463 48),Z3677⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4091,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z843 65),(R Z5152 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z6817,Z1824,Z1824⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z327 71),(R Z4545 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,(R Z5305 u124 124),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z7337,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z491 u90 90),(R Z4881 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1235,Z5446,Z1235,Z1235⟩,⟨Z2295,Z7631,Z2295,Z2295⟩,Z3528⟩,⟨⟨Z654,Z5016,Z654,Z654⟩,⟨(R u63 Z1560 63),Z5659,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u50 Z2564 50),Z3762⟩⟩,⟨⟨⟨Z163,Z4213,Z163,Z163⟩,⟨(R u50 Z882 50),(R (R Z5199 u90 90) u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u98 Z1857 98),Z6885,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u7 Z343 7),(R Z4701 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1097 u30 30),(R (R Z5340 u90 90) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2059 120),Z7456,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3359⟩,⟨⟨(R Z544 u107 107),(R Z4924 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R (R Z5479 u107 107) u124 124),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7739 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z705,(R Z5062 u84 84),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5717 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2640,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R Z5097 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1753 98),(R (R Z5809 u107 107) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2664⟩,⟨⟨Z270,Z4313,Z270,Z270⟩,⟨Z961,(R (R Z5238 u96 96) u107 107),Z961,Z961⟩,⟨Z1914,Z6947,Z1914,Z1914⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z418 65),(R Z4782 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z7522 u28 28),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3441⟩,⟨⟨Z589,Z4955,Z589,Z589⟩,⟨Z1389,(R Z5549 u124 124),Z1389,Z1389⟩,⟨(R u63 Z2415 63),Z7830,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4014 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5129 u84 84) u107 107),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1790,(R Z6796 u28 28),Z1790,Z1790⟩,(R Z2740 u61 61)⟩,⟨⟨(R u7 Z306 7),(R Z4450 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z992 u28 28),(R Z5268 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7182,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨Z459,Z4841,Z459,Z459⟩,⟨Z1182,(R Z5422 u107 107),Z1182,Z1182⟩,⟨(R u44 Z2250 44),(R Z7590 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3503⟩,⟨⟨Z635,(R Z4986 u96 96),Z635,Z635⟩,⟨Z1484,(R (R Z5608 u96 96) u107 107),Z1484,Z1484⟩,(R (R u48 Z2478 48) u64 64),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z6839 u28 28),Z1828,Z1828⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z331 71),Z4559,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R Z5316 u90 90),Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z7398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322⟩,⟨⟨Z503,(R Z4906 u84 84),Z503,Z503⟩,⟨(R u57 Z1245 57),Z5454,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2316 u61 61),(R Z7650 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3545⟩,⟨⟨(R Z676 u30 30),(R Z5024 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 Z1569 63),(R Z5672 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R u50 Z2582 50) u58 58),Z3778⟩⟩,⟨⟨⟨Z182,Z4237,Z182,Z182⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5209 u96 96),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z363 71),(R Z4715 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1102 u30 30),(R (R Z5344 u90 90) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2072 120),Z7477,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3378⟩,⟨⟨Z548,Z4929,Z548,Z548⟩,⟨Z1369,(R Z5504 u124 124),Z1369,Z1369⟩,⟨(R u62 Z2356 62),(R Z7752 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3589⟩,⟨⟨(R u7 Z714 7),(R Z5068 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z762 48),(R Z5105 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5864 u124 124),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,(R u50 Z2669 50)⟩,⟨⟨Z287,(R Z4334 u107 107),Z287,Z287⟩,⟨(R Z968 u84 84),Z5247,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u69 69),(R Z6992 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4797 u90 90) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2196 44),(R Z7529 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3447⟩,⟨⟨(R Z597 u108 108),Z4961,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1393,Z5562,Z1393,Z1393⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7835,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R Z5136 u84 84) u124 124),Z811,Z811⟩,⟨Z1797,Z6804,Z1797,Z1797⟩,Z2761⟩,⟨⟨(R u7 Z314 7),(R Z4478 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R Z5277 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z7217 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z470,(R Z4857 u124 124),Z470,Z470⟩,⟨Z1199,(R Z5431 u96 96),Z1199,Z1199⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z7595 u28 28),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3512⟩,⟨⟨Z644,Z4998,Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5617 u96 96) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 (R u50 Z2516 50) 57),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,(R (R Z5185 u84 84) u124 124),Z859,Z859⟩,⟨(R u44 Z1838 44),(R Z6846 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u7 Z335 7),(R Z4590 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1074 u69 69),(R (R Z5325 u90 90) u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2022 71),(R Z7413 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333⟩,⟨⟨Z518,(R Z4910 u84 84),Z518,Z518⟩,⟨(R u121 Z1277 121),(R Z5462 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z7694 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨Z680,Z5032,Z680,Z680⟩,⟨(R Z1600 u96 96),Z5682,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2613,Z3784⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4262 u90 90) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5213 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z367 71),Z4747,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R Z5352 u90 90),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7490,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3385⟩,⟨⟨(R u44 Z555 44),(R (R Z4939 u90 90) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1374,(R (R Z5512 u96 96) u107 107),Z1374,Z1374⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7760 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3596⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5745 u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2649,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R Z5226 u107 107),Z938,Z938⟩,⟨Z1899,Z6900,Z1899,Z1899⟩,(R u120 (R Z2927 u118 118) 120)⟩,⟨⟨Z387,(R Z4763 u84 84),Z387,Z387⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5359 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z7499,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415⟩,⟨⟨Z573,(R Z4944 u90 90),Z573,Z573⟩,⟨Z1379,(R Z5530 u124 124),Z1379,Z1379⟩,⟨(R u48 Z2402 48),Z7788,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 Z777 48),(R (R Z5116 u84 84) u96 96),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1767,Z6779,Z1767,Z1767⟩,(R u50 Z2682 50)⟩,⟨⟨Z292,(R Z4386 u107 107),Z292,Z292⟩,⟨Z976,Z5254,Z976,Z976⟩,⟨Z1948,Z7062,Z1948,Z1948⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z440,(R Z4817 u107 107),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5395 u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,Z7564,Z2209,Z2209⟩,Z3456⟩,⟨⟨Z621,Z4971,Z621,Z621⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5594 u96 96),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R u48 Z2458 48),Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z825 1),(R (R Z5146 u84 84) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6813,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4518 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5288,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z7301,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z484,(R Z4871 u107 107),Z484,Z484⟩,⟨(R u120 Z1212 120),(R Z5438 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 (R u44 Z2260 44) 48),Z7622,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,Z3522⟩,⟨⟨(R Z651 u69 69),(R Z5010 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1553,(R (R Z5630 u96 96) u124 124),Z1553,Z1553⟩,(R u121 Z2550 121),Z3741⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),Z160,Z160⟩,⟨Z875,(R Z5196 u90 90),Z875,Z875⟩,⟨Z1851,Z6881,Z1851,Z1851⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z340 7),(R Z4641 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5332 u90 90),Z1082,Z1082⟩,⟨(R u48 Z2045 48),(R Z7450 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3353⟩,⟨⟨Z540,(R (R Z4919 u84 84) u124 124),Z540,Z540⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5473 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7735 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5058 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z5708 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2632,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z5091 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1743 98),(R Z5792 u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2661⟩,⟨⟨Z267,(R Z4298 u90 90),Z267,Z267⟩,⟨Z943,(R Z5235 u96 96),Z943,Z943⟩,⟨Z1905,Z6925,Z1905,Z1905⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),Z4774,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z5365 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7512 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨Z580,Z4952,Z580,Z580⟩,⟨Z1386,(R Z5540 u124 124),Z1386,Z1386⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7821,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z795,(R (R Z5123 u84 84) u96 96),Z795,Z795⟩,⟨Z1787,Z6791,Z1787,Z1787⟩,Z2719⟩,⟨⟨(R Z296 u69 69),(R Z4430 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z983,Z5260,Z983,Z983⟩,⟨Z1954,Z7105,Z1954,Z1954⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z456,(R (R Z4829 u96 96) u107 107),Z456,Z456⟩,⟨(R u71 Z1174 71),Z5419,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z7581,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3498⟩,⟨⟨Z629,(R Z4981 u96 96),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5600 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u48 (R u44 Z2465 44) 48),Z3689⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4114 u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z845 65),(R Z5153 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z6829 u28 28),Z1825,Z1825⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z328 71),(R Z4546 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,(R Z5308 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z7347,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318⟩,⟨⟨Z493,(R Z4899 u124 124),Z493,Z493⟩,⟨(R u57 Z1239 57),Z5449,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z7632,Z2304,Z2304⟩,Z3530⟩,⟨⟨Z657,Z5017,Z657,Z657⟩,⟨(R u63 Z1562 63),(R Z5661 u124 124),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u50 Z2567 50),Z3763⟩⟩,⟨⟨⟨Z164,Z4215,Z164,Z164⟩,⟨(R u50 Z883 50),(R Z5200 u90 90),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R u98 Z1860 98),Z6886,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2863⟩,⟨⟨(R u7 Z344 7),(R Z4703 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1098 u30 30),(R (R Z5341 u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2062 120),Z7458,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3372⟩,⟨⟨(R Z545 u107 107),Z4926,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,Z5483,Z1358,Z1358⟩,⟨(R Z2347 u125 125),(R Z7740 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z707 7),(R Z5063 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5720 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2642,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,(R Z5098 u84 84),Z754,Z754⟩,⟨(R u98 Z1756 98),(R (R Z5812 u107 107) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2665⟩,⟨⟨Z272,Z4321,Z272,Z272⟩,⟨(R Z964 u84 84),(R Z5239 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u69 69),(R Z6961 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z421 65),(R Z4787 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z5377 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2171 98),(R Z7524 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3443⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨Z1390,(R Z5551 u107 107),Z1390,Z1390⟩,⟨(R u63 Z2418 63),Z7831,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5130 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1791,Z6799,Z1791,Z1791⟩,(R Z2741 u61 61)⟩,⟨⟨(R u7 Z308 7),(R (R Z4461 u96 96) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z996 u28 28),Z5269,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,(R Z7192 u28 28),Z1977,Z1977⟩,(R u57 Z3033 57)⟩,⟨⟨Z461,Z4845,Z461,Z461⟩,⟨Z1184,Z5423,Z1184,Z1184⟩,⟨(R u44 Z2251 44),(R Z7591 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3505⟩,⟨⟨Z637,(R (R Z4989 u96 96) u124 124),Z637,Z637⟩,⟨Z1485,(R Z5609 u96 96),Z1485,Z1485⟩,Z2507,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5161 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1835 44),(R Z6841 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2825⟩,⟨⟨(R u71 Z332 71),Z4574,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),(R Z5317 u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),Z7402,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323⟩,⟨⟨Z514,(R Z4907 u84 84),Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z5455 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u61 61),Z7671,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3546⟩,⟨⟨(R Z677 u30 30),(R Z5025 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1574,(R Z5675 u107 107),Z1574,Z1574⟩,(R (R u50 (R Z2584 u34 34) 50) u58 58),Z3780⟩⟩,⟨⟨⟨Z185,(R Z4245 u124 124),Z185,Z185⟩,⟨(R (R Z913 u84 84) u114 114),Z5210,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1877,Z6890,Z1877,Z1877⟩,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z364 71),Z4739,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,(R (R Z5347 u90 90) u96 96),Z1103,Z1103⟩,⟨(R u120 Z2075 120),Z7480,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3380⟩,⟨⟨(R u44 Z550 44),(R Z4935 u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1370,(R Z5509 u96 96),Z1370,Z1370⟩,⟨(R u62 Z2358 62),(R Z7753 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3591⟩,⟨⟨(R u7 Z716 7),(R Z5069 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5728,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2646,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z768 48),(R (R Z5106 u84 84) u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R u98 Z1762 98) u114 114),Z6713,(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,(R u50 Z2670 50)⟩,⟨⟨Z288,Z4339,Z288,Z288⟩,⟨Z969,Z5248,Z969,Z969⟩,⟨(R Z1923 u69 69),(R Z6998 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z428 65),(R Z4800 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2198 44),(R Z7530 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3449⟩,⟨⟨(R Z598 u108 108),(R Z4964 u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5564 u124 124),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7842,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4058 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z5138 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6805,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2764⟩,⟨⟨(R u7 Z315 7),Z4498,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R Z5280 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z7248 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3191 62)⟩,⟨⟨Z473,(R Z4859 u107 107),Z473,Z473⟩,⟨Z1203,(R Z5432 u96 96),Z1203,Z1203⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z7596 u28 28),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3515⟩,⟨⟨(R Z646 u69 69),(R Z5000 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5620 u96 96) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2518 57),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4182 u84 84) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R (R Z5188 u84 84) u124 124),Z864,Z864⟩,⟨(R u98 Z1845 98),Z6864,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z336 7),(R Z4602 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1075 u69 69),(R (R Z5327 u90 90) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2023 71),Z7414,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨Z519,(R Z4911 u84 84),Z519,Z519⟩,⟨(R u121 Z1279 121),(R Z5464 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R Z7695 u28 28),Z2332,Z2332⟩,Z3551⟩,⟨⟨Z683,(R Z5034 u124 124),Z683,Z683⟩,⟨(R (R Z1601 u96 96) u127 127),Z5683,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2619,Z3787⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4265 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z917,(R Z5220 u124 124),Z917,Z917⟩,⟨Z1894,Z6895,Z1894,Z1894⟩,(R u128 (R u120 Z2921 120) 128)⟩,⟨⟨(R u71 Z368 71),(R Z4749 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5353 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z7491 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386⟩,⟨⟨Z557,(R Z4940 u90 90),Z557,Z557⟩,⟨Z1375,(R Z5516 u96 96),Z1375,Z1375⟩,⟨(R u62 Z2365 62),(R Z7761 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R (R Z5076 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5748 u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2651,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36008 ok36008)
