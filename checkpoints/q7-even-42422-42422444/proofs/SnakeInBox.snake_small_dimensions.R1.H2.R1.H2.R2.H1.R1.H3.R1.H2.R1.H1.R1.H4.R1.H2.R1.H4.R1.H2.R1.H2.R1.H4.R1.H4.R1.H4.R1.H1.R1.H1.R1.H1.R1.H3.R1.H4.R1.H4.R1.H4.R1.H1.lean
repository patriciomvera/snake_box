import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s32402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772432412) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 128649974415400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845519) (lf 1035945570495938646) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 7231844337501482516506) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 106507) (lf 136347495333899) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 123156845477932) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 1103512759717183496) (lf 119311441649815) (lf 119311441649815)) (lf 2007277)) (node (node (lf 14027202705) (lf 125353654730852) (lf 14027202705) (lf 14027202705)) (node (lf 6644359235) (lf 1035944469373550644) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 134702523826218) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 10404098780955983101962) (lf 9150503880653881835548) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 99740291179273090748661770) (lf 1117019159478976566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007367) (lf 7969903241739952013320) (lf 15504007367) (lf 15504007367)) (lf 3490139))) (node (node (node (lf 1597573) (lf 117656804573224) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 1053958868151468072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 132505178579089) (lf 9150639022727563657306) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 828755801064947750) (lf 16175194321) (lf 16175194321))) (node (node (lf 112710479126669) (lf 8456159243) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 8634031084182186917932) (lf 7449468971) (lf 7449468971)) (node (lf 189121973370964) (lf 1103478675661520916) (lf 189121973370964) (lf 189121973370964)) (lf 3449251)) (node (node (lf 1220629) (lf 954848888546983964) (lf 1220629) (lf 1220629)) (node (lf 15369543875) (lf 1117012562409111604) (lf 15369543875) (lf 15369543875)) (node (lf 123160269373654) (lf 134703731900490) (lf 123160269373654) (lf 123160269373654)) (lf 3391797)) (node (node (lf 1946329101) (lf 963856090620674076) (lf 1946329101) (lf 1946329101)) (node (lf 8634058124478159274122) (lf 1035951073288568908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081637) (lf 8781316788803793485836) (lf 16712081637) (lf 16712081637)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 981879282806915083) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 136354475212840) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134419) (lf 1117024664016584816) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 909834889216999492) (lf 2007219) (lf 2007219))) (node (node (lf 647179) (lf 1053959967663112203) (lf 647179) (lf 647179)) (node (lf 3691421747) (lf 1053965469650599980) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1103500666028621846) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 47832447049751) (lf 8412490002516081475612) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217821735768159698950) (lf 126452293746740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 1103500669518282826) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 6375612447) (lf 8855464061865049227292) (lf 6375612447) (lf 6375612447)) (node (lf 130305886871693) (lf 9150566961834990714964) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900137643) (lf 6272631652368769122316) (lf 130307900137643) (lf 130307900137643)) (lf 3482023))) (node (node (node (lf 73735) (lf 116553870114827) (lf 73735) (lf 73735)) (node (lf 1053936882281627786) (lf 136347898544168) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9003002018649834406036) (lf 1103458883646619656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800679)) (node (node (lf 5435957261) (lf 128657893941354) (lf 5435957261) (lf 5435957261)) (node (lf 1400987) (lf 119852807667764) (lf 1400987) (lf 1400987)) (node (lf 121510733373595) (lf 1103492970386636836) (lf 121510733373595) (lf 121510733373595)) (lf 3195163)) (node (node (lf 10805747849) (lf 1116978477548339228) (lf 10805747849) (lf 10805747849)) (node (lf 14564253833) (lf 1026938369496236086) (lf 14564253833) (lf 14564253833)) (node (lf 195719848542244) (lf 6125057697579801018376) (lf 195719848542244) (lf 195719848542244)) (lf 3293521)) (node (node (lf 15100813457) (lf 954857684640038952) (lf 15100813457) (lf 15100813457)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 7231817312605183361044) (lf 16175177901) (lf 16175177901)) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 1053928081825431563) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 15032827944) (lf 29140078370853) (lf 29140078370853)) (node (lf 1513271052884099088) (lf 1035951074228093018) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1080995317913796814) (lf 828753601639006240) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155211) (lf 9329164340) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 1116987273641377836) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068487) (lf 1103472078054785036) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884563640414)) (node (node (lf 1812111379) (lf 126452293746699) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 116556688949300) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1103503965905731626) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 129206509478091) (lf 128651317035062) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 5903624713299868942348) (lf 16577781959) (lf 16577781959)) (lf 3277151))) (node (node (node (lf 1204363) (lf 125351036780555) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 123159664312360) (lf 1368103) (lf 1368103)) (node (lf 132506252353681) (lf 1035953273654001764) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 891813892429758502) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552835717) (lf 963886877818667092) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688745) (lf 8043744281021662281772) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622509781) (lf 1103496267847827476) (lf 123709622509781) (lf 123709622509781)) (lf 3383707)) (node (node (lf 10182981046450943836164) (lf 1026906483658653724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15369609413) (lf 128657893703732) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212113) (lf 134706147819630) (lf 123710025212113) (lf 123710025212113)) (lf 3359031)) (node (node (lf 86322065875085) (lf 8634058096983858167836) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336231399437) (lf 8855464088253328293964) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549855972) (lf 6125012663782550487052) (lf 136355549855972) (lf 136355549855972)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 1035922479140667403) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1080989262411497512) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 8855491123045232099428) (lf 1744981) (lf 1744981)) (lf 1859795)) (node (node (lf 647215) (lf 1026940568519524363) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 8855464070661142249516) (lf 1466515) (lf 1466515)) (node (lf 1843417) (lf 1103492969715548186) (lf 1843417) (lf 1843417)) (lf 3260687)) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 15503843527) (lf 1117024657037197364) (lf 15503843527) (lf 15503843527)) (node (lf 6913024035) (lf 1103503968992739416) (lf 6913024035) (lf 6913024035)) (lf 3162443)) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 130306155323533) (lf 1053965472334954580) (lf 130306155323533) (lf 130306155323533)) (node (lf 129207851638955) (lf 6494001588452941152268) (lf 129207851638955) (lf 129207851638955)) (lf 3473779))) (node (node (node (lf 1122439) (lf 15032811531) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 963864884029063212) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1103469878763061256) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 3288604689) (lf 136354475335800) (lf 3288604689) (lf 3288604689)) (node (lf 434205) (lf 131948911968308) (lf 434205) (lf 434205)) (node (lf 120410684874907) (lf 1103512761596231716) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 14563844233) (lf 963856087936057372) (lf 14563844233) (lf 14563844233)) (node (lf 14027366537) (lf 123159932780598) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 9150566962934502342742) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 7231844334202947633172) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 85770967695388) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 123158993141800) (lf 55528894275589) (lf 55528894275589)) (node (lf 15101206735) (lf 123159933075546) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 7453232293481722200100) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 125351036895243) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 8855355984270085161004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 1103490769752735756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371)) (node (node (lf 10403094675) (lf 1117024658043895920) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 1053959967663112244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 1103490772168654896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391789)) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 120410416439491) (lf 1008922878454431820) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (lf 3375461))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 117656200593448) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 125359358984292) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 1035944469373550603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 1008926174841880620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272279) (lf 1103472078725873686) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 117108525670547) (lf 85770363011100) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377247941) (lf 1035953265466703924) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 1103500669115629636) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 121506572181645) (lf 1026943870812586012) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495239061920055308) (lf 1053954471447314508) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098538) (lf 7453178237092054122508) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539307))) (node (node (node (lf 13221568645) (lf 1116987273641295883) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 1080990361923141672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531272257522516036) (lf 1080989263351119972) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2040053)) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 1396146124410372118) (lf 8855491092258906521644) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 52232909840411) (lf 1103489671583268896) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 12416376981) (lf 954848888547082268) (lf 12416376981) (lf 12416376981)) (node (lf 14027382981) (lf 1080976068271767606) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 6493884492663606050824) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 158331889221648) (lf 9150638988642703196188) (lf 158331889221648) (lf 158331889221648)) (node (lf 8117504253868195217548) (lf 8855464092651374805076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1062978719843958954) (lf 828759097855049740) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408249))) (node (node (node (lf 1122313) (lf 126450682724363) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 1035922479140732972) (lf 3288703013) (lf 3288703013)) (node (lf 52232641470535) (lf 1103478674856214536) (lf 52232641470535) (lf 52232641470535)) (lf 16577781975)) (node (node (lf 10805715085) (lf 15033417739) (lf 10805715085) (lf 10805715085)) (node (lf 1450145) (lf 1035940071326974004) (lf 1450145) (lf 1450145)) (node (lf 990912328639266970) (lf 1103489671985922086) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326241)) (node (node (lf 14564139169) (lf 1035913683047727132) (lf 14564139169) (lf 14564139169)) (node (lf 1777873) (lf 128657893703734) (lf 1777873) (lf 1777873)) (node (lf 56631493189671) (lf 6494019600652427411464) (lf 56631493189671) (lf 56631493189671)) (lf 3211609)) (node (node (lf 11476967587) (lf 94566456066088) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 1080987070233444438) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 7674755343157132083220) (lf 69826572574823) (lf 69826572574823)) (lf 15033491467)))) (node (node (node (node (lf 1106053) (lf 3489988619) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 112158642372648) (lf 125905692565667) (lf 125905692565667)) (node (lf 16174948557) (lf 9150612001129799385178) (lf 16174948557) (lf 16174948557)) (node (lf 202317723467824) (lf 7231916400593078714404) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81000834017453136398098442) (lf 131950724382774) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061472918) (lf 1103464382010146836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 12013723795) (lf 774704900767809564) (lf 12013723795) (lf 12013723795)) (node (lf 11953940561512599404548) (lf 123159932780596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025195727) (lf 1103503966308384816) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 1946378261) (lf 8486466129995403804700) (lf 1946378261) (lf 1946378261)) (node (lf 8043708269824413548682) (lf 8412679180088710447180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581)) (lf 3506533))) (node (node (node (lf 872488965) (lf 94567060127788) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 125359358771240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 126458870612070) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 7453277332776530870314) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 116556688949259) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 9150566939844758159404) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885015) (lf 1103489670912180246) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027664488512300269574) (lf 125352782102580) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1013431976714698912) (lf 1103500669249847366) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227973)) (node (node (lf 990878240020267148) (lf 1117015863360159772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849541) (lf 8486466160781729382484) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407546245347) (lf 6272613637970259607564) (lf 131407546245347) (lf 131407546245347)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 9060139060) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 1117021358502264872) (lf 11611234467) (lf 11611234467)) (node (lf 117112149942421) (lf 1117019159881777254) (lf 117112149942421) (lf 117112149942421)) (lf 8523817079)) (node (node (lf 1187857) (lf 125359358771211) (lf 1187857) (lf 1187857)) (node (lf 1396180759362191382) (lf 1116987274044571692) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1558295504352788506) (lf 1103478676735262756) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 14563942551) (lf 1026906483658752028) (lf 14563942551) (lf 14563942551)) (node (lf 14564335815) (lf 1026937269984591926) (lf 14564335815) (lf 14564335815)) (node (lf 15772442819) (lf 6493929528659879837704) (lf 15772442819) (lf 15772442819)) (lf 3178833)) (node (node (lf 10805813393) (lf 1116978477951549468) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 1035944470984310868) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 882806691430170636) (lf 15906726093) (lf 15906726093)) (lf 3506553))) (node (node (node (lf 1188972292462395396) (lf 128652189450292) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11068262641749675245580) (lf 94566456131628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610110882003) (lf 1103492968507588616) (lf 122610110882003) (lf 122610110882003)) (lf 206716307161176)) (node (node (lf 11879456905) (lf 1117018060974129252) (lf 11879456905) (lf 11879456905)) (node (lf 4765294659) (lf 112158642372660) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 1103500667102363686) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 972878684649324680) (lf 85770363125788) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 972891882010476680) (lf 1080989262411497526) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13208400242012121219142) (lf 891813890416492552) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067)) (node (node (lf 12013854883) (lf 117653515960360) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 8634103164865969160278) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 6494001593950499291158) (lf 69826438324327) (lf 69826438324327)) (lf 85765396856843))))) (node (node (node (node (node (lf 90117) (lf 1026906486007955484) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 131948911951912) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 9150639020528540401750) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 7969714100451206758426) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 221195) (lf 136348770959412) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 1026915279751790636) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631495) (lf 1103463281961631756) (lf 122609976631495) (lf 122609976631495)) (lf 2007261)) (node (node (lf 7674638256168252833928) (lf 1053968763756265483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13356277955) (lf 1053958868151468084) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 1103489672254357546) (lf 14832803997) (lf 14832803997)) (lf 3424553)) (node (node (lf 85232590831888008332066826) (lf 918820094346887196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99740291233317385788735498) (lf 126452293746742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577847527) (lf 8781623031379431981064) (lf 16577847527) (lf 16577847527)) (lf 3162463))) (node (node (node (lf 1204359) (lf 15033491496) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 1080980466318344232) (lf 125355399856260) (lf 125355399856260)) (node (lf 16175079633) (lf 9150666044325327929434) (lf 16175079633) (lf 16175079633)) (node (lf 16175194289) (lf 828759099599880230) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552868493) (lf 1026932871938015243) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8855392013067104190508) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248486510676) (lf 134702523645972) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3482023)) (node (node (lf 46732801187861) (lf 963856087935942684) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289283) (lf 119855223881780) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269373646) (lf 134704134553680) (lf 123160269373646) (lf 123160269373646)) (lf 3473717)) (node (node (lf 88521223397525) (lf 1008926173768138780) (lf 88521223397525) (lf 88521223397525)) (node (lf 1679437) (lf 1053965471798083660) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 6124994649384040972300) (lf 1974501) (lf 1974501)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 123156846141484) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 15033417768) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 131956428750960) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 936856486981271620) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 1117010363385823243) (lf 385031) (lf 385031)) (node (lf 3557187619) (lf 1080987067414872108) (lf 3557187619) (lf 3557187619)) (node (lf 1777877) (lf 1103503964563554326) (lf 1777877) (lf 1777877)) (lf 3162383)) (node (node (lf 10256632915856606773254) (lf 8486276978811053899804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13893165251) (lf 1080992560946430004) (lf 13893165251) (lf 13893165251)) (node (lf 7181475939) (lf 1103500669920936016) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 130306155323589) (lf 981901275455766612) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411962059) (lf 6493992581253686394892) (lf 131407411962059) (lf 131407411962059)) (lf 3359091))) (node (node (node (lf 188423) (lf 117653515960331) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 94561624293420) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1103463281693196296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800663)) (node (node (lf 2214731785) (lf 128657893703691) (lf 2214731785) (lf 2214731785)) (node (lf 12013887643) (lf 15032827956) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066955) (lf 1103496268921569316) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 12416458901) (lf 85770363109404) (lf 12416458901) (lf 12416458901)) (node (lf 1630345) (lf 1080981565829988406) (lf 1630345) (lf 1630345)) (node (lf 1603336999258325028) (lf 6272631650169745866760) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 1843361) (lf 963864884028997672) (lf 1843361) (lf 1843361)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 7969687075554907602964) (lf 15906676941) (lf 15906676941)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 1080949679992307723) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 125351036895272) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448525) (lf 1053965472737607770) (lf 14027448525) (lf 14027448525)) (node (lf 131957436268750) (lf 7674593220167616217120) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1269899) (lf 117656804573238) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 94566456148012) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 1103473177566429196) (lf 122609976533143) (lf 122609976533143)) (lf 210015244697710)) (node (node (lf 1812127763) (lf 1080992560946429963) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 123159664312372) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 1103512761998884906) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 14698127515) (lf 8486457122796149047324) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221763) (lf 1117024657037197366) (lf 120410282221763) (lf 120410282221763)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1026938369496236072) (lf 30239321546787) (lf 30239321546787)) (node (lf 8855446076609906966672) (lf 1053967672163516516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 909828290939273254) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112711552966797) (lf 123159530078219) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 1008923975818592300) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 1103500665894404116) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 10182981059645083369476) (lf 1053928081825529884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15369674949) (lf 131956428636212) (lf 15369674949) (lf 15369674949)) (node (lf 123710025212065) (lf 1103490773510832196) (lf 123710025212065) (lf 123710025212065)) (lf 3408183)) (node (node (lf 121506572230805) (lf 8855419025868775440412) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 1053936877918584843) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508196) (lf 1117018059967332392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933972369429) (lf 9150639028225121796196) (lf 48933972369429) (lf 48933972369429)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 1035947767908483083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187605) (lf 9150611975841031946284) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 1103472079396962336) (lf 16711950553) (lf 16711950553)) (lf 3293455)) (node (node (lf 117657878806662) (lf 774704906270769180) (lf 117657878806662) (lf 117657878806662)) (node (lf 15503909063) (lf 131949851967540) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 1103512765085892696) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 1297054836638056464) (lf 9150620974244193681436) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 121509793800333) (lf 1080987070099226708) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458690250) (lf 828753600296828940) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506547))) (node (node (node (lf 1237127) (lf 15033524276) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 981879282806980652) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 1103472077786349576) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575)) (node (node (lf 5436088337) (lf 136354475212811) (lf 5436088337) (lf 5436088337)) (node (lf 368669) (lf 136347495350324) (lf 368669) (lf 368669)) (node (lf 999920078253867210) (lf 1103475378334548006) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211553)) (node (node (lf 14564139157) (lf 981870486713974812) (lf 14564139157) (lf 14564139157)) (node (lf 1777861) (lf 1080983764853276726) (lf 1777861) (lf 1777861)) (node (lf 130307497435301) (lf 7453223270889304653832) (lf 130307497435301) (lf 130307497435301)) (lf 3473749)) (node (node (lf 2885984291) (lf 1053936877918584872) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1026943874704900182) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 85770362912779) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1053954470104891432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16174948559) (lf 8486529214475047567450) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 7231889378995314442276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 80999653353768227677749252) (lf 126452897726518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 1103492968776024076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075)) (node (node (lf 12013707411) (lf 1117024657037197323) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 1080981565829988404) (lf 1613893) (lf 1613893)) (node (lf 12913288357382577569822) (lf 1103492971191943216) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440941)) (node (node (lf 18143888236565) (lf 954848891365916700) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206509461699) (lf 8486457149184428113996) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 123159932780584) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107619411) (lf 1053968771675144294) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1071957877524906022) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 1053958868151468043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795094032) (lf 8412697176895033917484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 1103473178237517846) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 10537312389) (lf 774704901304713244) (lf 10537312389) (lf 10537312389)) (node (lf 125908377182341) (lf 1053967664244621364) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 1103503967650562116) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 1035951070067343388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 7969687071156861091852) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1117019159478976552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522515988) (lf 1117018060370149476) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007269)) (node (node (lf 1695883) (lf 119855828156506) (lf 1695883) (lf 1695883)) (node (lf 1396180759362289702) (lf 9150638997438796218412) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558297154224275530) (lf 1103500666699710496) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227925)) (node (node (lf 14563860629) (lf 963856087936040988) (lf 14563860629) (lf 14563860629)) (node (lf 14564253893) (lf 1117004865827602486) (lf 14564253893) (lf 14564253893)) (node (lf 15772475619) (lf 7231754255613330292744) (lf 15772475619) (lf 15772475619)) (lf 3391821)) (node (node (lf 10805813393) (lf 1053928083168247836) (lf 10805813393) (lf 10805813393)) (node (lf 8707854109071898132620) (lf 1026937271729553492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071985919098699946) (lf 7305703363693911605260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 126453166161972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1053936877918650412) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 134702523547656) (lf 47834326425623) (lf 47834326425623)) (lf 2039929)) (node (node (lf 11879456909) (lf 1035953265466703883) (lf 11879456909) (lf 11879456909)) (node (lf 12416589985) (lf 1053954470104891444) (lf 12416589985) (lf 12416589985)) (node (lf 15101305051) (lf 1103490771497566246) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 14564139145) (lf 1053928081825644572) (lf 14564139145) (lf 14564139145)) (node (lf 14564335753) (lf 131956428636214) (lf 14564335753) (lf 14564335753)) (node (lf 65428391780423) (lf 828759097586614280) (lf 65428391780423) (lf 65428391780423)) (lf 3227993)) (node (node (lf 12013838499) (lf 3624304680) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 1117015867252473942) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 8781559987581718446100) (lf 62129856897071) (lf 62129856897071)) (lf 126452897726475)))) (node (node (node (node (lf 1138821) (lf 9328574504) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 963886874261880872) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027432081) (lf 1026940570264436826) (lf 14027432081) (lf 14027432081)) (node (lf 16175194349) (lf 7453277329477995986980) (lf 16175194349) (lf 16175194349))) (node (node (lf 95117487743109) (lf 136348502523958) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 1008922876306948140) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 1103469879568367636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 14161207443) (lf 85765396955164) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 1026940568519524404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162959) (lf 1103512762401538096) (lf 123710025162959) (lf 123710025162959)) (lf 3244337)) (node (node (lf 1946378253) (lf 8634040082585348653084) (lf 1946378253) (lf 1946378253)) (node (lf 8634004080183119200394) (lf 9150548943038434689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081639) (lf 7674512144379207122956) (lf 16712081639) (lf 16712081639)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 94561624227851) (lf 1409359877) (lf 1409359877)) (node (lf 11208507526) (lf 126458870415400) (lf 11208507526) (lf 11208507526)) (node (lf 14295916691) (lf 1080992568462671978) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 936849889374634032) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 123159664713814) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 981879285223211052) (lf 16174686353) (lf 16174686353)) (node (lf 15101272277) (lf 1103490770423824406) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 1237015) (lf 7895981168451274506268) (lf 1237015) (lf 1237015)) (node (lf 12027736546106338197510) (lf 1053968763756265524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1013431976446263456) (lf 1103503967784779846) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342661)) (node (node (lf 990879889489035404) (lf 123155772325916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130305886871749) (lf 9150548947436481200212) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407546245323) (lf 7231844329804901122060) (lf 131407546245323) (lf 131407546245323)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 3624304651) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 128651317035048) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307415701) (lf 9150666053121420951658) (lf 119311307415701) (lf 119311307415701)) (lf 8121147495)) (node (node (lf 1140957193) (lf 126458870685798) (lf 1140957193) (lf 1140957193)) (node (lf 2039993) (lf 112155286749236) (lf 2039993) (lf 2039993)) (node (lf 12765570287405265141786) (lf 134702523777060) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277079)) (node (node (lf 12416376969) (lf 1035913683047710748) (lf 12416376969) (lf 12416376969)) (node (lf 1712327) (lf 1035944469373550646) (lf 1712327) (lf 1712327)) (node (lf 15772442787) (lf 6272613635771236352008) (lf 15772442787) (lf 15772442787)) (lf 3211601)) (node (node (lf 123705863938193) (lf 94561490010152) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465227) (lf 8855491114249139077204) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 909828289194442764) (lf 15906726061) (lf 15906726061)) (lf 3539321))) (node (node (node (lf 1188972292932182022) (lf 131948911951883) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390292645) (lf 918828887084285996) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 1103496267042521096) (lf 122610110881991) (lf 122610110881991)) (lf 25233924184)) (node (node (lf 14026940553) (lf 1117018061242564708) (lf 14026940553) (lf 14026940553)) (node (lf 5033730115) (lf 963886874261880884) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 1103503965637296166) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 972878685320429704) (lf 8486421093999130017820) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1663051) (lf 1117018059967332406) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 7453367386077380771848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 8855464093750886432854) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324271) (lf 828753600967917590) (lf 69826438324271) (lf 69826438324271)) (lf 85770967105564))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555403) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 136347495333928) (lf 29139809902627) (lf 29139809902627)) (node (lf 1513254010252525584) (lf 9150666042126304673878) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 131407411994831) (lf 828753601236353050) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 9060728884) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1053936877918666796) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976631447) (lf 1103464381473275916) (lf 122609976631447) (lf 122609976631447)) (lf 1941725)) (node (node (lf 1204243) (lf 1080990361923141643) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1080980466318344244) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1103490771766001706) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 10404368998033136959498) (lf 7896161312436369653788) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 113813212455107) (lf 1080992560946430006) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911047) (lf 5534689831825006821388) (lf 16040911047) (lf 16040911047)) (lf 3211615))) (node (node (node (lf 1335431) (lf 15032713227) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206673) (lf 1080983765792981082) (lf 15101206673) (lf 15101206673)) (node (lf 16175177937) (lf 7305703377987562766374) (lf 16175177937) (lf 16175177937))) (node (node (lf 95118293049477) (lf 1035940071326973963) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 189124053770326) (lf 1103489670777962516) (lf 189124053770326) (lf 189124053770326)) (lf 3514795)) (node (node (lf 46732801122309) (lf 981870486713860124) (lf 46732801122309) (lf 46732801122309)) (node (lf 125908377182403) (lf 125359358771252) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269340878) (lf 134704671424600) (lf 123160269340878) (lf 123160269340878)) (lf 3506485)) (node (node (lf 88521223397517) (lf 8412697168098940895260) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388921925) (lf 1080987069562355788) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040037) (lf 6272568601973985820684) (lf 2040037) (lf 2040037)) (lf 3539303))) (node (node (node (lf 4630618117) (lf 123156845395979) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 136354475262072) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 117656804900950) (lf 385055) (lf 385055)) (node (lf 3691405347) (lf 1117015864433901612) (lf 3691405347) (lf 3691405347)) (node (lf 16711885013) (lf 1103472078994309146) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 10256777031044682629126) (lf 8633850931400998748188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14430036163) (lf 1117021358502264884) (lf 14430036163) (lf 14430036163)) (node (lf 6778806339) (lf 1103503968455868496) (lf 6778806339) (lf 6778806339)) (lf 3293511)) (node (node (lf 6375596059) (lf 1026906485403975708) (lf 6375596059) (lf 6375596059)) (node (lf 114912724033677) (lf 1026943874570682452) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962027) (lf 7231862344203410636812) (lf 131407411962027) (lf 131407411962027)) (lf 3391859))) (node (node (node (lf 319495) (lf 119852807651339) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 918828887084269612) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1103464381204840456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631)) (node (node (lf 3288473609) (lf 131956428824688) (lf 3288473609) (lf 3288473609)) (node (lf 11946770586) (lf 125351036895284) (lf 11946770586) (lf 11946770586)) (node (lf 122610245066907) (lf 1103500666968145956) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 14563942549) (lf 918820090991263772) (lf 14563942549) (lf 14563942549)) (node (lf 14564335813) (lf 1117010363385823286) (lf 14564335813) (lf 14564335813)) (node (lf 195719848296484) (lf 6493992579054663139336) (lf 195719848296484) (lf 195719848296484)) (lf 3375445)) (node (node (lf 15100813457) (lf 123156845396008) (lf 15100813457) (lf 15100813457)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 8781343814799604269076) (lf 15906676909) (lf 15906676909)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 1116978478555529244) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 131948911968296) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709085573325) (lf 1080987070501879898) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957436235982) (lf 828753601907441700) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1400971) (lf 15033491510) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 1008918478260371500) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068439) (lf 1103478675124649996) (lf 135804653068439) (lf 135804653068439)) (lf 210015244697694)) (node (node (lf 5570224147) (lf 1117021358502264843) (lf 5570224147) (lf 5570224147)) (node (lf 14161633475) (lf 1026938369496236084) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418591) (lf 134702523875376) (lf 69825364418591) (lf 69825364418591)) (lf 3244331)) (node (node (lf 14698111123) (lf 8634031075386093895708) (lf 14698111123) (lf 14698111123)) (node (lf 129206375243971) (lf 131949851967542) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526599) (lf 6124985642184786214924) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1080981565829988392) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1080989269927788644) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 936849888703545382) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 123159530528852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762043093) (lf 1103503964429336596) (lf 136903762043093) (lf 136903762043093)) (lf 3211529)) (node (node (lf 10537312403) (lf 1080949679992406044) (lf 10537312403) (lf 10537312403)) (node (lf 14295801989) (lf 136354475212852) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 1103492972534120516) (lf 123710025179345) (lf 123710025179345)) (lf 3424567)) (node (node (lf 88521223348365) (lf 9150566931048665137180) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104460) (lf 1026932873683042380) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076604459) (lf 7231817308207136849932) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 1080958476085461003) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508168) (lf 125352782102568) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 46734814781461) (lf 1053967665586847844) (lf 46734814781461) (lf 46734814781461)) (lf 1728691)) (node (node (lf 1187979) (lf 1053962166686400523) (lf 1187979) (lf 1187979)) (node (lf 3557072917) (lf 1026915281496997932) (lf 3557072917) (lf 3557072917)) (node (lf 2040025) (lf 1103478676466827296) (lf 2040025) (lf 2040025)) (lf 3326223)) (node (node (lf 10805764245) (lf 85765531271196) (lf 10805764245) (lf 10805764245)) (node (lf 127008023044291) (lf 136347898544180) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 1297054836638056464) (lf 1035913684658733084) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 130305886822541) (lf 1117015867118256212) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458690218) (lf 7674593209172499939340) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3252619))) (node (node (node (lf 1368199) (lf 125353386082356) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 123156845461548) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 1103473177297993736) (lf 52232775720983) (lf 52232775720983)) (lf 16712130791)) (node (node (lf 5436219409) (lf 136354475368568) (lf 5436219409) (lf 5436219409)) (node (lf 1515697) (lf 8456159284) (lf 1515697) (lf 1515697)) (node (lf 999920078253867162) (lf 1103478676869480486) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244321)) (node (node (lf 12416458889) (lf 123155771736092) (lf 12416458889) (lf 12416458889)) (node (lf 14564237449) (lf 125359358771254) (lf 14564237449) (lf 14564237449)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490133)) (node (node (lf 2886000675) (lf 1080958476085461032) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 1035951073959657558) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 828753600833699860) (lf 62129856929895) (lf 62129856929895)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 94560953106443) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1080976068271767592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 132506252353743) (lf 8634103167064992415834) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713616) (lf 7453250307880231714852) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81000833945388945089052676) (lf 128651921014838) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 918828890439909420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 1103496267310956556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 14161191059) (lf 136348502573176) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 1117010363385823284) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913288357382309134366) (lf 1103496269726875696) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522861)) (node (node (lf 18143888236557) (lf 1008923974744850460) (lf 18143888236557) (lf 18143888236557)) (node (lf 129207314800843) (lf 9150539935839179931724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175128805) (lf 7231790286609372577804) (lf 16175128805) (lf 16175128805)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 9060728872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1026940568519524392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 1080990369439416422) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7969903258232626429990) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 1080980466318344203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 8634058105779951190060) (lf 11879686289) (lf 11879686289)) (node (lf 15101272279) (lf 1103478675795738646) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 14295474325) (lf 774704901438930972) (lf 14295474325) (lf 14295474325)) (node (lf 8412670172895966150788) (lf 1080989262411497524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 1103512763743715396) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178821)) (node (node (lf 990879889489084564) (lf 1053965468576858140) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 121510062301387) (lf 1117004866230616140) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630361895557480490) (lf 8781343810401557757964) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 94567060717612) (lf 11074117765) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 126452293746728) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007253)) (node (node (lf 1695879) (lf 119855223881739) (lf 1695879) (lf 1695879)) (node (lf 1396180759362289686) (lf 1053936879261270060) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1558297154224275482) (lf 1103473179177041956) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 10805764233) (lf 981870486713958428) (lf 10805764233) (lf 10805764233)) (node (lf 1630405) (lf 112158642372662) (lf 1630405) (lf 1630405)) (node (lf 15504007363) (lf 7453115184498247565320) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 1319069) (lf 9150666010240467468316) (lf 1319069) (lf 1319069)) (node (lf 8707854107422429315212) (lf 8634112170965712289876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 7453277316283856453644) (lf 16175177963) (lf 16175177963)) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 128651921014836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288702989) (lf 1080958476085526572) (lf 3288702989) (lf 3288702989)) (node (lf 52232641372183) (lf 1103489669972656136) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161176)) (node (node (lf 14026940557) (lf 1053967664244621323) (lf 14026940557) (lf 14026940557)) (node (lf 12349472928) (lf 1080976068271767604) (lf 12349472928) (lf 12349472928)) (node (lf 14832853205) (lf 1103492970520854566) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 972865490509791368) (lf 1080949679992520732) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1712265) (lf 136354475212854) (lf 1712265) (lf 1712265)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 15235063971) (lf 112155286732840) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 123159664640086) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 8781650059574266019860) (lf 69826572574799) (lf 69826572574799)) (lf 85770966990876)))) (node (node (node (node (lf 1204357) (lf 112155286634507) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 123159530078248) (lf 94569074278532) (lf 94569074278532)) (node (lf 132506252353741) (lf 8855473103149164445786) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 8781559996377811468324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112709673787525) (lf 136347495350283) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1103472078591655956) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 14161240211) (lf 85765531172892) (lf 14161240211) (lf 14161240211)) (node (lf 13758931139) (lf 1035947767908483124) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099727) (lf 134703329247300) (lf 122610245099727) (lf 122610245099727)) (lf 3309873)) (node (node (lf 18143888187405) (lf 8855401011470265925660) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634058124478226456714) (lf 9150566957436944203852) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974503) (lf 7969660049559096819724) (lf 1974503) (lf 1974503)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 128657893703720) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698602707) (lf 1117021365481701482) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 8781541988576371720240) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 123159664746582) (lf 647185) (lf 647185)) (node (lf 131953275011216) (lf 1026943871886327852) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930389) (lf 1103492969447112726) (lf 136904298930389) (lf 136904298930389)) (lf 3260685)) (node (node (lf 47830836371475) (lf 8043555121041219354652) (lf 47830836371475) (lf 47830836371475)) (node (lf 12027736550504384708614) (lf 1080990361923141684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013430876934635680) (lf 1103512763877933126) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439)) (node (node (lf 2214846491) (lf 8486529180390187106332) (lf 2214846491) (lf 2214846491)) (node (lf 112713566560397) (lf 8486484175180238897236) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245291) (lf 7453205258689818394636) (lf 131407546245291) (lf 131407546245291)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 112155286732811) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1117024657037197352) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 1117021358905032810) (lf 121510330671253) (lf 121510330671253)) (lf 8121147479)) (node (node (lf 2214731789) (lf 126458870415371) (lf 2214731789) (lf 2214731789)) (node (lf 1466539) (lf 116553870131252) (lf 1466539) (lf 1466539)) (node (lf 122610379350219) (lf 1103489671851704356) (lf 122610379350219) (lf 122610379350219)) (lf 3326231)) (node (node (lf 14563860617) (lf 1053928081825628188) (lf 14563860617) (lf 14563860617)) (node (lf 14027382921) (lf 1053958868151468086) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 15100813469) (lf 94561624227880) (lf 15100813469) (lf 15100813469)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 936849886958714892) (lf 16175177957) (lf 16175177957)) (lf 3187075))) (node (node (node (lf 1187977) (lf 131950724382772) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 954857684640120876) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653084887) (lf 1103500665089097736) (lf 135804653084887) (lf 135804653084887)) (lf 16711884985)) (node (node (lf 11879587985) (lf 125353386295396) (lf 11879587985) (lf 11879587985)) (node (lf 5033746499) (lf 123159530078260) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 1103512761730449446) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 972878685320413320) (lf 8633995046589074866204) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 58829979623499) (lf 125352782102582) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 7674728314962298044424) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 12013887651) (lf 15032811560) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 9150611998930776129622) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 999900282413105174) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85765531074571))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514123) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 8456142888) (lf 55528894275619) (lf 55528894275619)) (node (lf 12396716465226540220432) (lf 1026943874973335642) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131957436268774) (lf 999900282681540634) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 614411) (lf 8456142859) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1080958476085542956) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1103466580496564236) (lf 118211661586583) (lf 118211661586583)) (lf 16376496348)) (node (node (lf 1543675923) (lf 1117019159478976523) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 1117009263874179124) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 1103492970789290026) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522857)) (node (node (lf 10537361555) (lf 1008922875233206300) (lf 10537361555) (lf 10537361555)) (node (lf 120410416455883) (lf 1117021358502264886) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 5682263784414951669772) (lf 16040911015) (lf 16040911015)) (lf 3244383))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 116556688949288) (lf 125355869642884) (lf 125355869642884)) (node (lf 16174948497) (lf 1117012562812010586) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 882806693175001126) (lf 16175177905) (lf 16175177905))) (node (node (lf 112710479093893) (lf 1053954470104891403) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365801) (lf 954857687458938924) (lf 26941189365801) (lf 26941189365801)) (node (lf 189124053770324) (lf 1103490770289606676) (lf 189124053770324) (lf 189124053770324)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 123155771621404) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14295867589) (lf 126458870415412) (lf 14295867589) (lf 14295867589)) (node (lf 122610177982670) (lf 134705074077790) (lf 122610177982670) (lf 122610177982670)) (lf 3522869)) (node (node (lf 121506840682651) (lf 8486484144393913319452) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535388921869) (lf 1117015866581385292) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040049) (lf 6493929530858903093260) (lf 2040049) (lf 2040049)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 1026915279751708683) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1053967664244621352) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 9150621013826612281444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023603)) (node (node (lf 647199) (lf 123159932780555) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 123156846067756) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 1103475377529241626) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 10256777044239291965446) (lf 8855211860285916020764) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14430101703) (lf 128651317035060) (lf 14430101703) (lf 14430101703)) (node (lf 7181492323) (lf 1103512764549021776) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 6375596055) (lf 8634112140179386712092) (lf 6375596055) (lf 6375596055)) (node (lf 121510062301325) (lf 1035951073825439828) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411765419) (lf 7453223273088327909388) (lf 131407411765419) (lf 131407411765419)) (lf 3424627))) (node (node (node (lf 581639) (lf 15033491508) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 954857684640104492) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834291348) (lf 1103466580228128776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986798679)) (node (node (lf 5435957257) (lf 131956428636171) (lf 5435957257) (lf 5435957257)) (node (lf 434221) (lf 126450682740788) (lf 434221) (lf 434221)) (node (lf 122610245001371) (lf 1103503965503078436) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)) (node (node (lf 12416360585) (lf 954848888547098652) (lf 12416360585) (lf 12416360585)) (node (lf 1712325) (lf 117656200593462) (lf 1712325) (lf 1712325)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 6125039689778361270292) (lf 15906480301) (lf 15906480301)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 1116978477548142603) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 963882476215304232) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178595533) (lf 1117015867520909402) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407344877774) (lf 7231871364596804927524) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1663115) (lf 125353386082358) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 8633995055385167888428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804116066455) (lf 134702523580428) (lf 135804116066455) (lf 135804116066455)) (lf 210015244632158)) (node (node (lf 10134659219) (lf 128651317035019) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 1035945568885194804) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357382577635406) (lf 1103489672657010736) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3309867)) (node (node (lf 981870491076804746) (lf 8855392004271011168284) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 129207314784459) (lf 136347898544182) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 1335443) (lf 131950455947304) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 1117010363385823272) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839167571) (lf 1117018066946818148) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 1026937269984591883) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494582086001678942224) (lf 8486466138791496826924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384981) (lf 1103469879702585366) (lf 14564384981) (lf 14564384981)) (lf 3227913)) (node (node (lf 14295408787) (lf 1116978477548240924) (lf 14295408787) (lf 14295408787)) (node (lf 15369543813) (lf 15033417780) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179297) (lf 1103496271069052996) (lf 123710025179297) (lf 123710025179297)) (lf 3522871)) (node (node (lf 121506840682637) (lf 981870489130188828) (lf 121506840682637) (lf 121506840682637)) (node (lf 1495237412451287052) (lf 9150639015030982262860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 7305604284502109274124) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539))) (node (node (node (lf 11074084997) (lf 1116987274648551468) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1053968763756265512) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 9150666049822886068324) (lf 48933972254741) (lf 48933972254741)) (lf 1108019663920054450)) (node (node (lf 1187975) (lf 1080983764853276683) (lf 1187975) (lf 1187975)) (node (lf 1387137825643986964) (lf 9150620983040286703660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 134702523744288) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 10134659209) (lf 918820090991247388) (lf 10134659209) (lf 10134659209)) (node (lf 8486466157489704943750) (lf 123158993141814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 5903588682303826657288) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 158331889238032) (lf 8855491083462813499420) (lf 158331889238032) (lf 158331889238032)) (node (lf 8707854109071898132676) (lf 123159530422356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 7453250294686092181516) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375481))) (node (node (node (lf 1630343) (lf 125351036878859) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 1026915279751774252) (lf 3020251149) (lf 3020251149)) (node (lf 48934106488855) (lf 1103475376321282056) (lf 48934106488855) (lf 48934106488855)) (lf 16712130775)) (node (node (lf 9731940489) (lf 15033491582) (lf 9731940489) (lf 9731940489)) (node (lf 1515681) (lf 123158993141812) (lf 1515681) (lf 1515681)) (node (lf 999920078253801626) (lf 134702523793446) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277089)) (node (node (lf 14563942537) (lf 1026906483658768412) (lf 14563942537) (lf 14563942537)) (node (lf 1613961) (lf 126458870415414) (lf 1613961) (lf 1613961)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 1053965472469172310) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 882806691967041556) (lf 69826572574827) (lf 69826572574827)) (lf 9060024331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 1117004865827602472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15101206733) (lf 8855464095949909688410) (lf 15101206733) (lf 15101206733)) (node (lf 202317723713584) (lf 828759099465662500) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017446539126980612) (lf 131950455947318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 7896161321232462676012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 1103512759985618956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 10403111059) (lf 136347898544139) (lf 10403111059) (lf 10403111059)) (node (lf 11953868503918561476612) (lf 117656200593460) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195735) (lf 1103500667773452336) (lf 123710025195735) (lf 123710025195735)) (lf 3178801)) (node (node (lf 15944730714125) (lf 8412679153700431380508) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314768067) (lf 1008923977966075980) (lf 129207314768067) (lf 129207314768067)) (node (lf 16711999717) (lf 7305577262904345001996) (lf 16711999717) (lf 16711999717)) (lf 3457381))) (node (node (node (lf 1089541) (lf 94561490010123) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1117012562409111592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698586323) (lf 1117019166458445926) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 8781559997477323096102) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 116557293273172) (lf 139275) (lf 139275)) (node (lf 16174686381) (lf 8855419034664868462636) (lf 16174686381) (lf 16174686381)) (node (lf 1777879) (lf 134702523662358) (lf 1777879) (lf 1777879)) (lf 3178765)) (node (node (lf 14295408773) (lf 7527046286976412385308) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 1117018059967332404) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1103496271203270726) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195205)) (node (node (lf 990879889489084556) (lf 1080987066341130268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912724082829) (lf 1008923978502946900) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 6125039685380314759180) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 94566456066059) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1080992560946429992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023543)) (node (node (lf 113259362467974) (lf 125359359058020) (lf 113259362467974) (lf 113259362467974)) (node (lf 11437512780695877238806) (lf 9150666019036560490540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 1103475378200330276) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)) (node (node (lf 12416458903) (lf 123155771719708) (lf 12416458903) (lf 12416458903)) (node (lf 13356277897) (lf 123159530078262) (lf 13356277897) (lf 13356277897)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 15100813469) (lf 1080949680932519964) (lf 15100813469) (lf 15100813469)) (node (lf 8707854109071898083468) (lf 8855473099850629562452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726117) (lf 7674638245168773726220) (lf 15906726117) (lf 15906726117)) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 128649974415371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020201997) (lf 1116987273641361452) (lf 3020201997) (lf 3020201997)) (node (lf 65426780905495) (lf 1103490769484300296) (lf 65426780905495) (lf 65426780905495)) (lf 25233924214)) (node (node (lf 10805715081) (lf 1080989262411497483) (lf 10805715081) (lf 10805715081)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1103496269055787046) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 972878685320429716) (lf 1116978477548355612) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1777801) (lf 15033417782) (lf 1777801) (lf 1777801)) (node (lf 65427854647335) (lf 7453277314084833198088) (lf 65427854647335) (lf 65427854647335)) (lf 3342681)) (node (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 8486529212276024311894) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574767) (lf 828747003898052630) (lf 69826572574767) (lf 69826572574767)) (lf 774704900767711243)))) (node (node (node (node (lf 1335429) (lf 116557292929064) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 1026937269984591912) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085556881) (lf 8855491117547673960538) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107185) (lf 8781623046772594769956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95118293082253) (lf 136348770959414) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 1103473178103300116) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 918820090991149084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295802051) (lf 1080983764853276724) (lf 14295802051) (lf 14295802051)) (node (lf 1008928926708973774) (lf 134703463465030) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326257)) (node (node (lf 2214830093) (lf 9150548916650155622428) (lf 2214830093) (lf 2214830093)) (node (lf 8634058123378647646346) (lf 1026943874033811532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040039) (lf 8191020978444014092300) (lf 2040039) (lf 2040039)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 954857684640038923) (lf 4630585349) (lf 4630585349)) (node (lf 15436406918) (lf 131956428636200) (lf 15436406918) (lf 15436406918)) (node (lf 14430134467) (lf 128657893867626) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7969903263730184568880) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 1035945568885194763) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 1035951071141085228) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1103496267982045206) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 47832446984211) (lf 1008900885000323100) (lf 47832446984211) (lf 47832446984211)) (node (lf 12027736550504854511622) (lf 1117019159478976564) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 1103496271471706186) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 2214846487) (lf 8634103132980131954716) (lf 2214846487) (lf 2214846487)) (node (lf 121509793849485) (lf 8855419056655101018196) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900334251) (lf 7969714092754625363980) (lf 130307900334251) (lf 130307900334251)) (lf 3457393))) (node (node (node (lf 1105927) (lf 112159514787892) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 131949851967528) (lf 15771984035) (lf 15771984035)) (node (lf 9003002018649834406084) (lf 1117024657439916144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147447)) (node (node (lf 3288473613) (lf 126458870718566) (lf 3288473613) (lf 3288473613)) (node (lf 1466523) (lf 117653515976756) (lf 1466523) (lf 1466523)) (node (lf 122610379350171) (lf 1103490771363348516) (lf 122610379350171) (lf 122610379350171)) (lf 3162395)) (node (node (lf 14564139159) (lf 1080949679992504348) (lf 14564139159) (lf 14564139159)) (node (lf 1777863) (lf 1117009263874179126) (lf 1777863) (lf 1777863)) (node (lf 195719848542276) (lf 7453205256490795139080) (lf 195719848542276) (lf 195719848542276)) (lf 3260753)) (node (node (lf 1319057) (lf 918828887084204072) (lf 1319057) (lf 1319057)) (node (lf 6376005711) (lf 1053958869493825620) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 6125012668180596998164) (lf 16175177933) (lf 16175177933)) (lf 3219847))) (node (node (node (lf 1138699) (lf 136348502523956) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 981879282806997036) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610110881943) (lf 1103503963624030216) (lf 122610110881943) (lf 122610110881943)) (lf 1121531563521802424)) (node (node (lf 14027071633) (lf 125352782102539) (lf 14027071633) (lf 14027071633)) (node (lf 5570617411) (lf 1026937269984591924) (lf 5570617411) (lf 5570617411)) (node (lf 15101304989) (lf 1103478677137915946) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 1269787) (lf 8855355975473992138780) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 1080990361923141686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911075) (lf 7674755336560062316552) (lf 16040911075) (lf 16040911075)) (lf 3473755)) (node (node (lf 15235113123) (lf 125351036878888) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1026938371241181270) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 6125039693076896153626) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 918820095219302428))))))
set_option maxRecDepth 524288 in
private def p32402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e763f287a68f1b1f943ce47318e621e323bbc7310eed1d8e39887628e771cc439d478b8f161eda37ac78b0de91e263da87888eeb1ed43ba46ef8f6a1bba34ac7df0d291cde3ef87368de71f7c37946398f9618e23e1c7c90c711a663e18638802f1a6400b46978d2e005a34ac695002d1a4634880169e57038c0308f2a9de3042c0318ef09d6f140c75b4ecb8cde3b2a1ccc08f073102d604480b481630224058439b811e0e6a1cfc08f073d08f6036823c847f01b411f4261811a0982230c65508c1052e035814a815f022405740ad811202b2059c089016515b6329856c88cf195423344638caa118a22fc65508bd119632a84648cff194433f411d811604720c7c08b031d090603682409e573cac0394f878ab200d2780c5e30d0d1c2e780870a9f0b179c1e74e718a6239c236fc10b0386020c35587dd0dbe06021a7c06f069d3e0e2918525087a13c27c0c5db05251d3e398874e9eff10641e74f7d8fba1b7a7bdc08101be09cc02180929ef3022c7b24f778c460af27bac20d1cb53dce0f78f5f80da3d7a7b8c03306693dbe0f782229edb0d2c24b46c987fa164a065c6c901953dae25a853c9ed3132429e4f6782020fc406b4f6582023d8e1f980d69ec3184c2034f5f8b0e08f27aec73d0d553d6e03080870d3a3d1a7acc6e10e7d3d5e26485349eab1f143cf4f539e46073a7a8c1010d853bf639f874b8fbe1d2a361c08d01ad0e76047839c80ef018406586c30fba1aac03b8007044d0ae615c80d694bf018452f474181963bf40a246c781961b0c36387dd0f9a1aac3a08a5f80ea002419c43a1811e0e82528ca5114ae17e452f4f4f9e2a073a7a6c3f30a4d3d2e01c80969e931abc3864f4787b6018417e833a9e8b018419d46cd8d9a032a7a1c06102893d0608781389e7f16541114f3d8d5e1d7279dc6c30195089e11382348f8b1f843e286389e731abc38d4f379dae01ea79ac6d90dc51c3e3c5870e8e731f3439c4f3383e20a4a3a3c7310e8d3cc602a82811e5f07c410e46c58d8a032a734c0cb1cd21012796c0cb081239a673486c29e573c540e54f2980c2036c04980751e4f1abc35d4f2588621142128c08504a11c163eb87c10e0a092a791c6d90dd93c863b187310d811afe387878b0d7d3c1604480f3050e3c1278fc1e30a793c763e087048dcb032c37280749e371f9c3bdc7e10ef51f4e3ea87d28d971b2c06547678fc21d9a76ac0f11da91b4636887df0d593c661fa80d69e2f1004291469f81de1a7a384c7dd0e111bee3e686fa9e2b1bb4357c7cd0d5d1ae63ef86b88e2f1c5c1574f139c9a1e42788c5611dc318e477087909e0b01540564efb8fbe1c2a37fc1dd05e91bde0328f048d3f022402580ac8d3b1d1c065869f0d991a4e37b86ff0d261a7435587451df53c3e36380ca9df73bec03b4f0d85f2032c19d86c71e171f343a04f098dfe1e2c3a24f0787f2149a782c1ed04693c0e17e847506813c063ef87189dff023c1f780d68d371a6c06546d98f9a1b6277ec6d90f9a1b1a34dc69b0d911c7634e871c9df7002419d4ef980aa087277bc5f914e13b5604481ad1da91b563ee86d49deb018c01e80e31de701cc76bc0cb0dcb3b5c355423b80da08ea36dc7b50dc91a6e34d86db02853b9e77386f69de3070c0a14eef8b32088a776c7dd0ded1b863ef86e08e7b1f7439e4eeb8dd20732774c6d51dcf1f743554ee58dd63b8e3ef86d09dc31f943e14e77811e39da76fc69d0dfd3b762d78edb8fce1ea63f087a89db3054417a42278dfe032c34e86ca843f087c00f82268e2f032c38b8ed78fba1b0a76ac05301593b4e03681ef04751efe3f586170d471a8c3df4ed18cb23b0c3454ecf804200cc10e4e4f8cb2393a3f1c6590ced1aa63f186a91d9b1f3c33b472f8caa0c9c280845e8d4f1a9c3974ecb8caa12b433f4ec983f207ec32747d98a0a3a62352c4530eda19e435287d89d873b0c3f14ec78cb21a32762c7d10e431f843904ec38d521f3c33c4ec18cb219e275fce7900693af63b484529d7707c402a82209d73199434647298fca1ca275bc1d31d6b04d40da4eb38caa10d42578503026a1182758c2e912813abe21884529d5b13dc3434eab92820ba45374ea985823a9e11882d28f8f1f1c31c4ea5884218aa3b4c7d50ed13a8e3b287798fca1de2750c7790fca1f3a74fc1dd0a791a86350872d05a93a7615d80d69d37141405081db036d3a660ec80a1036d3a5e31e8e5e9d2b176427b838f079d3a4e34486150fc61f943dc4e91885e1142747c1f303e20b92746c2e51d1702340f882609d13122c241811e89330c2c24c4e87811e0fdc18583a09d0b0ff4245851e9d070024002800107ba11bc19c81451d031d0c73fc7b50db516062c085890c9d39f624685209cf7034c06a80349cf307cc0fa864e9cef0fe41d04e758802035a739c4fd07a539c61f9851e8f071f743c14e6f89fa0f5a736c5e70d0d39ae202873d1cd31f743ac4499811e0fdc1cc4493893219142494e678a521a1a732c3510925398604783051cc1398e1f985229cc30ecc1f783989cbf14143434e5d86fa16ca72dc6770ac239663e887938fc21e4a72bc5e71cab13f43434e5386fa1362728c411084a035a727c6770d161f3c726c7e50fc5047608e818e97e32f2c24f8bf09c97197c33c4e49887210ec01a424183ee0902723c2310495) (ReplayFast.packedGroup 6 0x417c815502f8fe6241c328902f0d0d41862ea8686a07b0b6c33f503b8bca1a1a816c55f1fe31e3c3d54ebd8bb61a1a45fc0f50161201e27a843708c11fce3f987d11d791fce83088f30f521fcc81389028fe71ea4403901f0ef6020c04388dd207a1a1c31f86550fe640ea403c77b100e40f446e4807900e2372438c7670f26157c3198450900f41844798753100e021c0408871114a22fc4588315075d22fe3bd904509761182438d06111e61ea43bd8793100e24240418087205a21c4458904508ca118418984a90abe22fc29f86331fe2232c1c785cb09d614643064ff18a16136a438c77b0106021c80d88cb071e3fc418988709fe3021c3bd80832036232c7f888bf093e41be217876708a141b621b8464a0c33af43e887a920da242404380850bba175c8308904a0db3af43e8877b11ba40f4835c6530d0d41a621a8462a0cb0cac2335063884614f2818c5090d1140a621a84609d7b1f8c4844871882e3a52424c3310ad9201e81a8849100e232c46e81210106021c27f81dd0d0e195432988b111e6406c2188ebd0efa12743b4853d08aa105c18a88a49093201c46588dd205e24148128685121219640418087010a176c48185ef20be1eac3d787a90fa61e043dd906509ad201e40390292061201e83188dd09e61a1c3f9c4f30fe601fc041808110e20ba417388071092062c2768c870a32027c06b506784ba0b92814c8dd09e6242432c8087010a40a448185ef20be1eac3d387a90fa61fac3dd868920cb142430a86750806127429a50638242242432c842d086e10f445888bf093e1a92830c90320bf17bc2d9505d8a9a172a82dc6410d0d416627b838f09d541160418087085a10dc8224ebd8106021c80d84311d7a1df282bc6590f9e3934346505586520f5a829c7d10cf141463298f00a09f13e4826c18b09d9412e21b84eaa093021c04285b2a08f18ec343504589b2232a821c1db01ad410609a8460a07f12ec29a503d8106021c27984fb2077232c80d88b0a07309742e6503782d606d281ac80705d221c2819c2b70c5540c6482902f8bc24092816c5d90bc6240c81388f2a057240c814c5db2049409e04380852039409642482e710e1408e3e987aaa0430fcc21480d6a03f021c04285dd0baa23cc481901d8a8616d280dc43109b1406603287451e163b7c787800d0469405e04480f101ad405600e821ca02713dc2784f559eaa15ea808c057015d39be1ce83a1060a39ba807c0590445403635c873ea017039c06d80e51bad402619d90079eba01ca802c0ff1ec5400e0ce8092a003194c1114fff81be0ea402280969ffb13fc0dd4ffb807e0cec6decf5d00e9357e7fd8d5f01b636f27fdc0e301ba35527fcc04b015d1396272811c9fef034430685530c153fd6264853a9f53024c7d481cc9fe715a419a836b09ea11827f8c43d09e6145c2754fef829611fc0be4f29853e07b47944fed81c201141d580969f4b175c7d24feb8d5601ca7f4c03d00e53e1e2ad8f868b1f00c40898115069e16362c6858f0c9d3f9e2808fe58caa1a1a7f1c5030d0d3f8677382349fbf091403c43c985160f227eec77d09a53f6e21884d28f8f00e43e34fd98d6201d27ebc19503953f560e58fa19f421bb27e9c3df0e913e2e14f8f8a9fa300e41d58fcf80ea3f3679380949f971ad47e4c76308113f1e01c80749f8b17642e84fc38daa3baa7e0c06b01ad3efe26781849f7b09447d0870c9f7700f403a4fb98bbe397a7dbc60d0c163ed62a985d09f6712ac21a872e9f630be419c4faf8c06035a7d6c10f02953eae0358f189f531ae43754fa7880218327d2c54d0ba13e8e2ea85d09f431abc03a4f9f875602527cec585069d005e0a28e7f002d0f1e3128686836303d40d883c7015d3e6e32886869e4711b40e68f2302893e663a48eea9f2f113c0944f959d1e08727c9c19102713e2e0f68f8a9f230a343434f8f9cf20892781c0e51e053e3676f86b300f53e2e38482569f130be419d43c9879202c27b3c75908093d862ec86869eb71aac03a4f4b81261f9435d4f458d5e01ea7a1c6ab00f53cee07a83c501613ca604986bf04a506be0d7868686130c24183864e879b015414683cd01613c260e287489e07184c1f084069deb039414c803d04ca07ac129870d0fcb1abc03946f98df23bec12b47e19e120cea113c065044d1f7e0768f608fbb0f8c7ad469380ce1a4a3eac1bf1de91f3607384048f970f7c20447c987ca3c0a3e3c0811e511f060378f668f6f06fc7a147b587ba3d123d6c0811e9501ce030807280f3018403c407580c201d203dc06100f506060418180812f020404b4255810a0952129c08504a5060e0418182830b020c0c2433d80ce0cf219dc0670675024e04080928703021c1c0433980ce0ce21a0c06706810cfe033833e846f019411b423980ca08e211ac065046905160318144828f018c0a3414380c6050a1bfc08706fd025604080948133020404c4257810a095a1c1c08707051e863ea87c68f2b1f543d0472d8faa1cb2381c7d50e051e3e3ea87948ea71f843a947118fc21c4234bc7cd0d2d1dce3e687728da71f3436947498fba3cea348c7dd0d211cce3ee87488e4f1ccc39347158e661c52383c7330e0d1e063c787808edb1e3c3b647578f1e1d5a3d3c7c10f591e8e3e087a28eab1f043aa47978f821e5a34cc7e50d31)) (q (ReplayFast.packedGroup 6 0xe47a54ff981de3fe28e3c93712820c5449c51c584f6470e2b491c183e208828dfc43709d9155e2ab80349d87196476151bd85f60e941bf51bb83ee09827a5c0db1e9546e60d1811ca36f161c11f51b587f2139c29151b38bb215641c685caa36346c48d98933041a25028d9c209041625628d8c9191252083c48d51af84ba0a428d6c5f10d161fa4396879505a618d42bd4f359e6a06128d5c05701591a76041806708d6071434e8fb0a24f196c2a091270ced46068c08676a2a715d48a951a98a0a06ea8d3c0d50c36182a8d2c1a5015d468e2f186531ca93b0e7618688a3433b7c11a519f899e147a8cec4e7031d466e0df80e90e8142ee10e856c8e1f094438790ba9b6706740c98db2a333071c23a8144a32f13dc1e95195833a037404a519380d605d28c8c273012d463e3eb867a8af317c42bc518d8cba19e28c5c1ed044d1bde14f86f6a313415c3f151878bc21a1a8c2c1bf039d35c613482731ac535966a88d6504da35c26bfcd7f0752355a8c1c67523031a643e7400b8e863c2c73f8f0f001605128bfc6490c86125a406c87f05d220328bec6590d1145ee2f380ab07ad45ce06a802722e545e617e837ea15f070c857517789ea1a1a8bac84f10fe083c47c51738bbe17541cd5009802a001c8045171807e01d418c87370d5945be2a0855ea2db1aac39e8338a01b403404a51678582459a7fdc2f91ff545ae79c82aea2d3140473651678a8223cc3348ee0a2cb1cdc18b516389f2062c0da516189f21a1a70bc247048a385a8afc02504453ab62f38eaca2bb13841cc515b803e08ea8acc6b10e86297a349c6930469455e324864d040145560f49153854608d28a8c33b019208d28a7c4050fcb1f943ae514d8042009c01680331c92118a3a6c7390e99452e2c590b8a29303443075147877a45161828398a2870a7406f8f0ea2833b2411d513f815a397c058513d89a2061289dc0f1034a02b289cc30f0c9d44de273849884730a7c11c51358236121c0a545c38b86193a899c4b10a6a423472841e583ca107c29c45c387f6170c187839aa263107c897d043224144b63d3877ea25701ac034886d83c605d2413d12b104e0824436512b841e082c40b512980da08f401580d6a24f1f443c9855ea24b18d416751238a86157a890c4ff0a713b1689087970ac218b431a86771d8a0b3a890c7230fae0b3c3188676a23f18cc2268562a23b1a1488dc1b7036a014c05851198eae1e6288bc5ef222b150c816d02d0b5d444e2f7909b2223150c3c8879d0b5d443e2f685470b5d44362f380ab0525442e190832f0069442625f88069f6b023c0468fb4a20f0a9430b47078f361c1c12551059c4238ac2d68e32a20714fc72d5101898a19fa7f0cfe100e543fe10585649eab08c47aa50fd811e022c27c84ee9eef3ddc17a50fb8966430286bc4fd21ad43e60f18176a1ef078c17a50f5882e14f2879ce4d0d15439604780890bb24392878c3150c7243be3b68450a1db14141e950eb8ba2174c2ea860ca1d317ac34550e7896e125286bc5df21ad439620b83d2a1c7022400d808d0056088c14a428f81120234149828f0bca431a870c4bb08bd4326044808d056e432286fc6850525437632f8676a1b719c47b650d989f612a481450d7811e022420e83d2a1ab150c2b050d386fa16ba868c37d09a54336047808b09ea4332867c37d0b69433621b84f0a1971a140db457f8afe193a864c5e10525431e00d802b04451f6e3ed86768d431a843f447db8d4e1f6a862c03900ea3c9c3d650c38112022c27f81d7036d4306337867ea17f1e843f444b98cde12e433f4dbf832e36fa85ec057016142ee04282990d9542e60f7823ca16f3bf41c14307860e10d42cc8334a16b14bc29250b3820210aa858c575067d42be0858740a15b021c1f287489a9f037c0748d4e842709140f48212a15703cc13e80b0a153198434550a781fa035a852c5431cb5428e21884d4a143159484fce590ced4236035908ca13b10f4826509b8a86158a84cc6c301ae022c1725097874e0e946ca5023a04616c284ac61721271a8c3eb509185fa0f8c847cdbd06713c6e78d84d4a11b01bc249508b81fe03c46cd42d987ba401c19f42d185a218c416c508980720e9c04a508789a20dfa842c10b0301420e07280749f2f011c7cb50819d0e126483fc5d90b9941f60738074a0f7113c2504ef584923bd2368c44f0da201d283cc1070216361a368c6d1025141de7e58074a0eb00ec03a474180c61d027a4cf4904a141ce0f5826d04a14116068860aa06b0ad42f380a305251c2e14c82ad0e160942817c29903d60994129502b822e052a3f6c7810fda1dfc3d385ef0b5e18b4344501f85163c4607980b09213141405581ba920f132429b490392060bd2482c5f10c2d240e7b2853c91e715042b048dd8a823c42465c4fb0d0d22c627d845e8fe71fcc81a48a58bde1a2a3f9c7f3114a1ebc458901f120922c645287af0fe6242404380852055229646e84ff120623cc4658083010e02043ab8781203622c4822872f08be229418983ae8fe71fcc48388dd204b13fc7cd49038fe6133448348f38fe6241c27c86510d0e240c47985e52049240e817890509f224240438085204a176c2f38903114a417c3d787570fe6241c0438081075e237418983151162131c838c43708bd40be27c902ea057) (ReplayFast.packedGroup 6 0x23461ce839b061a4132455c4db0ea21ff445a88aa919f087c40a8dc0918f007c130481d8aea1a4a142c4db0ea21ff446388cf01ea1a1407885390eaa0a1440e48cf8eaa0a1441e87b1074602c402980b3217a1a1404180870bba0b9c423828b204e21043d7878109b2406c2168465107d0a2e0c584ee850b1ec43428681016e030405f80870102021413185e50bc23e44145828511ee385471c88cda04e08343d782af0eae1c7c7e483ac918f136c3a887fd0f620e8c46380d1073a0e6c01088cd1052230c05a48cd8bc2027c174880a918f1ec41d188b5016602c400f8021073e0984461c6851183062c276864d05c9205640a820d0412211a45ac7550f62021c04085e50bc223dc81387af0eae0ebc1d68315080622d442688e68eab0b9c3aa484d8d0a40fa414c0d104c200cc1cd47fd8ea2136c28487fc902b20a41078814907720ec6b582471c3520ee12182451aed20962ba85930fe51ff617482e70eaa1ff440585e10fed1ff63d886850106021c0408825109a177442390270f5e1d5c3c083af09ae0c4c18a88410ffa20fa412c7b10d0a020c04380810bca178447b90270f5e1d5c3c083af09ae0c4c18a88cf116a1ff621b877f826a11923aac90b0bc2212a3a8c4db0106021c3fe88c30a1220ec3aa84d7119a1dfc3a88e4d104a142428b890f1182198c346477f8ffa021c3d886850102231a3aac7fd0f621a1404380810efe1d54463c3ad104a100c264853d03ba231a41dc8c309b6176c28482e711a21d44726883b1d72215a468c7fd10c6176c3d8808701020ebc4688315107d234604380810f620eb420183af06261ff441285db0d0a020c04284bb0a7a119c4588ed5086e46e46d885c11b55230e26d87fd11862092463c2e905ce20242ed87f691570ba445548c38d0a132445cc1e30a6d22ae17387f690c7218c42385d71095218e2f285db11e9209647185db103b0b9c42247fd8f621a14041808701020b9c17491e30bca20943d587af0fa61d5c3c083af075a0c4c20187fd1cca0c5443188f11156207422f842d086e1364463481d893a207476088ea90c71a1443185390a6a077424e84c71d82203a3fec7b105ce0ba48f185e50ffa20960438085204e417c47f47fd8a121ec417382e923c61794041808701021eac3d787a70f1e1d5c3c087eb075e0eb426b84030ffa17bc43188f08ffb1ff446c85430e2620923fec5090d0a218c344917d0cca198c45c881d0a7a07743fe48b99186145c46848638d0a218c409831503ba22e48f2c4bb0a79478e34280870102021442b87f70bde417c3d787a70eae1fac1d688450806077429e8539098e14248be8850a3c31eac8efc7d30ced399640288d910ef07748904869831646fa431c8570bca23fa40ec4c711b20c5426088aa8f631ec42f285e310391ec63d888a30bce0b9c423483d85ce213240ec2e710791ec617387b10bb6179c45390270a861eac3c7871310391ec641e85d91096409c2a187ab0f1e2054389c20d0ac1136e8f0887b0e26136c42e85e710c5136e26d8e6510de478443d8713010e02041d687510f3a409c43b85db10c5136e732886f09b6021c04091df10ba21a43d88755075e0c4c18a871510c1477e38985e70bb220dc43b90270a861eac13891cf8f1e15823d8c7eb0fae1c4c8f0887b0c26100c26d86850f6139968f0887b0e261794431c837055620623d8c8630a6a127426384b10f61218e2848517110e218c331868889b7478443d8713010e0204042886509b62174732877f0eaa0eb430991cf0f4e47928e7c86910ca478c43084bb0d0a136c42e8087010239943bf8755075a100c29e91df0f5e409c43b85db106e077417587f89ccb219443491e310c212ec3428083010e136426b842d0866142445891cf10c614d429b814d1cc9477e26d885d10d21a1404380810eae1e048ef83ae89b721a443291e310c212ec3428083010e178c2ec872f082e21bc43b842d0a6a409c28487af0f02136a8f1c083010e406c3bf87a723c6020c043901b0efe1e9c3aa91e110f61c4c0408085075e0eb418a861323cb21bc72e85d710ed478e42e85e30bb221bc8138876a3c31a1404380810baa177c2ee887710ba21bc81387af0eae1e041d791df10d14636255845e8f6322048c688628e2b12ec8f4471381020214389887b0bc217542ee883710ee21bc81387b10e2a09e41058818a3bf020c0438313062a218425d91e708bd1c4e40c91df1102478443b85db0bae479441b886f0e26082c3c788f30b3e1fca8f0d1e123c61fca8f0d1e10f521eec2f68616a3cf10b421b84d910c9478e8ef859f110147868ef91e11101477e40c91e323be216c32f86770fa21c448f288770bde221a8f2c081010a479a8efc087010202148ef86170b6620dc3dd88770e22175c8f251e9886e22c28f3c5db0bae20dc8f2c86f041609e28f1c7ab0fa619dc32f885aa3c3021c88790270fe6165c43751df8bca17842ed886f10f621dc81387a90f76185a8eec4b70925476e10588f28257113c09551d9805e007411146c78d8e000c007908ea3af0e647d251d581ca1a4a8e9c2f906793eb67d6817ca0130fec2e386088d274024349423983da08e28e8c0590271380e18a909a9b7f0ba41758a769b6736cc6df8e02a39f13ec23051cd8cce19743318c58a397040407e853aa3930b9413d8e8c9e97))) (q (q (ReplayFast.packedGroup 6 0x407417487ab13263fcc4c84fc98b4e26248f582b7049e02a491f923d06f63f249028315248e27444e98659224e271c92486790fa21d9c22b82cd223d492624e849f249e266a88fc6790fa21e4c3b3911f08a1491e17491eaa40b0ba44be4fc9a03a0ba43d587af0f1e1d5c92687d313021f8c4c14989a3d648f44c482e9137d26268f5923d1f920ba44c44fc9a3d6093c91e837b240a166c17489c512de26f41608fc9085e06c44cb5205a3d6093c91e837b05d2270c4e29205248316744de52058cb2491a8f5c24f06f647ac9208b03161240743d387eb240a2c1c92485f90b362c02924cadd0cca1a2a902c37b049e48145815241815248fc91e924912ba2d1c5799241168a3e6c2798b28a4a30fbc1cd5241862a19648938b3b2482127424f8b11249f10f490d524186f6414c3a987672481492615b824f06f640743d587af0f1e1d5c924924d862a380c1d7820301220a5a924c37b049e40743d387eb15f2492457b90a90b362bc2854c5f9215149261bd9205a40a40728f5c37b1672492459b91eb0b362cc28f5cb33049e47aa925c7a70fd642a2924c59d16721964599824f06f62cc4923d1e10b6d491618a91269d230c547485243929e25647f8c3151fe1490622b81a1075d48fe18583f7073548f627c90b1831642c291dc3850152464291cc49f132948de82d82e4a46b10c48c05233893e2fba8c8c2b705220a4c8c883bf1f220e84320803122bf063c17240a989ee41ac1c28387011e0adc81a8291052602a48af80d6a46316643f9522f8cda164a916c6710b2548ae0478e4908be118418281310069438628584d29d430e841f783d68b673a8426c43858b6643841c2522982fe06da913c2c1059d0e1612c921d011e0e1290ec02724390e160ea8909026604b401a8305070a1d54912c41b01ad488e21f8034a443107429a521f8b3a30a28dcc431243d46be8d782b72372464401383a0a3cf479c3aa51af811e0fec1d08027060a46bc3aa521f8cf21f443b3877b08a6406c090817f0371487606a83a0a37302ac282808f056e40cc8c883b32371486e3388490a303151c32d9180a43319bc2484fc98a8e19847e452178eda1e6290ac5991365484e2cc89cca42316644e4520f9f3e48367f987e8a40712d424851eb8cc217e481385b69b9f045c0c7478188621eac3d787690f02480a2d9c5b323d60dec1278dcf09fa105c7ab520985d2263a903c3fb0c15373e9048dcf05d226ec4dc9207136d482e3e88676a4132ca45978b2d1656481e82f92058cb24782901d01b0332114a900c2e9138116ce8f585a50b6547fe17489baa3ef1eec30a49af85d226ba7cfc6610be21a222d9c6510d0e0efc27e824f06f647dc7cf859f0b6547ee17489c48b6747ec8f885b305d21eac4d889270f1e47f62a18712a3f70ba44e289d7139a150c88787ab0f1e1c4c4984f9f8b3e3e7c8f685b30f561ea43c787950f7647b45938b2513fa2cac2a1866123f323cc30b82430af53e7e5a58b39168217b488787ab0f521e3c3dd88f30c2e080c7cf51f78ca21a1c27e8dcf165147d65ed85f117a947ce17489d2a3e317bc2fc8c34a3df17bc2fc8bd6a3db17bc2fc8b3ca3d743841da51e9806a0b24220864ea3cf0dac29a4ea38862406c75184509fe3150c7f8855ea3c717e472751cf8a162fb28e2c8710fa13d564ff8b1b16722cc457284310a8e19842fc8f54a37b150c7ba51958042088a1dac08f056e46441d08027061a0c3c182919523721a0c1da862b05ba193c2c1860ea3730f5c8d7c42101ad465615b9191011e028c06b5191881e45ee1fd862aa26344c436151599f5a05ea8a7c2b5052d3fc67f885b49f933f242db51438bda2f6289ed0570cf116de2a385f90b6d44062f78ec2a1c30b8487050e59c9a3ea2870c4f7216313b484ec63f0d0d41762f78ed0a09b417c2f790278f4e1fac3455003843615b27f9c7d30fc53f464ea812317c13f263d087aa9f5317c48544f9f854a0a5a791c2e9133d3b56174898c9ccb473c3d54e398cb2396a6e0c35b1b81375608881389b9f0ba44da4dc18b2616a26dac6590cbe2bb26d8cec11c962bb26d7c59d0c1d36ae073914e9aef01747f94d6b81ba3ea26a7c1c11e4504ae023812a8d3b0fa434e45798cc215e2487c0e722b123c6040914291cf038c0e642d981ce0b622c7c3ff0b1d1f7e1f087de8fbb039c3ee48d98bb646ba467c043232123360e2913c842700f410948b587d642c2455c0e11f3d21a60209002905303847e847cb81d61f2a3e4c0670f91209627d90e0851713e4145481589ea21a23fec05d23891ec61ed91bc8f5b01048ca47558a0a45ea3a8c4fd21c912e616d9100879303946a7428589f24272141c0f5079109fe06d87ac83ff175c82e41b185b612e205ac053036102ce2f085d50bbe030405a80d1016602c44618021073d02d62f085d50bbe03041ce839b1186008405a40c19052231c05840b789b61d4405b85d50bb620f205bc75109b61d5414281ff0ffa20f40408085010e373c3d880b7018202fc13185e5050609fc47b8dc7119a37523fec28503fe020404385e10bba136c3fe821f1b8d1ff62ee85e1102907fe26d87510ffa22d441e85dd09b61d443fe88b5050a1ec41d186850102021445588cf010602048dd88d107f60fdc130803303fe0e7c0c584ed1b5236d46d786451049) (ReplayFast.packedGroup 6 0xb9c5604eb1968e0b9c56a4385856e0e122dbc5f90cc216dc737c7e70d1524f62d3893c8b371e742cd493d8152496449e86531cde42ec72a839e9cdf194c7aa868709fa25264a4839c927b02a492c8f550f0224f47378eb09eab0fbc7aa4e6fa27e13f4737513f9d0e0e741cf83fb006600c41878261227e21dc927513f847621dc0c782e50c8e164c8f1513b85ce252a758c93d24b202a4758913189fa1074737c5391cde0fec8f34e6fa43a023c1d08e6f004203c489f913b015a190489882e4a3cf0bc43154eb1927a49643c080a906f60e741f7887723d624ca49ed25901523ac427e841d23ce48ea461c2e7127916de2a384310ef61ea43e2901b118616da939c24f05c949662d18edd24924964939927985ce2b12939c65924e6498a93bc2c1230549ce2a1926f85ce3dd44f2526d85ce2ac2933c31510e1498e1738abca4b349245968659164a150c53689fd24af082c72d5249965e491e1738ac6a4430b9c55d521b862a1d5e3ab876b08a13b7605482b71f920e741c2d23b070a44323c0cedd0f0249b27aac41d07393b760c880a924763ac61ce83ef12930fec81948c3849e3ac23c0c2e9032202a41bd88c3129248ec1758dbf14f21e04934926692930dec1ce839f07de0fec81990bb1db9230e0c880a906f6230c91d89490a860bac3c0926f0b5d1e061758a6b0f0212745368ef789fa4882758c17f057e0b924a4c1910152230c91d82eb14de194c34384fd14d9230e0c88e87073a0e7c1f783fb1f9200cc018830f206609840c790bb05ca08ec15f864705e2164c931853b1eaa12742a19259062a0bac9248a788b3749a459340a9929202a42f085df1186166c75885e111a1287e1048a1e9d630ba44a4c0a90bc2177c461859b1277299c17589508f5f093c80e459b8152177c2f088c30b36495c2f0926c8b373bdc1738ef7015217842ef88c3248e3ac49399277129602a42f087af0b3625223d7c0a90bc2177c49a866505820c542a1923f223e1ebc3c887990d321db4216842f08ae24ec24e921a8f5f02a42f085dd0f5d447e18a8543059a447c701844b1dc149de1748ef6a4e702a42f085df118649cc77b4eb1815217842ef88c31dee177475852478bba17841bd924724f20ba44a19277129549ee10689f0a4f3177c2f0927385d224da923c5dd0bc23ac277bc0a90bc2177c46185dd06f63bdc4ac9273062a0ebc80e826f04d6491a1d7c315075d49de93487ab0f1e1eba939c5df05d6253a938c2eb12993bde77b80a891871a1446388c2a05b0bac4ad495985d6256277bc5df0bba17841bd8a6f14ca0c542ce85e10bba29bc2a18ef72059497e3c687cea163083c74cc5410cb6396a569c4f7070e062c46082611d32165601286c28153165427b906b01510796274864e8153079492f8595015213dc85884f715a60b9c7cd894895a73e6c4b0480395a60b9c5a241e5a4be1654054927103ca13dc858925483cb497c2ca84f7070e02a40479277083a14d4858849d24e6200c0f25277a4e2497c2ca84f7015242c493ac2e7127d49ce2a1867b0fa21e4c93a5271a4be165427b927121622572938d25f0b2a13dc0549277083a14d424e923d24e60dec938527789ee42c44ab52718a8649c493ad1b10ac149ce91e8958a4e31e443cb879d0fae407412788c11d82258a0f2c1e501ad497e054859505d2497a932c41d0a71497e926925b09ee49942a1837b24bd49be2ce8ef6a4c319c41a584909def3bdc53c47578f2e448a2d0c65b0ced16563ab88c1015216542d088d112a1490e55082e7160516862ca80a90b4125062f5862a8b430ba47f845958eae230405492612486495405487571182498492189410b2a16848f1924f85ce25228f1c2e7224f252c8f18942928302a43ab88c124c2490c91f912724860b9c49b89411292252c93789350fce199434585f90b36250a893c2e7118224dc4a0894b238e1964893894324de1f4433c849d093e493c49d526f8f261eba921c37b12c624cc4ae92430b2a256c925c5f9249649a2921c37b12ba47ae4a78959062a150c921855f04de47aa460c4f911814986054926124db0ba49265139861a44e2930c2e924c149ae24f8beaa4c302a493082eb20d613cc53650bb8066008485d52698a8e17e42d7526181520dec9308edda4b6150c1758dbf14f2298c3328edd0bf2499e2cd8a70a4cb3e6c6df526385d629b2930c0a906f6496c2a1925f85d629e432c925f1dbb3b74345525f8bf21674538525b85d629ba92cc2eb14c9231e060818b03aa06da3abc0a90eae496492d88c6a4bb0b9c550525ba47a23461738938918f02a42d188c7018248fc4a884f911a2062c0db839107de06e419a816102ca0de292cc2e901521d5c7f8c2eb14cd1d5e05485a3049e0dec7f8923d24ae48f43ab9253203a1eac173878f126e1ebe8d88e028eaf253c4998959062a40741d7c7ab0f5e1e3c3ab8e0304ee0eba92bc95d24ab0b9c4a2525385ce25027f8c0a90b46093c1bd82e91fe249361758a729fe30bac5378ff114c942ee187830521753cfe02a80ae93130a9414840a9931202a491e82b71f920a44149839b00aa00cc05780f520663cfc30752498abe396476052479c0647ae88c83ae9dab3b54581517b85d2262a7f9c4f30d0d26262d189889f930fbc8bd49898b4e48f47e4898923d63b54127923d06f6)) (q (ReplayFast.packedGroup 6 0x151c33485ed253f08c42bd434386860c42912c15102ae06d2896c32724313a8e20592248f5f44b42d744478066111a3b5c37d062a3c94751876b02fe1e9c3d782e4a53b1de43c8529ba42e159294cc0d10a494a5e29280d103aa44728f0c65b23c2443a94ac4010a3d424e8498618a5270fe41ce529187de0e72947c5ef21294a161bd901aa4770dec89ec313079d40de0bf92829c8f3b8c39f4ac7a50a015c0dc48c18556391a3e9c171206d166e2d2859a8d5317b461c459b8d52166c59645b79696196489e459b8b36062c90e8ff10d5213e457e88c10b6e127424f8b0b03aa10f428e81b5036e13c409988bf247e0e6c058832101de0de22dbc5b70fd21f4c3548e4b15c516de2cd928f0d522cac59488c10b6e2cba354c6a924f12b062f786650d111aa62cd88c10a124a3c1738ac715822b0c32c86a924754a3e27c906aa51b0fe41cd528b824206d2460c18b09f2230427745b78a1248ea2cdc5b70b362c62944c59916394a1e3eb87a30af5166e2db8b2d1fe216dc2cd527f8b322d02766c599164d166e5948aef06fa2cbc32c85990b363b322dbd26d1fe249fc89f82e7151a2b1c1be85b70b322afa93fd21d24fd4a160da81b901e202c2941c4311ca5408e8118676a5030aac84a527f85ce2a6a8d6c665235949f6160865f05a5498e6078431179940b6816925d87f214927bfc08b00560842054c0a91efd2e0e32c865f0cb62e0a92dc6651d2544ee1be913aa4b308440da81b9003e07640585255858e0b2401a525383a606ec0778174a49f034415e4eb7826a140c0dc82111d6e007c0584ea19d420f52926c305073548ee2f7917ca457194c16385510c9d487619592198a0604d426184668d3304d434c51eb85ce2ada8efc17f1ca546e68ef87bca35f142c8be5095a12a1f8a835c5dd20d544ee219850b0fda134a870c5ef1c9d2b4e2858688918f10cc87048c189f2230456988c69fe3194c2f18e5e9dbb0b9c55a484d886a21325c4c6590cbe2e223c0c1211d8902b602980ac8bf702a48168edd0bf6043459445fba27617ec8168ff08bf744ec086902d015217ec3c05131826a119a81fc781207d449e2ef8f9aa05b02a427a8815021a195434385e1205a40fe926895ca05b195427a86870bc220543c04f5785d226f2086c5a702193d56107820d13c921362569218821b02a4426810d1dbb13ec7aa903e821b0434596884d22760e741fd83ef23ce213489d80a91dba17ee1cf830d060a17ea76ec10d1279272e107820d13dd119617489ca861f142c5f9410d909a44ec1cf8305061a043405485fb073a0e7c01983fb07de479c18780311d0e0dec0c78465152e492c6e2d02d14e12a5e53c877f85d6258a2fdc5030efd119676e821184c20b92086c84d0152447c1ce83ef021a13ec7ab410da23e0e7c019839d07de0fec182830d05ee008454b921d0caa0dec6e2850324561194343849d024202dc8f392630a86479c17391270cb246e433c8f750fa21f3c39087a90e5240742d785fb15020b043e282cf040e0844128870d0df61bdc16b8063021a1a5a893d1e72261371688f839d07de0fec8f3839f0066098418780311d0e063c17286471b8a0fbc1fd91e705ce0ba4893513b8152447e2ef8fe697d7142c5f5484d8152195427a88150d0e1784426911f1b7f36fc4b0511f909a02a427a86550d0e178440a893d85d2493a426c0a909ea19543438815227624f44268956927b44ec05484f50caa1a1c49e80a90caa13d434385e10bba10dc92d86590986447c22f493d8bc224f28c8c20b140d44ee054865509ea1a1c2ee85e1102a0ba489d865924a6150c1738f75123144ee27a86550d0e178440a913aa2ef3dd44ee51319516197c7ba89f0909b108c42650bb8ce2193a819c20914710ed62618460870b19542f0917681671eac3ca857a815302cc1c28b0324ba02a41da80b3070a490c0548ff1873a0fec1f791e6953f0b9c54f43858b4e168c1c24a978bba0e741cf83ef07f640cc85d4385816602a454b8385076a47ac05483b5016629f432f86770fa21e4c1738a9d23fa27821dac5df1fe20ed48c84ff18bbe46ba1c2ca970bbe02cc054838522622bf21c2c5df07092a5e05980a91d0e0e741cf83ef07f600cc018830f23ce09847f88a9723ce47ae1738aa4952f0fbc1fd91e706f63fc454b8877031e0b943238dc523d52a5e1f783fb1fe22d5c32f83ef07f6479c1bd923b1b8a191c33882e502fe482c3bd925509b20b9c2198a96a4ab0b9c54c523ba3ce47aa50fc20f143d29f61738a7ca3d70b9c55391b9153d3fc68f38ff112a221dc57e51e78bc240ca8dcc65923c249a288fc313213f427c89150efa1de1e624a4c2e924a51e0617382e9128902ce05487810d0a177c059839d07de3d5a059c5a701651a660ea81ba81671e042f091e306f602a43c085e1016617742ef839f060a008401982252492252493192790cb249b421882e70a862a34540831505821a6488f876508a93b763238dc58476164a4a4cb2514da2bbc18a83af203a09ac1378dc4927b0bac53c47818b4e1e0449e8edd015225247aa91b910ee49528dcc87712b925260548781127a3b747aa91e723d602a47aa894910ee27424a4c0a91eaa0dec32c894909fa48ec0558535093a46e24a4cf55129147ae43b89a8a3cf21dc4e94edd927a3b748f1cb29227f) (q (ReplayFast.packedGroup 6 0x23c1cc802701ad29ee2ed876b89fe1a1a397c09f056a0a4a2cac019004e01a4037833506f10f462f78e92815302a414584ff07a2193453d904087a329ec05483d11d6619547dc828b03ae1daa1e8c0a90caa0a2c27f8b9514f602a4145859509fe0c9c20b872f08ce10e427f853d0a6a06b473b83d094f702a425f828a90e3062c278481584e63d2a2cac28b0316205410882e51d3614642ca476b851613fc09a8eb708ce06ec815925321791d5e7328e528c730c4492a44b3882a10a484c43c78a8616ba15fc37d1735043617389ea815302a41e38b890cea1f44921810d10e20c5454782e715e504365c4828b0cea415c75840a98a860a2c0ee83c709fe02a432682bf0c821a1c2598fb90c721d5c086913f0cb22a6453f410d9f72440417384310a860434218854315da413c57c47578a862aa49378a6689670a2c27f80a90c821a1c15f864d0a8607741e385e909662eec3ab913f21e2196454c4757a0ba0b9c21883a30a8644f4086c659230502a62a1828b03ba0f1c27f925914f602a489f86590eae29fc086917714c50436218876b0a860a2c27f8fdd14ca10740868e4a94ff150c5358baf14fd1d5e32c854324ae299a054d2591552440405486591db60b9c3b589f50cb20a2c27f841d17b902a6145925915524404218876b09fe0b9c6d8875715f21f44189877b0151440695586591db60b9c4fd4aa9a31e196476d82e713ed29ee92c8543051607741e384ff17762aa493690f10ed610c48808fdd24f229ea880ca7514ca45cc8804aa9a4b22eec145905d23ee4a8c55482e715d14a8e1738aeca3ef1dac32f82e7227a2aa457a867920af415c8b9c509082e21da89ec1dd09fe49e457c505d85ce2c7c82e8b229777150c5dd8aa321c244fa5ddc2e717762c12878cab720ba2aea827c65f21e12f7633c810d8bbe1f4482b87670a123c94086913c97772aa458443c785160f1c561c1dd09fe200e26490628c7313fc0c584f122e6430c0ee84ff0316413c28c911d248e10a496143c7878e190414584ff257a2e52259c18b254613c21e3c63915860f1c2598802975f12c483144b3851618e456183c7050a12cc84d876b15260b9c57b4b958bd21a1a259c63915860f1c145828509fe2f745ca8bc106fa2ae42588423082217a41ce8d410d0d0a1628b8284878f0a2c27f84b31f3617a432883c71d3d2b0e31c828b082e0a2c55cc1dd09fe3daa3b2c79323ed18e695e92a91776496431c8c03175e3174610842f062a142c22887650ef213540bf92c08c730a2c0ee84ff0a864b1431c876b062a2ae45f48ac3164118e65ce8b9b15ee107c28586630c722d4a962cc270ed62ed2961c7d30a79496614592bd03ba13fc0c5925897774af49548bbb17ba2e542a192c102fe062c5e0841f1ca61df45af92b5160d4b0614581dd09fe496610882e524b206dc00f90ab117e4afe95782f4a5170b9c57c44c7898e418a561c42f041e2b0a31cd2b505821df431c84d50eda05fc9458452a57b0a2c0ee84ff24f12d96331866516c93c6e17389ec8d13198c28584331e361a2287ac4c721e94aee0688526a573132c81e52b79dc223ca957c16b0a794aa614584ff1f36169c2f45279882e3da220fc43108662eea206c41f081a035a2cdc50308c10a2e145859b158149be553865924af3dd44f052479d3a0bd289fd26d154d2a66218918285172a6489f828b0a86491a145ca99051649e22abc6710c9e15562aa8556a48f2a64923865924dd491e9238a9897eb127c5fa4a99965229b492b8b2f0cb22a644fe529d8a16415a92bc28b16592aa62f782669533150c92b426b84d6158253fca9914fe2aa42178fdca52f167458e47a188661e8284dd09b157149ee2559028a4ef0c4c90c526d957610c453c8fdd151548be50391f185ce27c2054c5df083202a41e7850923c70dec269518f85ce2c223d0c2c10cca1e82893c5df07ad43ce56582e7166d43be7908404a1370b9c590426b8f2e463a133c2670f761e4c3d490d504d64a9a387c2990e1d40b61738afc9fbb197c93b4edb8416396633a8e5921a9399694e909a958743bc701428b8b360a2c560cabd05ce2c9225cd0f30f710a2e14591e2875f10cc28584d4851706c41458ac1249240b41d78aab05ce2c2a1d7c5430866142c56184b9075d2b0e21982e7151a2a041be92b51fb90ebe5368aef15fa0df418a84d3075e1df480e878f04d6426a560c28b0a0a449c9248543205a2b0c5368b0b165647c428585ef04d63b6c5604ac385ce2aac5408e65158547c65858b2b2552142c93d502da4da2c627bfc37d118d399633184330a164aba053c0a723510a2e0d8828a95832b8c5978ac116550a2e27c818b0a8619442cd8687205a4a942f4842d0c9219343ec8f7f05ca084412791bb004a035c1c3828b0a1210041fe922f0d5239949538b7717ea2cbc95a87aa8d5347c43548c429db73b6c953502d8316194427c8687205a4ab494b828a8973140c25c52b5858219ac3d052b382fe06d2957c2c1255d4ac656682e716714abe85f8ac0a4f717bc34484c59e26435225cc4b90c8a13128c8d27b05ce464293dd27b14f14ab62829126a5570b9c5914e65a54e3b6c34742678a86185c13382711cca4a9a954c6630cca2b7a262c135098a1182813d027254f150c2d852a589f2062c827925d09e14a8e1e081b6a543) (ReplayFast.packedGroup 6 0x2bf2905c65924de482a99acf5d208144ce1668e9883b74c740ed9132a667077429b4ee19dc2157a899c6832266035a8d0c74503d20a6c8d0533185460a6c68d532f83d24cb614d8234a6573d7403c53298e7a1cd2993c3bd06694c961e29010a01b038482083a720194c8e1aa8c74a6430d5468e531f81ce490a00dc02d003549b698b863b0c7e49b406b51338a3644ca98ed31726371a0c728853ca633190470d53178c7618fc035806f092d006e34186530caa1a0400d808f07a60cd298ac9fd0246249a989c683084a078429e4d59808e3562988c655132a2c2c0918bb6a61f11bc2368d3aa61b0d2c91644c5898a2292985c5db2613154c2e6529f8cd24a7a811c5470bda408a983c11123394c1615286189fc719547f1530384b20b92198c5010662117a980c401214d38f61ee83e11c794bfe03080e50532032a97ec1ef201d4bee96f824925c11d3617d83810e9a0c62884c04b22114be602a88bea053054481452f7a1b213ec254805b08bd4bd621990d083cb0794172518d8c4640228b9c111022a13b2749c435231938062f886611d2537ae04691729bd31a0c0da4da9833a064c6d4481d87d620726f3c0db00e536ee28084669b5b36b40cb81931b7536b66d6819d1c01377e6ef8d8c9bc736746f181951bd537866f081951bd1377e6ef81951bcd4bce1f581e905f21f82978c03102954bbe5258a05041e27ba976c20904162cda541d2ed15ca082454152ed841a082c53152df807a4b7a975c2470df94ba601c8092a5cf042c0a24fe589f63f92972c3f909ce4512971c3f922893d7e0fb8f5ea5c33ce415652df849201ca96ec6ef039d4b6e23784a0a5b30bf41f1833a9f433e840e752d7a1b213ec25f817508c2046c0a552d587de4932385c1eb04ca1c2a969c73b0d814b4607581cca59f25b4493823113654b360fb823aa5970fdc185834ea593406419d92c7801e005411348e58bae2392962c06300ca0b5a961c5e105214b061c79012a55703948b58072a17f0f6c203468da17e1a32954c3f907314a8e28881830dc21e12499c7a30fd523ce7d48f1311e51e9e5368877126518662a187970f4e18642b04e3f80ba38fa06ac49f01a9475614d91d4a4df1e4c3b38565059a1152350c6650d423ae2936d00507e212428fcc1a9031d46fe0308ef28e3f03b415784070ec61c7a8dcc1c708da413a84ac3e91f6141be1ee846f1f613d8e07d80691ec541061f182fd06713f5608481bd03053f3e1d48fce9aeb07044734d6f822e4672368c03b0da1356617c88ef889e0c5a474c5c70c1523962a685cc91c313d48df48db81ca01ca46bc553207122ee27c818b0fa52236281904090cf171c1cd4843a30e0a2a1dac503026a0ed2408c2e91021208e2b78ffa8fe3038c7ea45f5a372185a02fc82300be17d42d388e88f2b1e4c3d488f30c33186495345f580be168c2fa88d68c33080c12782908beb17d446d85410cb6219a2fac59d00bd0356760906f0fa1017e06a805f0c1617d42cc88e5004a0064111861911d2017c2f588ef2502425442182a511b118662cf85f580be0354306405f91ca017c47485f50b4a235a2fac8ef0b3e236c33085f11f5214362a087e70fd21fac3c987950d4647e202fc8e500be236c477813f8cb619dc87287ce80bf23bc472806d00de166446b86590fc61f3c72687291ade48b445d805f111a4384470926d212a17d42fb87d70d4618643f880cf00d601a4346850d20720af46ac8d75045609140738e5b21421b1431a8545007e0b5409f8694a4db0aac42190398bb640e26b7c65900da166446b80690a7e154c72d88e10bde425412482431add1b9601f86e4a4b315742d448679eea219a92bc5910479243e1ee890ea1eb13f487a487189f221c2424c5e31091233e06f88ce90d30374434418989f20622838c4f520e11a6e031869a8017018c00547e18aea1f848a95253837e413a921c03f00e91bf637e86b1241b01cc0038234a11f243c73f87b70026001484751f7809e3afa8e6c76b0515460e15a80d6a2fb1e4c2b25177897614da849d0930ced45ce07f8f18a29f12fc45c513f813e453a1eac089011e0f5289ec08b011e13c2898d255006a04b40c384411d6d442607780b0a20312d48bf4ffd83ba3ff2878c43108a943b61878c0ea15f10fc1884b89a39a2e2284ccafd1e4a2c6282ec1352211415e2ee8bdca02b145c29b4e1b811602341724dc79b8e386c1348e149c7f023c82b4b9587e614920c4c189172938d67c184ee915701144554be9805e405215fcbe9057e300a6c0ce351b02091c71f5057860a00d21cfc39f0a9e0c142b65055943a08c45e3504f820e05127eec2b7052d3d2e2d68252861b0c341cc4f3b8a0644c231cc64d0c9618e276dc475215d3ac60798eb09d6f052408f4e17a51a13c26b9c1bf0e81359e6b98d671c2e3832758d1490c5538967928ab09bf3015c79d4d739d6235ca6bace2508ea37e26accd7508ea3562758c249048635b2098c5031c9200d409884609d3714245544e65815643b26b9ce231c2e35ca363c0670d8d392e2ed8f9a96cb19645b24db18a0a41520e9c1d301ad30065208231186d2f76329876a9777027c0db4b95888a13b25c4c65b18012aa6906917c9533027c1494a7f8bb62a3c53f86530bb6397a547c65322c129fe12e854d0bb617442e683fb0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x361a9bec085010e363c6cc83ef0d854dee0b68d92a6f3091c6a693778ec236f61ba8d9a8ec30a8c2ba83eb01da184c54e8d4d1b2605cc0b68d9d1b121f6c3ae87611e161e2c19d833f0bfa0bdc17e8dbd08d616ac6cc8d9f07f24ddc1cd52d59b3a3f860b98d92953b03b41518a9c844f0ecc96a42118536019411386cb0e2e079c0f6878b04c6363c2fe82e10b560b74108400d800600347f05135829644d408c858ca6ef07240df81bd1b0a361c8d48d6ea6eb320c34353738fc2364a6dec00f053a03b41ee80670d9a1d8c0768a5f8c2610223f0d373037a07046c38d9f2056056c234848b1a9a365c3f08f0b0d5e297a3f0d02b090a1234641871b0fc245046c647e1a056122c1708d8f1b2e056c6a68469090a1234045806b19061f846d08e7505da0b7c6c8864f048e0acc3088ff68fc31f8445a80091b791f861f5857503da0214151806b00ca320c3f0833b048a3c2c3a38d8b0d6a4dd478781571ff601d46c48d95006e06f40e08d871b3e022c08b902b091a121473c82df061200d29bac0e326e7055c6c4537182b6364a128c26504a14dbe1438df88aff160c2bf536d813e06ea9b5c48309123b229b4c4330f5d37c69b48df10752366a9b4c3ab074a36623f2c0e70fca42fa9b1cce51962337c9b18c9ca4af31d49938c788b230ffc2c84f6f8ca63dba2c8d2570b2200cc1a7536782be31ca9b2c1ad26bd4d8e2378124a6c3017419a50c581b643129afc05302714d769ad8406a64f015c3298655264d4d6e3ad874b07014d6602d8138a64f0c1499350bf874a42fa7b8c6530caa007c7b8507781ce41da9aac12526734d64328935526714d6632986512672127c617820d14814c3e237846b1985329e65d8d39194e4c3c092535782d631ca9aac49f16594d4e7908406a6a31d04005934f80260ce29a6c64b0b8a0b92871c20311b138d62918e3501ad13761dc84dd25c542ee21a90ba9bc7178487148bd811e02347d148ad915a127c45e4453885e127c2294db39b66378a9a5c4bb20c54d261958e928e1703b438547af86fa1ebc2694e3581a6023c0458e34a68f176c7da53459f6e173a9a1c1971b6d4cee29284f309e143ae069808f011a43aa7acc4350952125a3e4c7c91eb22332990c5ef25014c760978149095e05e298dc5e71cbd24260ea813512114c561c3851909d54c462a6803104ba0b2481c8fa505ca0fec0c68398a4db02340478fa4a00717941999002a44b097446c920b852a40ce07980ae9ed7194c81d4f5585c6193a795c653241537a668783551a2134ce3418f6a976f0c54891444b88962c1a2bec3890b95112e18a8af683a3039c7fd412588961274090863b0caa18fc2be812502f207441b1844f176d2bee273851e824b0bbc09246a781ce039468a423783d2091411b457d824a055c0aa8c73007615f469180e700ea1ac43ba907b024a055c0aa8c73007615f469180e700ea1ad43b186ab0e7a1a9a4c2c3f901ad15f60928157130a113c2be4985824a077c0ea849d130a4c6493649858caa2bec17489848d4f348c99086a71a3e18443edc3dd08111a9e32986510b524c842b78d1f07ba0cfa2bec3671a39112e0f1812485a32714106893083a305e41b78d1c824b04940e89319093a15f20e8c49d02424cec0ba93190fb6049422586a70caa113c03586830ca60b4499181d10376242405289fd161609241a3834523060cd468742d1893a049431d863f16160b4424846a78ca61a864fe8b25041629b2225c125093a4c64225857d8d0614dc2848651263a2c5c8c48b148897194409287db089e194c5968b2515c6197c85042d18a1219445969189165d0746092849d02424cec0ba87db0ca22b8c596865f0ca62c9419b813b26224c541a58b27046215042be86a705a104963ed844f093a048499d817502fa1a0c32986550246049498c844b037637a481586a11eaa0744484809f014a40cc2458d3306060cd2699c65319ba34cc6688c75050e088c0e08d0f03de3cac1238cf0a06701ac24e86530c7618fc248903319ba334463a8d2b1e620a1c11180e31a06343c0f782991cea33c454e8d34a067194c32a8681066a00cc11182ed20650746329821f18d6332c66e80e31bf2338c1aa8cdf03a21bbc4874f55893a37a40be82030d020bb47aa903385c20a427aac653157b3d548198abc8d4340ac98c806b0d0614f429b80f50a36035a225c44b26761a843ed47a5841a24ba350c2c102461274090817502761e94160865102761a0c4dc85370a121a844ec5119876244642b2444b8fb6048c24e8121267605d40be8683089640ac9128968a4170a1c10f444b893a4c6498e844a953b091c40e444b8896113c329865116da2dd49058b76943f287c3298655153a278250fc6530caa287a454c6530ca216a23d2c65f0f491f6e454849d02424cec0ba813b0ca219545e68afd16ae197c16087a58fb60b52353c6a70f4922a624e8121267605d403593430caa22a498d5343893a4c6498e533d81c601d299dd33b089e4cf424e86830c7618fc1b1836f06ea3474697853d02b632e424b9253037e2c2c36c81230dda4b4299ec36f19a14cee99d837506c60dbc99e815b1a3a348c68f934187ba12847d8933f8e7a1dba99ec49d0c76195431f8bb7892e2eda99dc49d0d060dd429e4a9d841a2a7299cc6530caa2f1450e9337841a) (ReplayFast.packedGroup 6 0x1c646d083e70052008c13080d701b20a8c6c68065022e361c0418119017e04143a78d97119a3a242e28d9e919b1c646d083e706f600a4011826101ae03641518d8d022e361c08d80bf020a36f499d8d9e8e9f1c646d082a31b1a15d47a84719822e046c08c8c83208a1c649a6864e8e3309849ad860d0c22045c08c90452392366417980290046035c06c8d87017e04141728e9d1b220acc38c86e1119a367c246874ea6b7320c08b8119023641148e48d990ade16347a88d96a393171c172504584c2046c08c8c830afe183a7a8c2f30052008c13080d701b20a8c6c681171b0e02fc1f192c9037a36249bd86931a9936f603280830b890bce1518d8d05e6365c1b18d4d048e4eba373c2ed1b210bce1518d8d05e63d446d042f385463634130811b0232320c2bf82f31b1e183430786230c42171c6c88d9b1b32091c6a6937b272e3622179c117023249ca130c2f304c117160e280cb0db62332179c5c51a9a039407182f31b2117169db8dbc84c30f6405f937307b20a8c6c68065022e361c04180bf01961b2c78786db1dbe3c2c1308da10b8a0fdc6cb85750dce00548a98f51a6f24eba373c3d90675171608b8d87010602fc1ec82a31b1a019406586db04c236847878f0b020a36644668d9f07fa365c2ba82fd06750986082840107f609846cf40bf817e0a8e017823a84c323346cc40bf804600a40178d8d05460a6c14f8da11b22363c05f80d70b8a098415c90448b8b363414f8d8f05c200c40148023003a495405f82a31b4200bc64185c50dce367c3a7844123d2123408f474fa746111429346e79b1a0a7c6c782a31b42171c6cc85ab05c2361c14d8d91005202fc9cf8d4d0046429c6c480c9020a134446686e30dce1abc3a783830187002499e40bf9b1a0a8c6d083fb1b320ffc6cb82fd0802367c0118f511b360a7c6c7829b1b22032406180bf020a00c400e802924aa0b846c384d1119a1b8c373874f07061ec42d58d952392362c0f48697007a0dbc6a64f51854636841fa8f50a10303143f04ec987be4edc3b18731080a0e8c24c84cf1d921442786cd4d07be4edc1aa8d9524863b2435586b50f061d8c28887cd099e0e8c24c4ec9838e07046c2939d1b111b9603083df276e1b920fdcf0d19064dac6cf81fb1b4207dc6c782a1010a0f849db835506c636546a6806126b6420421e8ec9091e36140e386e4a6b70f842018d991be24f1c2d682fb26b53c36019834f25964ecc1ec8d991b423c346c681f71b1e16b41b183551a9a365484b82fb26b61f32786c3d91e193cb60e08f2c9e1b0d8c1aa8d4d1b2a425c17d803f0f9a36ac3ad82450e96362c1c081f10b5a363a34ec24711b514560e08d9707ba1a742b785751b1a0ddc85c8d9d1b1614549d385f10f951a760e08d9705f20f749db833b1e161d743e583771b3a14542fb8f0d0d3a02149c053c385c2363a411c08f07f24e7c04788231b42365c6ca8d4d279215bc9e153c987ba4edc7fd48239b2e208c6ca42f385e63622411c62307f24e7c6a683dd276e208c7d353c7a76e100c6cc8df107b610129e2c7011dda1d1c355833b001201e29e1c57527853c369db806726f60dbc6c48d9503823c327a5c2a11e954f0e11f8d8ca7833e9c6d0400b80160ce29dece7f0d62490c9de53b781ce03ac9db53bf86c635329dec3551b294eee1ba8d4ca7730dc46ce4fbf9f7e0e82074c0e901ca4ede6c4937b1a994ed62c5823c9fd71b743a3833e9fc3474c6ca451588d6425428a87890e851f563a480071fd507e607391be827b07dc6c7808503de362c6c293b508ea367c23481e70ade01c49db8da107d63f840fc8d99027a366c84581011b12364412487d483f307dc0fc92bb09ce0b927f0cd8b1b0a11bc6ce84751b3e079c015802501ae0fcc1fc8d9b1b3204f43eecfe11a9904f617e8067007a3d1c3ee873f027a1a529dbc58708d200cc01580252766365c23a846f1b3e36742008e75271642d49cd8102a76b07dc9d88d8ea7670ffc1a753b185324ebe9c58d90a75b4b346c7414388de050c6ce81bf02e236229d5c0fd1f814ea61ed82fb07014e9e02482f907ba019c3ae8f0b20de3ec419d8d8508d215bc1208d8f010a07ac34b8105029544d60808d9b19060f6c1ee83df07c236646cb8d9f1b42122c89a92ca9dcf3b9c03951858dde4612128c29904a14e26234847527114e3e0e381c11b0a36240aa938f1a993cb61ef8f2ca74b0d6c6cd53a38b8e4cee99d852680231d0c3a28e7f1dbe05140088234a743023c6cc83751b360d8c9cb8d96a73f01a407c80d6a73b055c6c94f5185360a7c6c88f511b1d4e6e1fa852d0a494e661ad8d96a72f03ac1ed836f212e4e5c0df81bd1b0a361c202875d1e164104234902aa72f0dbc84b80eb07b6101496e875e9ebf0a6414d829d1b1e36347af8da0a71f019c6c880ed049200f403986ab0e7a4e3c6c6829b153a368420083fb1b3e36648569041038e07142348d852056361a9c7cd9101da092401e80730d6a1d8c359871d0d561cf49c7856f2726368420083fb1b3e3664820847508d636149cac1591b394e4e6c8824901da0a743098241055e4e461328d8ea71f0f640768f471b320fec52f8da0a71b00f49c3538b85da364a9c4c14b1b090bce1798d92a70f039c039538584ca090c15753839da6362a8c5c08523154e066c7937f85c2)) (q (ReplayFast.packedGroup 6 0xa8c1ba8d4d053601941308d8901d20fd424e83671b2a00fc8c980d70192022c0de8d8681930fd406b937d01923bca1dcc2ad05d6072a151c3f50546363412393ba84c30fd49bd80ff1a9a098412382f39b1a0a8e2c3912884c303fc074862107ea0a8c1dc8d8f0d561c2417982611b190ee69bd834180f63532179ceed0dee15bc30485ab1f150a8e9bd8d4d01fe18841fa808d1bd63f040378d851b2e05c46ce846f00f63d748208d992012171c2b782271fc1098603685870d8642e43048d8f1b1616ac817418588d64e520a0c7090bd64b346c785ad0282365c2c5914b1b1640bc6c8823d005607ec3e08d9a82830f9c17e873d028215bc19d41418b5a1c2411e81e704ad046e0e090ac817f040478c40779b12353403b80bf275d01de0648f6500ed03260478d9907c64e6205fc0bd018e01b46c682471e9e01ea03bcd891a9a364403b8d8d1a9a02f40648ed31b16161c97d8241272101de05e80c7019201dc83c8d87017e40840e78fa70dde15bc97540bf818e0f642928f1708d2133c79a87b680ef0f6406b800d19060b7c03b8d9907c6365c05f85251e2e120c24484df0b1a193c34385b9229102fe8108ffd1f4e13942c64077a36a3ff48ce400d806200346cb80771b0e02fc1ec83e907c60f746cf8d991b36139c1cc8417236902fe08d80bf1b11046e08d82f31b3e0d049bd8d4d0282050e3a386b500f505060068d97054636340148023028636841798d9f2602364408d937b1a9a47542b781411f4e186c20080771b0e00c482083391b320be427383991b2a0ee49ba411b828636841518d8d05e6367c0118029017e36249bd93011a9a091c6c840bf8286368413082f31b3e0d040a0811b1b0a02fc0828d7282870bcc6cf8341028201dc6c3800d1b2e046c6c280bf020a008c01481431b223de46cd81851b1206fc8478d4d273e0fe46cc80870e8106160a182f11b21050e0068d97054636342ba82f31b3e0d040a0811b1b0a02fc011802926f206140df8d8926f640146a68a9d1b3505061798d9f068200346cb811b1b0a11bc6ce8469054636341798d9f00ee361c0828023005216040df81411b124dec29784411a9a0e846d08d990aea0bf48028d9b0f6a1d0c73f81431b25160623485c5023636141518d8d0b92364c0068d9708de367403180bf1e1e1abc2ff86c50dce091c2c046c58546363403b8d87017e462c9e145ff846201ec3ee45c988d2046c6c280bf020a1a6c2e2c2f31b3e01dc6c380230052021c6cc83f909ce4aec06b4441880242d21d0c3f915f50d06011802901b24edc06b83f31b350bce17993ae84c301dc6c3803104c10bce08d8d85038e00346cb8475017e04140748741010a363c03b937e84c302140438d8f1b320fec2e3818d0741061680c92c7068101de0068d970236361405f80832716364407480771b3e047e1f48eda80ef00a49c58d91004603a417980771b4205fc0068d970062007408f83e307ba36646cd862111d2098208fc0292716364401180e905e6035c08d8d850386020c0bf8063017e0414018801d0d8a1b8492a8185023e133c22092ba8b0305cc6a642f380ee368408d8d850386020c0068d9700c602fc1ec83fb08021b346cc8d9f0e8e0bf423a833884c349541724077801a365c1518d8d0aea046c6c28105004600a403b80d9276e035c6cd83f307de367c3e48d9880ef00346cb83eb0546363408d8d850386020c03180bf0d963b7c9c58d9126f24ddc8a987d51a9900361b18d4d04c215bc08d8d85017e008c01485811b1a003405c81c7037e070c6cf8d891b0e0ff417090a71b1e36440f682471f1a08d2006c5811b1a364c37383631a9a0bcc130856f017e03a4123800d00ed16062c5826085e709841ad8d9b07c216146d04261a74a0bcc08d8d85004600a420193b704c2367c1b18d4d0b02031c0df81c31b12361c8538d9106aa365492186b50ec6162420383a3226e37c22c4c6110c264f022c0c03105e60d3c08d83631a9a4edc2348d85020a4ef40a24261a76e046c6c281c707be4efc01882f3069e11a408d8d85017e04140a282610e810bce08d8d85017e04141ec83fd07ee0fc46cf8d991b36071c04393b70e820fc46cd93b70236361403183d907fa367c0e380bf07ee366404387490d5611b46ce835306c236549218d4c84c339fc0018fd884230d8c6cb411b822e361c08d81190062320c130874f1b2e08440e28d9f091616041a742118052008c13080d70b12362484587191b424eac6c8861307c20bcc06c82a31b1a045c6c380830b9208422c4c74f1b2e1c646d0858907c24e922c4c1171b0e06f42e485c51b321c646d080290046098406b80d9054636340328083017e041401880cb0d961b6c3c585890bfe16ac7df45c98e9e365c2e28d99022e361c0418119017e15bc9658e8906aa0d6c1b18d9f1b2a366c3728d4c8b13045c6c381bd010602fc014802304c2035c06c82a31b1a019436687630e9e365c2e28d990e32368408c85890ade17c49658e8906b6367c3e58d9a8b130a8c6c68065022e361c04180bf0052008c13080d701b2032c36d874f1b2e17146cc82f30236046408280311906462c6c78185099e0e842e4864f091e16241a7474f8e32368417980290046098406b80d90546363408b8d87017e15d41f5874f1b1206f4964474f81b24dec40e8d4c8b8b) (ReplayFast.packedGroup 6 0x32608891f880ef03ac7e9400d8c0e18341fd85d0801700346c6800b27624eb2006cd9300160a6c373400b847a002c00680e90206032403b9398801b032403b8d97001a03a400580fd06be05d203bc00d1b0a03a400583dd07d60fa46cd908b1b4201dc6cf40c9819236340a0800d1b0a03a406c800b1a9a08ec11f8ed31b1609246c8810101fa162c6cd8d891b2e04f48474141846605043558709001a36140e18d87019236340a181fb1b220b846c7938303d60942119c0c91b1a050c07480d9001635340308ef3007a4e0a064c0c9001a361407480d9001635341198d9104ae1ac4359823d0dde1c746c482ad037e0bac47342578192050211ec2ef1b2508ce064814303f700346c280e901fa36240df80d9001608f46a640c9801a361407480d90016353403082471b22040407e8d9b1b1206fc0a187491e1e1aac78592430192365400480050d3608c43da85fe828702140419380819303a406c800b00ea3532006c6c5001a363411f867103f5003607480c901fa3624362800d1b2e122c6cf81c10202366c1ef8481001635348e5814301b20184119834b14762dbc3f9822d0e9108ce07480c901fa36240808d9b0d8a00346cb84810916472c6cf814308d203640058d4d00c23c346cc811b045e08cc504400d82861cf407480c901fa36240808d9b0d8a11a406c800b1a9a00341ee88b520820cfc6d08d990ade46346c7829f0d8e07043f0858083f7050c39e80e901921b142348c83047e15bc8a084871b2e44d419f414381d2002c6a681431b1a1aac220938282871aac07480c90202366c362846901b2002c6a68141048a362c6c992431b2a1ff46c78355053e365c1ee87e10d8d050607480d900160d02064c6c50192365c2458d9f001635346c881431b1a091c07480d907721d740a08d9b07be10142048355212e184c6ca8d991b4217142c282a282834e64064cd910286363414d800b1a9a091c362846903f61aac39e8eed0282032411a801506790506005814101d107ee0058d4d1b2218240a1c6c51906050c6cb8487091e45020a1cd9101d203640058d4d02861aac96f938282871b146c8846901d203640058d4d0e7a3b4c6c592df09ca15bc19f83eb0b0e36820a0d39d020503a69d780e90286365c12b85c902820ff40fd8d9e8283050c6cb800b1a9a4ebc0a08d8d048e17243658d850386361c045806f038e367c73a8da10b72366c30986c31b1e0bcc14d80e90d261aac3598eed0e3a1bdc15793850ade098c6c58ecf069d1b2e17986c5801a052a349c00b1a9a4ebc0a086099b1a091c074807a85e7050c6cb834b0b9216e46cd81431b2e002c6a693af0282363412380e90c1236140e38d9f00f60d54179460988d216e46cd82570286365c0a08d8d275e03a40058d4d0916367c78683b91b321d742028355212d172612b81431b2e01bc9d781411b1a0a6c0058d4d048e03a42e48d8f011a18246ca803f237e021c6cc83f701ad18260a185ff86aa365a2e4c257275e05046c6829b001635340748061010a3c3c0058d4d275e05041dc8d8c8b8b00fc9c342578286365c9d282571b3e050c6cb806f07c20f6c6d08d99011e39d22dcc1432731095e0a18d9700de0f7c1f28d9b1dfe3662064c5750191050e0a18d9b04ae03260648da084af002c6a693af0282363414d824701d220720a1c337275e05046c6829b0016353412380e9153a050c1ee8da10d2615bc12b8d8f011a035c0358d850b721fbc11e4257828236340058d4d275e091c14d83dd01d21a4c2b78a9d1b420cdc0a181ed0c1e0ee42d5870d04ad16e60068c830386071c0df8d871b3e36247d3861b0d0e069c26fc4df031d08f60308f3683ef09940f58f4900e5050603693af001635340fb8d9b1dfe36642e481f71b364ebc07480c91b420a740058d4d02823d0a0fdc5b91b2507de9d7800b1a9a07ec6cb81f70ade161c6d0829d0c2608f42e285c984924e0a2e2c0e9001635349c38037001200fc01e87b51b2a362c3a2856903de1c741108263055d08f630983dd01d23f2a0fbc1fb1b2e4ebc152800b1a9a42e46c5803d04924e1c359871d272608f40fb912883f7162c0fd858b07fe44a22dcd081038e36122d6c03f0fc914569668ed30529085612281e9007a4e1c10a86f50d6508de11b8211807a3b9a007c04f1e5d002e10885151b223d7c9b88d8506ea366c9bd8d89276e4b541ee81bf08de002c00793508a2b4dec6c493a10b5a14546d045ad86ea366c9bd8d8906c616246cb93971b3114561b78d9506ea366c9bd8d8906c6365c28a93971b3e208c6cc458987f64e7a005c1bf08de002a0c2c3dd1f11050e6cb8d8d0536019c9db83d9001a1d846d083fb080236646cf808705fa050c7878f0b27120ce20a1c1c1038e36246c2937b030a35340a1904083ef0a946d084011b3e079c03393b707b207bc0fb8d8b1b1e09949c7870e83f707ec9da45819fde367a272c6ab0e1242e46c5823d0482079c1288d8e888300f406c933d00e6362412480fd1b210ee612380e91e890bce6ca803f048e16243f28d9905471ad4359871d048e0a6c07492cb08d23b246cf8589056509862a6856c81930a8c2c28d970ade032407d8d4d271636446c98261236e3634123829b1b1203a403d86fd23aa1acc37780c70e3a0ee2151c3f50c421832064c3f505e64ee46c9938b1b22))) (q (q (ReplayFast.packedGroup 6 0xe942d74db78bf631726d8c20b041a29e2096c12d0365369e0288334962f2c5c24f8b089b4b0fac7fd4da388de41026d0ce8115391d8604282991e1d1be63b086f89b3f35c477e90409b3b09744724d9b87a646ac1e74d9987f64512198c3310c9221226cbc547253d0ca619482609b2b0fec1cc4d93853603b498f824722d5364601880210271363e37686d91539363621a88b09b170dd43154d898232052a5b3c65f0cb22d9a6c3c5431dc104de097813700692bce0de8af292230f2448845818ce2160237ac03f0de91f6e07587da9b0b195485d4d7d810a4bfa6bdc1e325ad35ce2f18db0815315740544d7187c645e26b4c3a5275112f627d84bc865b130c196448f89fa123a6b2c3dd1f61358e1408eba8b13023c2c44d6189e64c526afc0db1f8d357615b92c29ab700e46f34d5189924c4a6a6c46b212934ce0c98fd4967719cc59d4c838bc23f7262ec4f5209517260d685c89713068c2ff4b47886a4bda00dc08900352d1607a9324968701a48fb4b3b8cb22e22599c4fd24f12ca610f822303e2437a588c0f120212c0e07891a495f7016475f4af381ba3f5a54ec1c325cd03a614380e894e713f429e44df84d24ba20d5c1110356137a51dc4e71ced28062e38e8a930b04d4261906492bb471433d484389f2210a499c5e11fc5244698d828a9207140c75a40d581aa2ca2474c5e1056e05ac7ee48798a063a4a3f7c437076914362f58aa8865b04dc196846281ab035443c92b91689035606a8b430fde142443c8b45168e19b459d8657140214342d28b3291cf1984286c5f10a1a3e7a25ec4bd08c1233627f890290f321e45a348b589fe3a7a43cc7ef10eb14248c4485588623abc26a882782424aca411c4fb23c920761a58671086a12423fec4ff26651fbe26481e30a7621d443c8e508fdb19b481e47e588063fd23eac541253d1f2618a8e91242e157a3dfd09d09d50356264842301aa14d427d8b031dee2bcc2d38b450b3a168c59d924516651d9627d914e898f13f493240d58846169c5a280d510ea21e4263862b0eca1efc581849f1622146c74e47bf8eca12743c5c4fb1e3d1d962d38b450eca1f3c72685091d8e2d1a312c4c91e3d131e2f58b470b4e3a6c5a240d58d0a1e2c3df80d5098e2d1206acb11168e177c57985dd1666189425d8b03062a0352312c6850c491efe3c58685175d1896312853c8f17178453981dd05d625723b2cec1168d1d863b08c570bf2316a3b0c5ef0be2315237ccc5918be17b462e46bf8412082c59a46a58bde1d94891468f8c1a172a25cc4b90c29187e280845e8c3b17c47d489330af5186e12f82008b7743943c845558be2051a23cc54107710f262ec8e5e84c3175c130426d8a123e7a12ac3dd080d08e6022831725a60252112c53f0c5a43a42e641ed82821924960416b843e088c2f08f32804f3e1c7d1401188021f540db808b037600440b59247004e408495740278faa009c0db416b82d61a0400887c90faa06dc045840103da089411c91b505c23eda11cc40d1a650896045852525761034273919683db05ac00887c90faa06ec0db822503da009a112c18b257507b631d86810c7e10041708fb7226e12d4699849702023b620b5c0110f921f540db81bb0222022c200818b05be149c78b861f0d0e19c42aa864f08f21f920a3c7bf0d1d00463ea81b70022009e0c58f1680231f540dd80111f4e188431192be80231f540db84010022187401340118faa033c34391a70bb600447bb4025885e197435240118faa06dc34381bb234e176c2de81470c36160c2b7806f00d610042f5850903220bb40b5853d0806062c29384691eb20044012891524b624420a3c7d50ca2167c30f40278316149a012ce4f10aa0b9c44240118b5601bc036806b00d2009c00c80250bd617642dd85db0bae0cd4112814700221d840f6826d22ea209c727885483db037406d8d5a8023004435f414784aa00440a38239053e07b437c41479b6e051c6d14011817602e41e48d5f1b92370c6e98da71aa24104122801084ab1d8412a80dd0792036c6ae461b8c361daa30fc4011f4e4184307461d896a4c5a2aac5551fee013430e861f02051afe6dc81471b4909b670a8d631f9e384a12ac25504da3ca43c582691b8e3f3c70c426d9ac2383c7e78e1084ab09b40f580930d7e09520a3c1bf1f86051a3f2c4250a791f861ee908e8fbb06fc0e647d589f213fc78b47c99cea022c0db90c309f23c5a3dbcd7d074e35ea3c5c0911ae235923b0c039008601146b4474f8bde4a9a13dc05d1e5d003e13d800e8e830fa42358339267e128205ec73f0d5a0ce405e80748e3312641bc86fd87de0e6237acd751e2a4cf2373d2d11dca3e5a372c1090da11b2e1f290868d8f4e1c1ee916c8d8b06dc02981b48373016402a81b88d37401c8204693822a488a304c25d262229fc8af45ff8222063a2e4c0f10b73014c0574581896e3db2272c5d1052a0fec8a344d7a1da3112247c63b1cd9121e2ad81408903176c12e829488831e4c39091250ac10ee618a855e868310fc1a6849685e7179c14b42ef811e2612059d2690a8e02ca157c37d0fda135a151c5e50ad9095e369812884a30b542368eb8847b127c74842338bb64c2c14885eb220d07ee54082e715c5050e2ed825d0ba105061c78fc4827b179c73240e981e601540588e5f1e09) (ReplayFast.packedGroup 6 0x3f2e09a88b51f7f0da46bd4f11850e3c4240ec4ab10393ede0b0853c8a2f10f428b92609667078c5994faf94da3e8e17589569f370ba449048d185d223427c5c1e302f93ca624f8b0a926b0ba479489349f130ba44ce4f8785d225d27bccbd1093e2fea5b0c65d0cbe2d827bbc17d021e05ea6ffc4ab20d1377e14d92aa97eb2fd45e74da99bbe36a49a18dfe9edb49ac5e24f65a39e30227afc43121a124667af891905ce246a7afc2e905d6276a7acc05900693cd626190709e530b9c9384f059e0a0a4275dcf291e6936360788292968f179c7f344a98a9619c421a84a9168e36341928eba8aaf19542ab4f51916a37e47fe4f37896a2332445c88b1e6e0bac4af4f4983ba0a2a4f3c9e705ce27fa7a2c9ff1e870ba449441bb80aa01640dd4f3785ce222a79aca7105d60a2c4ad4f2985ce0ba414589429e432bd406a837d163d29464528a510d153c6687b8537111e14f278aca031e1b0ba44964e5f9cbe28725cbc49f172d3c2691c89869e0b3cfc1494ee98842103e20780d6900f130c4038ee920e1088601980210441200e0f1880297d72fac603478b897e1e2a746c0d10a450476746828b02393bfe209842701ad3bf627586830c9d3bde1488e1305253bce0f080d69ddf221429e4ee9863e04da6b0c51909d6358443b8391072a494276fc2e901a9384670886169d4b181446b4e4589523632721c0ab0a0a06da40fc5ef103d23360ee90c3119a1ff23fdc7fb2311181630280d69c830aec752406b92661954281806a9bb31e443ce92a68aaf10d42ab4d7f8406440a6aace431aaa0e9c1d28dd89aab39041d58dda80bf017c6bf83a507563552721cddd1c8a0ea47214dc9917e14f200cc0191b913a7e00c8e9e9cef006473b4e8980323a226dcc0191b713aee00c8eba95f7006457d4137803204da466c0191199009e00c802685df0064177469380321a4a76dc019225d155e00c85569d8f00647d74ea380323bfa71fc0191c7d02fe00c80be9c6b006471a41db8032076a73ac01923d1394600c91829c9300649804d53803244c20e9c01903a518e600c863882630064098440d80321032259c0190965245600c8ea291fb006492348f980324952469c01922151b0e00c86c2918b006485342b980320ae245bc019202d226e00c9042912f0064810489580324012449c0191ce9223e00c8f6481af006406b48858032394201ac019006921fe00c8e4890e31e7c94f48598f521e7a427ce6d07924af241cc5410cce4ada41ac633077120c62f38f9a905f499c829482b841a459a410c5e701560a5240fc6a3260a185a223c37d222900be0178446902f0064960818d20b20e3c2ea82e1004e173c73a8421013a465a408c64d10e1203640682e1258120362ec838f0282173c2a98fa68feb416432484f7071e050417084ee8f6f00647c34615895e201a2cac18702590c8e00c808926be00d472480698646187a02fc7b71aa5006600c82db003201a402f406d8bd617d2011c2f9062d006602f8019101a01b441088170c2a008c33b81210fa21d9c17484530fea04d440f406d901a006402f81e3096a20d4036859510563b7c417480d803220c23fdc5090ff91e061d284d2819f090c636406f846246b200cc01900bd01ae830828a80333bbc00c889b00d61fec037888f11362164011820d0f0101be27f88970ca61a1c2f285d7107222541558edb0b32224a035c01905d22162011c4c92255006626480190a121ff43b28ee8803313248958019026a203486e87cf1c9a3b1c4088884803300643e887e721ba3ae448a4019899244ac00c8023027213fc090872100d621fc16082cf05ce08344278f6b11f101ae0f1912b0032008c09c84ff0a7a04843bd84ff03c62ccc06791890ece1c84037806b116e221416082cf08a6080c10688c511fa0d9c88082a2819f033c00c80b1036e05fc0c5918911a6428c45b4069899601ac03481e302f53bbe0f185949dd3008c00c813922553b9e27a906c9dcb0f7419c4a6f8bca3f8a036c06f00d642348bf850900d9165653785949db7196c76d4edf80de01ac8ee8509241e20d276dc5ed0be91656599859485e702ac1794ed98bca409205cc0b900e93b267748a9c8b2b132421185a30b293afe0e081cc8cdb19b433f4bbb8cbe17d2286c5a10a824a1a036c06f00da14349164a6f89f64d2a0ecc1d91775256612f82e49293176c82d9066928f25244ac8a6e823b10dc08e488b928e0ba453a46158cba197c44544678a06119a2d7c5af0c293aee329922b23d13ad6555849f15352af61d3827e8d432af435049959346265428589ba9d3f022c06b4dbd9b7a2c6271dc6830a69374671d8ddd01da374271dc0df01c238ea271c4e307f20c32732cfeb02890cfe1f5833e9893399485c4ba998922fec60b92f517512d9e32e8b669d3b0f6c1d384051e42025a74dc4bb09f6119a08fc083023d3a4622787409d1304dc231431b889e011c18d4e65809e399273bc445088600d2732c1ef1ddd397e24f8a2894bf0f8452f43cb8796404270cc65b204538560a183fb2071384e02a82229c230a948714e0f885218aa6f8cbf1188137ae2ed855b04b617326f3c25d1f01374e3548c3a90cf0fec4334dc9811a39d26e3c0831e11370e2368a9c82370f6c075811b1ecd36f6597850b16152fae5f58c309b7315642ad81368b5f)) (q (ReplayFast.packedGroup 6 0x77427f87a70cbe19d417387d10ece1dec55d8ab5154209b40ee84ff10aa142489083710ff92aee5688a911546209c55b4aa1954e43845504ab5956a438455d4e258516077427f818b21961b1480f88bf0dfe22ec45a432f84da40dc13083130a9a49b42eb87a70ca6239419791611c490cbe17383219d6a0cbc1908d529c4b197c33a82e70fa21d9c7128a9aa06f175c5ee4935a0ae09b23d3c26d126a140c329903b04da1e9c49a828b130a09b249ac26d0f4e168c49a904501aa16648a34ddd91f24c0a49ac7a704da0a2c2d187a704da2f740ee80d50cbe19dc3e8877b126a443c892849d116a10946ee911d206e3e1a892c0d50cbe24d40ee910f0cee1f443bd876709fe209c6ee8f86a21f2c147e9d0e11611209e94188271d5d3e1e58f90e1164537760ee84ff031606dc532c6c5117e189249aca6515ea4c8457c47a78bae09b4329876b04c2168c595859906ce2c9c597865f0322483c2f88509204a29fc3d3426d8b4609b47c3912504da24d49048b04926b09b47e98a031bba035449a865f0ca6443c2f28ff30b323c8459e823101662d2a887c26d11153f4e6ee826d126a0ba47e9505b83c63fd27e9c9cf12be0b04329888b0bca3fcc4d584312302484249ac26d126a25161748b2a926b197c136895f125a19dc16087cf0e52166475389c884db37741368945126a0ba456d80d505d2453c32985e51fe62b841be859923c22b9a49ac973129a259449a86530bca3fcc4b5837d0b3247844b84945928a09b41748ae2928b25b4136cfd305d244946ee826d0cbe443a136cfd305d23774136892b21c224c2136cfd30cbe19dc3e882e920b61f3c72687670582377432982e722be25142f28ff3135210c43e2853f03c60a8c1898451093a16641b389c70a7609b44e9515f9fa6197c33b82e90fae1e8c95090e12425443e33b87d70f4626342cc910ea0b744d47e9865f0cee0ba43eb87a31bba26d495092149fa7377406a8fd3226a3b368818ecc9fa7416c6ee80d50cbe459c8af910322d6377406a86770fa21ea43bd865305d616645788a710bca0a8c7f9853f0c962c74941837d02fe3f4a8b3cddd01aa197c8af910322ce45ae2cc895aa2cf377406a86770fa21ea4175832f0b32194c5788a710bca23b45a08ff3049e17bc72e8b1ca2bf197c33b87cf1c9a2294503505ba24a377406a89f72206416a7bbc36f06d605f47bb93589f0f3e1c574496785d2259a8a7c2eb14c537761308b5d229e37741749274a29f09845ae8faf1bbb166413083670bae15343298ff31bba078c7fa840107f207fa8a5ca6b05d62552898d14115c5449619591310bca0a8c324854f0aa244928a3cb2b22062c9a892c32d224a451a898d131225d451e2618e88a26b44d44fe514385d225ea8a0c2e912d944f6174891ea26b0ba4493513189f61d943c583f306564d2479a852692772c147578b1e91a3234449d512f9cea24fc17389569ceb0bac1748a6c926f253c173893697ab0bac1748a6494f30ba453c44e584ba13925aecfe100ae1202510c6711ce9239616388e483c3078476345b1a14a16c45ae8bd5253e2882895c6a918152396472861a97572ff460c8c4b25ea2eaa48ac91507ad449604688ec87130e2406b5115855609e26eccdd921a93c4602a8f10a22310c43e2510f9242262c950896690b30df442c510b86aa164a42cd10f10b24a82881d0dd24be4a82438c5430f2a21c2880d233179143f672f8a40a04b0aac2fa46fd882e1bf2739cbcd062a2e9a206c40d1ce5378612e9024801736b46f0800a8eaf0c543ab50ed86262092872cfe100a61202871c08f019a10646cd50d1a1a222f286fc035072e009a2bdc5410af54346324913c8e171c2c30b50bb8802149a1e1c3c30bd139de87e8e7709d942b60c584f908860e5c27850a5a14a47bc8fa43118c8a190c18850a781a21832852cbe322862f7a476d20b052122b645688ec9c0f071c703438d871a3f127b2cf65187119e65c18678a1472e0c33b509d986628f41188b708937126c0a984909bbb45143474d858aa63612472d2cd236e23920fcc1f9237e036c6ee400d801a173284bc5cd0b9e023c3db4f3985363ce284ac4750fc13ce6072824705670acc79c80728e370bc48ac46fb81ca0a6c156871b0d5e1bec906508f87564312846d11121a9422e01d80390015421e07181cea1030fcc29b507997fa30642858c52897317bc25c506d8f261ea4891923b078d385e21b8e17060a13c25bfc5ef0bf22dfa834c7930ece157c832c63308a920d641a926ea0b716645804295811a022414a50598a0a3daa829c5470bf24a7a547c5e5151d412e5e9849f17fd41162f28bdc9e533ca457e5043826a386c09b903d858e0964812c5ff05c93c1e2738f06930b13fc4c24e17886e385c47050239dbe266a810c3130242119a223c315088d406617380d49bbf091c6ef501795fa20bc5775007961a0ba44cb50059dbe26fa7e7c0db1f9d39062ef8e40909f14144274a5f81da297a26fc0db09bd3f760758fdc8fc3038c3f04807a19a201a128c66304a1139627285cc816717e40594ff78112035a7e7c0451f9d3fae0e292a280ef070403b4237848a08da7f3c29927093f862ed922483b712c40ed4fdd87ba10127ecc24723a93f5685280d49137226c0da4fcb89763f2c90c4fd3a4e616d228bc4b10a2d) (q (ReplayFast.packedGroup 6 0x27860cc89350ff617e457a90e113c20352098c7e30fa21e4c4f080d5176e04c24f0ca7b0c7a176c89f90c31295276e17081b69297176c12e90390c0a00322fcc199126a1f8c3e887930fae178415b894b01aa448c2fc89e09297252c0cc47fb8fc61f5c35187d10ff627d44ed80d50bf22bbc3c980d52246150c3d485af165517e63f187d10f521f5c2f082b71aba0e1430c824f0bf24074528859d15e129461be929693b71fec4ed49f58ff61f8c3e8879313b6035457789e7976e2bf24f0c6190bf2167419249db9296261646c82a504ba1f8c3eb86a30cb22cac2fa82330be22c9a3fdc98513b619544a087fb01a916be2f785ae8ff71f8c3e8879322460c4c72290e1162612ec83887fa93b726143f187d10f26262406a90e115ea2edc58249899fc24394240804b11b213241768f8a930b357415b85e10fc61f5c4a580d50c3217ac31582dd0965252e15b88d89283176c465453989fe430c0ee85e1084614e489f889323cd24d60cc80b30fc61f5c35187a30cb224d459a90e101aa236412e82a5046617d42f88b30926b2b944ff82b711b20354829859d16612396174898290eb0b9c174894a906b04841898e9a8ff74a7458f432595e20c54580419983320c940cc9249016606643fd883515821f8c3e8879321fe0c4c17392191f4520d605981990ff620d4560483b841a29d241ac7e30fa21c843c986a114da2a042b292271cea0c4c090893f08ce3b9c2558ab1253a2aaa3fdc199249202cc0cc8ac1106a0b9c57782e70fc61f443c987fb15f920d605987e30fa21e4c54d8a8d0ff70c5435085648333066405987fb0fca48ba3fdd22f0fc61f4448c89e7106a0b9c4fb89f524ce12743fd48358f26277c4ed89e10eff0c5441a41998332239425f883b10ea0b9c3bf4875897e20ec43a48e5833202cc9588db1126a239487f918f062a4a2a49aca8b152a2a9c32f8315214123963cb87d70cee0b9c6da487594f2252a0ccc1990fcb21d43b241998166066226ac3150ac906660cc83b189921fea0ccc3b103c606621d8c7e30fa21e4c4a382e721fe0bac4688315129d06663f187d10ece1e4c75588d109920ec41748bd5033208f4279901514d10ec68d891c70ac906663f187d10ef61d4c1748bd522960c5421890690332068426a83b10a121f92192c32513c920ee09a88cd107635ea45cc9c505d22ce242aceff128120ee88481671ff91e9e33985a88d53022c04784ee8d3312d445c44af953e2c0222dd2bb2395115e0708e9c873f420429e4333886a12bc744432f85d226ca190c4bb1ddd0a8e8618885157109b628186988263443c06a410d8a4a2e54200862a816702cc09885a304da17940868b7316ee166432c8b6f0be217d4152829116e2093c70c426d826209b4145810d84da194c27f903b026224d4059810d05460b9c06a90e115d90a8e54290e1151504c61368a7f01660a8c5bb87e30f9e393405982a30b4604342cc8fa916dd043657482e7150d02ce19780b3021a04c419086110cbe19dc3e78e4d0bca166419982a50522093c51e8a511c322952199c5f5147a4a3c2f68a54865f02cc08685a3147d0c861368a7f02630434136828b065e197c136810d0cee0984189854d24da02cc4728131073e0c84192c2e713f904c62818333064a04c401a845b030e2b1a1cfc39f05ce27921cfc7d10ece4262197c26d0ca6175c8b0410d84da194c27f903b054624d4059832f1e36043487091f0865f035450390e114050a8e2eb8bdd04d902ce059826d05460cbc537828a865f09b44c280b2854702cc195826081671e9c160865f04da194c19785e510762a3c05986770fa21dac1cf82a30a7e152c22b865f22222a421cfc39f08af168c547883b04da0cbc2f2865301661dac2cc865f0cee1f443d490a50bea0a945e482912206093c5c98e5d17790e7e2cc8a8f04da0cbc2f286530f4e20ec1cf865f016619dc3e787290ed6115c18987d10ece12742d182c11522181c21881d508aa04841b7817502760b5c118909d17420df435482cd1c3902ce19785e510762a3c13685a30f4e0b0432f865301660a8c2a5876b10aa2f5c33b82310f9e16c639482d281672a3c2d1883b08ae127413687a70582197c2d88ba50b3221545ed8bbf17ae0df411880b31885215661d8c0d246a30d22d8c3671169115e19784570546152c29f88550cbe19d43eb87a30fa21ea454785e50b462a8c2d890a5049e26242fa4aa38cbe19d43e887a705820cbc22b82a30a7e1f142a586530bca20ec547826d10aa1dac2188a919816440c604445790aa20ec1368a8f065e179432987a70cbe1dac2d1836f08ae166430390a506d617d46c182491c3d115e18986750fa21d9c7928457059a1664303836b2256387a42aca8f065e1e9c41d85a30cbe19d43e882c110aa0c4c151853f0a961f1432f86750fae1e8c551843115222f8a551cc25183e414c60e48558cbe19d43e8876710aa1f5c3d18a911e4a307c8298aa18b323072548c65f0cea1f5c3d18bdb20a616645eb4a8f865e29fc1364855984a3c945f1483b865e2a3c136432f8f4e0b9c197826d0516215424e88b50806194c3b58e250ffa4a4c28485a321861e9c32f86770fa21f3c3bd872915222ad484982a524fa1fec7b1883b152a0df456a4a9195a22a445518f5f156d2156329826d0b460cbc145876b1c4a) (ReplayFast.packedGroup 6 0x229444548018faa40fa20ec41d0faa1f8c3e78e4d207e42a42ce8eba883b08942ef87d509fa435c20e88010bd639046cd85fb11130fe406b4801844a107427e85df0faa1f8c3e8906d207d1f56112880d10aa22243ea82e90cb226144358d7f04651f564448855101a1f8c3eb87a3044a249c4b689b7100209743ea90351d4a26ca444c855044a10648f385eb1c9d21d60ef8ec690ab20348974199871e050c3248198901b2ccc112477fa2960ba4461914a8467097470a903501ad08962ae82250466203411282330efe154c1748937207217ac7278982901b203432f80a50406396c174854312f9203617489648eff089411980a504063a648a1422584662b6c32f894f014a080c72d86770a861f3c06a8e4d17aa09742ed822515f108ce11982e90efe2cbc05282031b6a396c33b85430fa203543c98565062a2154584477f84660294101877f0cb20ba47ea477f8cb208cc052820305d21f8c74c8e5b0fa21f3c3c98e4d0aca0c4c18a877f15fa2c9c444880d043d20d62f588d6901b1f8c3e782030fa21e4c2b283131c9a14fc58590390bd646bc406477f814a215444d88d0846721d43bf82331376029410189790cbe19dc3e88441106a45f2119c0a5040608ca43ac9630eff1964052820310ea1f8c72d87d10a861e4c39080d512e61594913877f062604844c68e9b136921d605282030cb21f8c72d87d10f9e14fc31986350f261c843bd8e4d0aca0c4c18a887505ce0b3c09088e51dce3a6c6ff893f134626548f1814291cb0b9c49c889b8bb60974112487584061f8c3e887930aca21d44ab48899b0a37fc0f9900e90eb0c544a888558ff6087a128ce4d0e52094240bc50b26d1115618a84548fab17c43ea480d95fa3cd458c47f593620ba459247d390ea2a5a3cdcff920220de2393cf9f08d615e230dc55b0c3518c627c8e768ab313d470b4187848e061a1c6c559071901a621c8068823b193408e462f89fe226a191c053064516be279853c847b03ac7964199902e20343fa418787ba4752074cf2b01d104c60798ff6814b06640528187026208f41d7ca43041a30fc2a182a39cb6197c5bb423d830e06640598c3083330ebc7e583af033202940c385af1432289c52d8bb70f321db411e82a3146116be1d78199014a061c098820d0b5e2ec42a18e5b0cbe2d522d7c1dd09fe16bc5ef854321aa3b1472d8791024218bc3bc9163036a477c5e145af862a1dfc4ae85650fa212743cd8677116a1c9c3188403059e446409080911ff90ebe0cc80a5030e04c41d78539041a0ba44e985431d8a396c090865d21b226821d7c199030e04c41d7853985d224c21d7c20d11ca0ba4119c993062a428432f89788333061c09882331f96061c0598bad17a6066409880a5046613fc626853918a20ebc1528b7d0cbe424c2018624875f240437f8b7d21ba1f443bd83af02fe062c9418c1a875f13fc0ec87d301ae22d41f987fc846702cc8fd40a5833202940c3823323fe04c2119c19912fe26220c3c98b125a08cc0988199016602940c388890fc61f443c981d5026a240c8b1817f10aa1f8c3eb86a30fa21ea432c83af0a86427c7ba85af147d0ebe75987e30fa21dec5f783af181522263f187d10ef6075409a8eb322c62fac5548ba90bde30aa0c3c92d033208cc052898b0262061c3dbc7e30fa21e4c3db88559112083486a8ba28f6f1f8c3e887930efe21520c3c0b3014a30ac8708c2c814b176c240913f0112029406b8e150c961edc0c39066931f430c27f8d6101ad262e1d8823292ff29ec31e89e0925b17e40cc4855979247f450e45f98bc2432415b88551c9d0e1663e8d1704923392119c1310bf206641c2892d0466250489a82e90fc61f443c991fd136925067f08b5d21ca008477389350c920cb249ac1431c2a0e62119c7e30fae1a8c3e8879305d2249c10690d51d32159449a831512fe25f4119897a926b26344c7898b04670974119492d81660ba44d843858332357412782b70bf21f8c3e88793026223644a08385125a0ba449a897d23fa247a49ac7e30fa21ea432c89bf0a8640747ba8934937f24ac1068e990b3a271a496c19902620adc46c87e30fae1e8c05982e9125224b44df49418fc61f443c9894105d2249c10690d50aca25f418a898c928302cc1748927137e02cc3f187d70f4624b64b79053248122263f187cf1c9a196450a88a514251f9632c892d237a273a3bfc7930efd17e63f289410fc61f443c98131033217e489e820d21aa262490245f9928222243f187d10f2604c40cc82e9131217e4870898d12560c544f3c20d22f925064448131033202cc4c482e9137e43844e048899112066249ac37d1249222686482b70bc2393c2f5862b1c1e105620a80d6826304c4597813101662be40cc8889126a0352444c941026202cc59c819915f2176c7f18b09062a29ec444895d03b62c5a4f0c5db227e120470a8ff6928304c459781310332262406a8af9016624d659c8db5213e0c4c18a8b09104a3cd474d864d0872410a3fdc655128117e64e78bb7131d04c649a81990ff617e409889e101aa279c3f187d10f2649dc89149e78fc61f443c987cf1c9a19644f388a515e927860cc81310bf22612098c5f9033224d43fd87e30fa21dec3c981dd09fe278409886551282035489190e10626391425d9177162641c428492f51f0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7407d8d6d00c203d46e58039010203fc70480d907ce1d240df8dfb12a20ea47158d6f0322137c20d4951812e09a420dc2e11c410f9e1f583e71c5238ac20d9136929f0404711829d01f635b403080f51b9600e404080ff1c12036467783511c520fac1b2933d0d561acc39e87490e3a07040de81bf1c6238146fd89451c1a09cc6b382ac928b03ec07f817d022e03344a28469091a121419c82f715f5251607d80ff1f5924fe77491968e0f1c1c8ed493383162522232ca0505d224ba006cb3f08ca00345618c36801b24cc0068c470ca6179449f49378bca186e12e861a801b24cc49b85db04ba003431e893f927e1dac61b493798ae31645c08665167e315445287e70f2624da385c8a50fd61a8c81384c50e1612e20c6c18d21bd24fe2328b3e927b10cc95a49398ac61db48324937a3fa294a499cb3f05ce2b3a496c6630bde2b4a330c6690cc22e3a481c97702462d7a480c2e9138523f627392a88a1b196c286457587d615d49e29153002a001c995833a91d3224c044801091cb2e2c0508b7891a34bbc46892ed139629da468ca4b25da2b2a461c93d1b7d10368cb840d1d1908ce2a6823289cb153470a41418bca153453f825d04c213940a08b5c804f175412e82b71aba379c77b91d9075e01540fa8e8f004e3854119915c9167086c10c8034914f422c03a489b9e1226e243fc0e300f52156033808707c63c3a41dc3ab10631b043b186bb0e723c2c17c818504aa0c642b7861124b10c26087830915f5207e26b80a117d515f62be8f9e901b419c32581428fcb190417246a5862a1a923ecc4b10ff90a3697c828d1ccd1f061d58e6b03091ede06f87608f670f6c1d287cc8eab1b5439e847507d24d3c8cc4751807e01d498f80e31c1500be0178e788bc7178c72a472f80c2019c6bc472787ea183237ec7c10b251b2620086c88d2f38a41f48e308cf7171c30745518aa21a5c412456d85e219ea2a8c5e50aa208642b646978c92400c43f467b9b1a3c12316c4f710611876330861c87a3100c28483d0864313ec19046278a8e1eba30dc54d0019181631385a88bfb048c51245bb8b7620ec4f645bb8416083c501434387260c7c1a145958b7645ba2becf1322dd15168ab845e8a7f2e5c5c84505a3da0352220d32900450a262f3828901491076046808905250e363cf87e70e4d0e2627f81d71ed10aee099803484d70d7c2c9422b8456381c6fb422b838607146fe40a78b520d241bc40a1844a0754112822b0142029c31e931a814f089411580a1014e02ac28281b70116179c339855d05c2443481a88210a2a0ebc4a5826b208e062c750910b0b5109ae05f9207027908b61b583710ea9029e0558505036e0adc170910c814308b4112828b044a075411585d9044a14141c4822b0bb202847da90ea8143089411580a70aba087c13582bb01421f642ca841d05c20b7c1c68035236e186a20ed1b3083a41fa135c67304d6496220ec25f00690aee30282ba871318f434340a78266029a15dc5d90712172a151c5d90a463c5c2be426b845608940ea85d91d2e22f4774826b01a2028415d810311fa059c8d4426b917a176406b8ec70af908b6599822b814a080c112822d093a09ac11582a3044a396c7598b66854718b433b87d1088240848be422b84d608ac2a2853f014a080c1518543083914fe13580a5040615741d782d1044a0754762812122c624d429f85531706396a151ce39054515161168225082b12743fe88b507e6430c16ac42501ad09ae116849d014a080c1128db50cee1f443c9856506263cec05282031b6a19dc3e887930aca396c2a180d50a7e08b424e855d05a208941358aef062a2bf2135c5db075e13fc0ee88b514f606ec31f822303e21cbc2e8898f0df908b605282030cf61f443c98565045a0c4c90c8224845b08ac11680a504061574168867b0fa20b54135853f088204843c990d5075e089420a841d8f6e30fa20ac1d522c624d21d7c03323290c9639780d685ab0294101867b0fa21e4c1128565062648641168db5202d08b63398225014a1574168867b0fa208b40ee84ff0376088c0f781f5040608ac22081211ffa4db4146876b0c76430c27f84c90c4a1ff44498dc0845b02942ae822503ba13fc0dd822303e2430c10182d11b6a19dc74c8e590fa203543c985db0ff637ac2b2872f0c0a0c92115c2250aba08ac49982d0845718443a880a50406105411583af165d08ae32c87e31c9e46243e887cf07da1e4c390872921aa28f406a8b71058249f49138e991cb6159496282d5045a08ac02381070a8a17f43d986d90d2e46e4459882f114d105620e8225014a15746f184ff03ba06ec474809f082a479c44988768ea31574112841d0c33378c30c8ec71bc6479c20980d68c33178412e872e883b1574168c21f0149089611282d1083a203459742d1883a0ba44bc85430cbe15741688e5a844b21543a88225083a47ca112c41d044a18648ff47d585d225e23a8c85501aa1d4420e8b2e8ea3089430cc5e709fa1d44343863d0465107611287e30fae107444d87d10f26435410186190faa179c40f880d12891f5644d87e30fa21e4c86a8203083a1f5c11285e7103e1f543f286198bce432415b8c830c32028c2f5840f23cd1f963f2895e91371f5406a82e90faa20344da48018e663d9a20ec41d0fc61f3c72686591002) (ReplayFast.packedGroup 6 0x1c3200ac26905320c140338253205e079c00a8e0d1c7e111413787b7038a071c70281171bf509be785833908ea35dc04cc14d1bf501de040806701f638b41ef80d90382026403b8f0f0eb216342028d6d075608f61b78e268133046c07d8e2d07be08f46b680f91c460a64710826f0eb61d2c35c80991c560bf41d386cb12c5026607d8e2d01b2171c2fb88cf1c1a3a2c13182e1131a02622fbc3a30756219c1828e2684df03ec71680d919de101420483a3074e18444a88e2a847b046c07d8e2d07be036401c858d0d761d7420283a3074e0eac7158e27060a219c710826f033e024a08dc0fb1c5a0f7c06c8e330236388c07c8d6d047a38ac1d387c1080908f6719811b1c4603e46b680fd1c12019c07d8e2d047a17dc3e587c18b1a1d722fbc11b1c4603f470481c101f235b407d8e2d07be036406885f30bee1f04713858d0eba1e1c20285130746133c8a2458d8d5e357a11ecd6d1c12020407d8e2d00ee1aac6af411b8102019c07d8e2d053a184c52f823d0eba3824061c6af01ee23c2001c4e91c52019c71880fb1c5a03cc0788e231c12000c7158087018638cc14e86130479030e71582fd01e238240798e2301de35b403380fb1c5a38c42f5811b0186389a08dc3df007e1ecc1d28dab0eba1d6c08d82490e721d2c14c83191bb235a2061ce2b05fa03c470481c101e6388c03380fb1c5a0f7c06c80c31c421d84785833908d60dac71740c380ae03c470480f301de03ec71680c30b1a0a048e1458d9ada359c9c68e0c8187070406c8f4e800703c470481c101e6388c03380fb1c5a0f7c06c80030d561ad4357873d0ec61d842c6840514be388417b83a310ce38ca001c0f11c1207040798e2300ce03ec71683df01b233bc00184050812297c1d186111c662544710876101863c2c2c6495190ce40242c19138818703c470480ef018635b22c6c0fb1c5a03cc7118a5f1c660f7c06c84090c2203bc6b687b50ade429a001c0f11c1203bc6b680fb1c5a03643ae8f0b000603cc71180ef1ada03ec71680d1053a0a647198e210b8e16341cd82f70f6a15bc307458d81e6388c14c8e21053a38cc0778d6d01f6163471644e981f638b471883df12a22614715830b09d2372c07780f31ada388c14e8299128a38cc710875d10ce1abc2c6c0a3077a28047138d670b8913a671880fb1c5a0f7c27486bb0d821abc3b189451c4603e447844e99c6225444c28e2b061603342748d6d01f203dc7118e09053a0a647198e2110ce171c1d18e87119e1eb427b8e0d1bda45cc0f88f5889d3261471580fb1c5a0f7c2c68e2301fa13a22c6c30b053a0a644a28e331c421d7443386af0746356c153827e89d3261471580c501f638b41ef80d919de38246af86ab0d621ad43c186ef0ec6101420483a30932133c288851308d217dc9658e330b1a13a46ba898d832a38124c2c0fb1c5a0f7c4c2875d0eb61abc3a5898d1c4603cc07c88f11b95263607d8e2d053238844c587b109a2258a4c2c0fb1c5a036420283a51315254607d8e2d1c620f7c3a48dcb01de03cc0788e23128a35b470480fb1c5a0364001c0610eba1d643578077000601d24a2c0fb1c5a03642048a5f0c2238cc2c290a68e9303ec7168e3107be036404089451bf6018c0e387490d9a1d64398840507460eac1d38e271c561264267851108da0d4e1a98e2e928b03ec7168e3107be036406880cd128a382407b93ab1ada01844c28dc71c0a35b401c8e2301f638b406c8d5f0d5a1ae44a883ab13170d5471349899ada00e40308e2301f638b41ef80d9074e115c20282690eb238846e38962928b020407d8e2d1c620f7c4c2894500ed261607d8e2d01b21aac3ac84050756389c1ab8fc71ad92516030807d1ad921a66f683e7930638aa0aec19d1f86494a086c15d1bf503ee06c80f501f6372c6b68039021a01d21d9d1c11c41072e1aa8e28821b1ab435c86ab0e7a1c241f38e3301f635b407a8dcb007203fc70481011c46036467783b3021a031406381c1037a06fc7188e051bf600441708d6f1c422544715907307523834713894506a238a2086c6b10dde03fc70480f51b9603640868ded033a072a086c3b31c5e1ab435c86ab0e7a0f9c71980fb1ada03d46e5803901fe38240808e2301b204341ad8e2906ce389c6a68e311306024c7bd84df04c621a24c1c191032a25fe9838e0492fb4674702495da18a233c131826910d338342deca011c410436715894f076638bc355873d0d5e0f9c71980fb1ada018407a8dcb0202388c1f1904125b21edc234846b0ade388471891491f4e16f4214810c87670f9c71980ff1c1203d46e581011c4625744348ded06b20eca4b1c2e11c0921a635686b904ea21a24aec1c1037e38c46fd847f27350ece71486b10dde1aac36a83e71c6603ec6b6806101fe382407a8dcb0202388c06c83b307c61a5c715895d08d211fc6fd8a9d028a3814082919d0322072a4aec52d07423f5c70243b38d561cf435787b71c420ecc234939b1c621d540a98dfa87670ce47d8904105ee389c71583b310cd255e1b88e2e91e3357c6b643e78202388c14e80fb1ada018407a8dcb0072020407f8e0901b24cf435583e71c620fb40e0874887cf040407d80f51b9603fc7048d6d00724cf435780611c460f9c70281bd11e20fac4a7c35b1c510f9e35686b90d56253c71381011c46)) (q (ReplayFast.packedGroup 6 0x102208bc0511b9603ec71680011c620f7c00180d90382046c6fd81fd1c4e045c137c0011c6211d423683531c5107f61d590ef1155073e0338e2880a303ec71680011c620f7c00180d901e23824028811b8382362423481178a221cc437881cc80a303ec0008e3101e238240778d6d01b237ec3ee86ed0dd21abc3aa8751131638a2000c0011c4e03ec08b807d1ada1d4435886ef00060144704827b01b2073a021c3611c51001e6b6803f0fe1000608d8d6d01de372c07c8e230006014408b8e0904f603ec71680d9008606540fe8e051c56031c1ed845705c60004003870f1c41010e08d8d6d01de372c0018051022e382413d80fb1c5a4b44378876304de010c18183051c5238ac1d38fdc84df03ec71681171c12000c028827b25a21bac35c811b1ada03bc6e580f91c4603646b5809504de0e9c1828e2a84f706fc13acd891bf5010e0778dcb0006191c32680cd19de010c0208e0d1bda044c5a1411b822e01c408d836b02f507f60ce85fe8237000c0288d88822f046c71380cd01a2231471188b71b9603dc6b680030c8e193407d8e2d19de357c3558709022e0e8c1d38e2b060a23f49468e050b5609bc3e381971bda044c02d803515f607f4706902f1c4109be00180cd04e6383402e88f88237033406888c51c4622dc6e580f71ada000c323864d01f638b406c8cef0756046c7028829218a065c13182731bda3834089805915f63e3c17b855d22e1046e06888b71b9603ec71683ab019a231471180f71ada4314063c0030c96191c3268cef04d2031a028c0fb1c5a11a40288e27023635b498f86ab0e7a1b546b28e29091609bc6fd415d9712133c27387b11c55046e0288e2708d2036407c80ef01ee046c7118dcb1c1238a423d848b1c5e37ec0df815d1bda013413a86bb0d7a1b643b986ef153a12843ee8e05089206446ea427581f638b44558fed032a09a420d8e048237014471380ef1b96011407d8e2d075611a46b2873f0e961ae4153411987ba072a063cf551c410146234800301f638b40288e2f08f611fc7148dfb06da35b44878e7f02350146063849d0006191c32680cd00a2046424b830311f1046607b8e0901de372c0288469000603ec71680cd091638a40a78ded033a01048068e2b060a23e2063c469000603ec7168d6d03be382413a8dfb0232122c7f78e2900b6243c37787750942112413d81bd018d09ee7c992d084eb077c70480d9037e3d4c137c4690006046e54e80c785be3812001c0fb1c5a000c13a8dcb018e389c08d826f19de0f841ee83db1c6638a4715848309120ef42e1426f823609d46e580c71c4e015c13d8d6d01e2382407d8e2d01e6388c00180d919de09bc99e90770d6a184430987631c6610147d383a3060e15fa137c11b08d2031c71382751b9603c4704827b1ada000c07d8e2d019a33bc01d803d1bda38341378e290fc237ec24684850611046e07d82751b96046c078800301a24aec2d7852484df262c063c27b1ada09d46e580f11c1203ec0798e23000609bc3a886b10d6a1bbc3b18945018e421a13ac7b71c4e09d406680d1073638244628e2304f635b407d8e2d1abe431435586b504c609cc13487330ec638347108f031d1638cc2d585c71ad238aa3dbc275019a03441cd8e09118a388c13d8d6d022f045c86247ad87b638aa13ac0cd01a2000c1cd8e09118a388c13d8d6d01f638b41d183a7075638ac713830511fa381413a819b0f8d0f9e6778686873709ec6b68039000603ec716933d0d5a1ac435a86b90dde1d8c5798e050f6e389c1f383a3074e0e6a1f3c0fb1c5a03643d68095080a37b41ed83e68f6f09ec6b68039267a1ad43b186ad0d7203ec7168003075622ac3d987ad10d117fe4c18dec84f7000c07d8e2d01b203bc07b8dcb1c1209ec71383ab0f6e06440ce81951bda38144c185ff1c56133c1ed88010f611ede0778dcb01f638b413d8e27075603dc70480d911561af436086ef0ec6101406392d084f709ec1ab8e2884f703bc6e580f71c12046c717800301f638b406c827b1c4e1edc1d183a71c560c1497188fd099e38140ca81bd0f8234cc0c18ded02161b2a3e0cf7d1dd51ede07d8e2d07ba03dc70480ef1b96046c71780031fba1d743ad8f0b0e961ae43d68ded054e002419c870d88de1b2e0a78dfa854f03bc6e580f71c121eb46f680d9012a0a9c0c885bd832a133c13fc5ff1c0909ee07b8e0901de372c07d8e2d07563f743ae8f0b0e7241bc6ac8dfb029e37b208dc37704f6372c1af8e29000635b42de811b019a034470488c51c46357c35686b904ea09fa08dc27b1b9603ec08d8e2c8b7b372c6b680fb1c5a0f7406c858d0dda1d740cf8e27080a2bcc1d183a709d338141cdd2e51c550a9e06c87ad012a35c4434419f833e20a213dc00306be01dc137c0f31c4603bc6b680fb1c5a38a41ee80d9007e3fec03a856f0d6a1d8c13786110c263e9c719426f81f638b41ee80d90811094e1af8e2882370eac03b411784c609cc1348e0d04f6388203bc36b1c4d000e07d8e2d1c620f7c2748e290006372c03b8e0901ee03f46b68e230072005471583a71312115c1538daa802b03dc6b6803901fa388c08d80fb1c5a0f7c06c8015080a36ac3ad8d670d7209fc13182690b79005607e8e2301ee35b407d8e2d07be03441d183ab0bee389c7108305228a0e6c2d580150b1a) (ReplayFast.packedGroup 6 0x1d8c4c18e2b07b6000a004c0eb0002022405685b907460ef471583db080a1d743ad86af0e964cf47dd80091c1a0e041408893220900be6b68e2d1c1203ac04c8e3102ba389c0b28191033e372c0d48e05037a4b4437786b11f763834017817a833f03ac01c8d5f0d5a1ac435c86ef012a422457983a309d100be0c88d6d013238c40ae8e271c5a03340008cef03520f3470281bd25a21bb437586f10dde1abc3708763267a00140c184cf1cfa3a14714890f1fba15a423483a31ac6087c0178f111ded02660ae8e2702ca38bc716819f032207f46fd814f1ada0264704823908d6072a04cc1fd013108e66ba86ef121e072a0fece2d02ca38bc0ae8e27047207f46b64239833e0644716815d1c4e0d5c7148239018d067e71681651c5e0574713819f1c1205346fd819503fb072c07381c71d061d547ad419f82ca0574713819f03920dbc0bd419f838238b407583df02ba389c000814f1ada014420283a32022372c01c8fa080a30704028875e82bb05947178e2d02ba38c41ef82751c12067c6fd814f1ada4c7c37a86b503221d8c0fc87cc833f070407583df08da067c28884cf03fa38140858dc31a9e1b740c8876303f210120fec111031e06440d481fd1b95067e07587890e621d7c3788405033e1f7213ace2d02ba38c41ef81651c5e05346fd846d04ea071c7028b89099e14440b087871ada1abc98f427582ba38c40b28e2f1c5a05346fd8dc31cfe1ac498f819582c235b20aec2751c12058413a8e09029a37ec7168d6d263e1aac36a873302ba381454e8469032909d6189816504ea37ec0a7837907fa122c29242759c5a09ec0fc82751ada0a9c3ae8fdd04fd0a9e71681651c5e09d46b68f0b20de09fe1b18e2884f706fc716819125a21bac37086b91156372c0d490851c0909d609d8165039206ae038817a82cb0594129419f832207e20b2c36b02a637ec0b28e091c5a05a46b687e108ea38c41ee80eb096e0004713803f263e0be47fd86ab0d5a1b540cf8dcb04ea38140d481ab074202b47c285b884eb1f84239847700c2020c0858ef10d2a0b142a487c50e560b4a137cda11ac908e607587550dd21f720fcc00107460eac0f9c5b91b95065629084cf1ada4c7c35587330f62497471540fd829a3822066c4c31c5e033471680fd03e6389c83881f91c520de4386819483f30d8c6b6931f0d6a1d8c3d98e2b259612642c283a31c660f843e64195898607cc7138e2f019a38b422481f91c520d8c6b6931f032a1ac20fcc1f31c4e130c71780cd1c5a11249a041f3898638bc0668e2d089200041938459063e0dbc1aa8d6d1c52046c6e583b50b71046e6af86b10d6a1bbc3b181f308d611bc7188dfb029a38245798fdd1c0a0e9c47e8e2a81fb10d41da80cd098603f47148fb308d238bc7168449000216e46e5811b1c4e0dbc6b681f3921e06563ba84a08237359402283ab088103f67d98e2d089200041b183551ada389c8388879007e4c7c24c85b90d5a38ac6aa873701f903ee98f83a505f6459435640cd86ce389c0668e2b05f603ec2248001098638bc09a85b91b9601141d483170e6a1cec39e86b51abe35b41ae814f1c52368c6fd40cd92ae03ec00083ef08560d9c224849d20e20e64186849905ee117c714811b08d2033208dc0b51b9638a471383750c4235b47198d5f07d61aac39e8fb0822f4cfc25140fb81f6253a07ec2fb062d03ee2618e2f08920c9c713861f20e20be421a87411c62102c28f40f788de03c699a8d5e819b1d0428f8e30818f058470440c581c24d4c04a40c382b237ea04bc3e107be38cc7248e30802b0eac11c4003874e1012000c0151b9603bc6b680f31c46000471880971c1203ec71680d90186000c71040c383820f7c96e8d7c80070b740014015800238c404b8e09038203ec71683df01b2030c202875f0dde07340628ded012e382400a8191032a09fa061c0fb1c5a0eac0618e26818b03ec71680011c62025c70483df01b201040ce81fd1c4e030c87780948187005407d8e2d01a20e8c1d391451c55025e0008e3101a222dc07e8dcb1c4603146f680c30dc6025c0638e05038a065c0848180812f030c35d80d1116e372c07b8d6d0072005407d8e2d01b23fb455e80971c4e38ac1d191448187034445b80c31b95031606888b71b9603dc6b68039002a000471880030c8e193407d8e2d019a33bc0898b891c0a071406280f103e62bec17b8223043a15742b482631c4e0eac7f692d3063103c606888b71b96020407b8d6d007203f471180fb1c5a000471883df01b2359c7068d5b03f209cc356829d05321ae47198e21157a025c2fb8e2a818b03f471180d1116e372c07b8d6d01f638b402c805b1ace38347138d5b04e6024e7938fec802b0004001864d01f638b4267801501263814276868509ee03146e58195032e38246f680f701fa388c078805900b6359c70682971c4e09cc1d589de81e3000c2678015012638140628dcb032e37b4089800111c23e4a062c0010006133c04988e11c0a00540c880f11c12064c6f6811326bd024e16f800280a31bbc8434015822e382407e80f700a2372c0008e31012603143a489891c520054715409381b203ec71680011c620f7c0288dcb022e382407b8d6d01fa388c04981fd1c4e000c288846904de09d2049c0390f0e1e143c486af0d721d7c6ad80930556))) (q (q (ReplayFast.packedGroup 6 0x38c404c81611ada037471683df018d03760118e2900020fc474f409980d2057409d80231c52000c29d835d02f501a604580231c52000402dc3fd01ad00c601f933c804700240ae8e2f000e000c018844909f6117c08a80231bf611bc96d876f0e7a1b543aa9041153a38c44be8e2a804700c4004815d20e211247138007000205346e78e091c0a053c6b6803f01c601d435686b10e6e1bbc0118af3074607ca018c0070062372c02d80991bf5016e02d8001000e00c46e580ad0bce000c27e815d1c5e0024713833708de105c71683cf06f209bc7028161022246747fa403180b6000c01884171c59016e0048e27000e00042dc8dcb00b638ac1d480691bf6053c6b68fcf1abe1aac399814d1ae216f4704406980b638ac1f18001000e16e46e580091c4e0ea402282f902ba38bc2378fb10e7e1d0c39b877506320894252405b8002001c2dc8dcb006238b419b815d1c5e000c0348dfb08de016c34b85311c1225fc6c78af280d3057471780091c4e001c0a78d6d1abe1aac39e8d4d1c6235bc07e405b800e057471780091c4e11bc7d887431cfe1dd454e84a51c0a029408891d08063057471780091c4e001c1ee81f901c2031c2028d6d0eba053c785906f1bf500260ae8e2f000e000c0008009079613f42798dcb06aa38a40188e2b1cc213746cc8e2d1c6214ec34b8e3301c211ac5c4814d1c0a08ac6fd811f021600bc73287590be61022018c007000200241e58dcb02ba38bc1f182fd006235b40a78dfb02c211bc704833901ba46143a1403187c6001c00080090796372c0ae8e2f0006357c07886b508d61d8c71880690a5238b2004c15d1c5e001c00183551c5200247168b451b9600c4715805b1ada03c4234846b1c6214c48ac405b80120da4716403182ba002471683691ada001c5a28dcb06aa38a402d8e2f1abe1aac35886d50dde1dd401884490272043c0888dfb1c0a11bc54e403182ba38bc00392db094237ec235810f029a38c48ce81ac80130d54714815d1c5e001c00083dd00621d743ac86af001238ac08d8dcb1abe35b40a781611bf6382423781bf005d046e1de85b880630d5471480310236057471783dd00b605a46b680e702ca01a42028dcb1c560e8c6af83350d621bbc3ba8569014a1294235846f1c6237ec47e814d035b38145798e0882d305742018fb70005046e1ee800700020c1471580090eba01a46b68161063a382480881fd1fb901a6073816503fa1012004c15d1c5e001c78586af208211ac237870d1c6237ec6b6814d1abe38240048dca806305740038001023600c418280691c5640446e583a7012e0dbc6b6411b889238a4003800106de35b408d875d0d5e357c6e583270b71046e073815d1c5e0f740b284051b960e8c08d40979abe1ad43b186b10dde1ab435c80db000e10141ef83e107b638c47198e2b233a023c4ae8e051c462bcc04b8e0882cb001c5a28e2d000216e4073814482bb132400140c7800e07e498f8f3d0f99001e0c880c71b9606b40d48e091c0a06f40b28e27000e38b407581cd0dda1abc98f8d6d02ba05a4717400782ca389c0638dcb035a38240d48e05037a06441ba800682cb031c6e581ad1c1206a470281bd0322000c0b28351047209ee1b48d6c8473038c0e686ed0dde1abc11c8fbb1c1908e66fc83c519de4dbc140828d1c46388434b8d7c82cb031c6e581ad1c1206a470281bd0106064471680eb039a1bb437886af0ec60594714806707ba3e6411c8d6d10fe3eec0a28409055238347888e22847338b40b28e2907ba031c6e581ad1c1206440758169047238ba0b2c16503470d5c6b64165818e372c0d68e09035238140de8003032238b407581cd0dda1abc0008cef1f7638341e6876a828b0e8c1de87ad0809031e0c881451c4e031c6b681651c12068c716819f81b6357c0cf86b11c621bbc75f41a3834638140b28e09018e09ec6b642a786ca38ba13dc08b032200046af86ad0d621ae43778d751c620fcc361888f04eb388426f8e2283470594048800309fe48a20b2c1d70005031e06381a31c5a000c0a28e2702ca05a4717819106ae38a41ee82398d9606fc3ee846f005e1ba20d1c14506d2389a0b2c0dd02c905160a280db01ba031c6b641458006057471781451bf605a40c88d6d105238b42998e090fba1634376414582ba051207ece051abe1ac43778af301f905960eb8e0882bb000c24e88cc82a7357c06d8fcc80a73ca459640038006014c08cc0011d45014e08c8053028b054c7174099821e4d7a029c119029e35b404c8e271c560bec001835b1c520f8c0298dcb1abe0ea407886ab08d211ac3998e3106fe0fcc8cf40538006026471380010232053c6b6808900a606440d68e090dea38c4066c3f301ad014e02980cd1e8204667158003000237ec1b8835b06ea38bc7148d6d08de046407890411b961d0c2dc8e7f07462a746cf8e05099e032208cc0991c4e00fc0c88fcf1b9606b40d48e091c0a3b2499e409986ce000e0ae8e271c5a000c0a68dfb0232057471381651c5e026423781ca8133000c0ae8e2700b603340a28e290132070c70281a31ba907f61d38dca828b05744c5409982ca38bc7168e83005e1aac04c907d1ad902660b0800382ba389c1b78002805f1cf436a833900260512001ce2d1c1203ac04c8e3102ba389c6b6802f0012372c6af819f0d6a) (ReplayFast.packedGroup 6 0x42ac78882631c423834028c1eb1e95010e0098dcb002a38bc7168e31000e38ac0018ded008638a41b78e27074a036c1d28d5880870004044805a802b00547184013800637b40ce8012802b0d7c71480071c56000c6f6836b09920054234847f2082010c6fd401586e2389c0038e2b1c5a0ddc6b6931f0d561ccc3d884cf0a41001e0038dcb00ee38240018ded033a04640094007821601dc70480151c4e000c6f68001023238b407580e107b20fdc1fc83fb1c5238c40038e33038207340c881931ff202bc7028d6d003a4c7c7fd8051031e1aac3e584cf0f0617c428940439d02494a003c0151c4e001c37686af263e35b402180151c4e1bb4357931f1ada3c2c71880971ac901de0038371000e38b412980070186001c04c80151c4e01dc6b6931f0d561b54000919905de38c204cc0031bda041c061407782de001a020c3dd233211d436e87471f6100561b58007802a026400383571c4d001e003819101320c2c1fb801500ee381407e8e31038a000c6f68109018a372c7178f970d9e1b547be91b9030637ec2678399076e38b43738040800f02640628dcb002a012c07e8e3100ee381471780031bda000405783b7077a36ec713844f015a1284253846908da19cc0038dfb113605540c98e08815b000c6f681090ee21dbc77186d51f2e46e40c9810c813303146e58015009603f47188e2f000637b40008e2908d6026405783a3076e0ef47168e271aca4ca46ac409981fa38c47178e29002a000c6f680771c0a04240c880990479005607e8e3100ee38140628dcb1c5e0dec6b68015018e03947168e23076e0d6c7888e29021e0644056410f88d6000c6f68b45014a389c22781171a9904360208dfa82170f041df83e681fb000417740dd82aa35b203bc08f000201dc4448e3081b71ce43ae8fdc80ef046471680c51b9638bc1bd80db01ba069470481c101d6073437686e90de21dcc3b187cb01c20fdc0e7807681c3023c00080d681bb036c0628dcb06f6046471680c71c5e14240018ded1ff20ef41df8e271b76113c29a898681b7046471680c51b9606441bd80c71ff20efc34f85e707cd031e6b680e7002903160018ded00020314704819d1d46004a062ce2f011e000c6f680fd1ada036c6af80c51c0a065c37280dd0026031c71340c581fa35b4717810b1c52357c35887750d5a1cdc355873d06f6031471880031bda139c0708e611ce2389c234844f05f23ec48e984a306360fac286410b86f603f40628e311ada000c0858e05021a004c0c88d6f02f1043627385311d0a05e2085c30b000637b40cb811081fb0dd4070c0031bda068400940c59ada036c00ace2f1c56023c0018ded1ada00ec0308001002a38b41ef807520ee1aac358877501ae01de3c1873d07be38ac1fb83fb1c5238cc235833f0ae617c477284a50be619dc28782ff1b8e16ca00acd6d06ce38bc0018ded0076389c03a86ab0e7a35344a74013818a388c00a8d6d002601dc02e85690f8e098c13483b2818b00546b680131c5a03f41788e0880ef005403b80c50f8e35b2062c26300020af4085404182aa382200ac36f002738b471388ab0d761b4c4148d6d000637b402080c51c5e004c2268015024e010c45586bb0e723c2c35b83ab0102019c17c8d65030a0c643488667040e0b0c46e4015800637b4083810c802722ac35d86d301c2010400a80130251031645586bb0da603842278f970026005203bce2d01c2000c6f6804100ee38bc0628e27089e22ac00a86bb0026095a062c6111c5a000c6f68041021e38ac1d383db0189043e08786111c5a000c6f68041022a38c41ef9077034504560878e2d022a38240cf81a2822b043c18181a30223023c0018ded0082357c0a983a3093223f426780dd1c09043e03b86111c5a03840018ded0082024471483dd018a0e8c1d38e2b011e0c140878e090222137447e84e325c6381423084cf022a35b406e88a6822b0c142d18da6822338b471483dd0c2238c483b84091ada1d643aa81551bf5043e1ee80031bda010406283a71c560e8c07087db0ebe1bbc0e68af30382381447e8e3080ef01dc02186111c5a000c6f6804107ba043c71383ab0189043e1b680779c5a35b44148076821735b47068e231ace205207ec0031bda06740cf40dd800637b40cb81090d561ab47be86b90306000c6f681970002071471883f90d86231413a40c7899e3982056c0031bda04241f4846b1fd6133c7308e27013335347238f96812f11ac23a810d1c5d001e1aa84c9000d013679f80a480474c7c79e87b28013021c1ed83a51cd1001e0018ded000e37ec0838e271c5a38bc1b18d6d263e039c35686d11dc60ba40954007800e05540018f8a800f000c1b1817c8007000c003815d0012389c0268dfb021e008c71681f9015a053c6b68097013102b627d814d0a79008e011894e809b008c714804d00d30d6c716404d80d235b402681111c0a008c71480091c4e33bc063931f07c21aac71986d50b1e11a454e4069804609fa026c13b004638a4003800300d202b46b6804d02720d7441140ad82ba06aa034c0091c4e05740038003000233bc0348e310a6214ac71681f902c235b404b80c71b960f8405685b91c663e4400c93650a8a0c8a034c0691c0a0574717846d1b861b7473f87770d6212842248195000e357c04cd35f1b9501a60048e2700d2)) (q (ReplayFast.packedGroup 6 0x17bc385405b93b60a4a026c503269100be02d8b1f009a21f401780d50a9a01a40a18e15207217ac5a582331656182418684990c8e2aa4284850b24062c4a034c88b009a00bc06a85d70ca61dac5954043865202ca017cb2b008613fc2d5805b009a194c2f18f2116961964059802f160a2c7c218887d0cee222c3e8821904361dec3d484d324d214242858b3d1626152c3388a21069a10fc90140438b56016c02686530bc63c845a5865915ea00bc5828b1f0862010c0ee86770fa21d9c3bd84d3104e142424e87fc80b7013459584f300b6010e329804280b72cac279802f160a016c02680b303160a1474781b90c622c4c284849f0b6d019e2a681430432086c98883970069016e27b90510099012e27b8f00805f2cac017849d09f621f478f876507e60b52017c04b163e00bc02d80b309f61954343856b0e29016e0258b1f166a4174112404b809601360508b3480972d2c76087d10ef61ea4025802f15ea133c43e903701aa3c849348b3d09523dfc589404b89f61954021d03b111500be89685010caa39b444540238462000200bc14b02ed004e8168a9b002e2d5c021905500260adc2f0802f05224b3401140138086012c0098bc48097169400b40438b3e005a017cb5720aa42e400b802385b6000200bc023002e2f12011d02d15362f3450e8b5715fa2f3c32f86770fae0ba43d1898714fe2f248298599178d005e0508bcc802b13e44994013979e2f2c50e933711e62f1a003c9f9041629a2001c65b0cc10006000898b002a38bc0018ded002635b401d8001000e38ac22780fb00d100561af800080270d8c000c0131c1200540aa8d6d000637b401d80230002064400b80071c5638a417e8067002638240438cef01e2410405e8dcb0e8e3b8c0d286b51c0a01e483a810901ca1a540938e23040a06bc70680550505008e0098e091c5a005401180e701b9008e0038e2b002e38a482087470d6a004c7048015000637b483a80dc8003005c00a8e29002638240038e2b000637b40008e2d02aa35b401d80e72121000600b80131c1200540038e2b1c520bf40018ded000205546b68159007638bc0788dcb208202f45a287430e6e389c3ba8d59089e0e8c02684a2802f38a4234802f1c5e11ac7188043002e2e5471640179c5200540098e09002e05546b680071c560f8c01140439c5200bc717846b1c62005c0098e09002a001c71583e30a6238b406e8023802638240038e2b000637b401d80e7004601d471386b50ec610141d183a71622372a017c0131c12056400a40178026075470440159c52004c7048dfb002e0054237816f1c5d005600a8dfb000e38ac714802f208100c6200860e805f000c6f68107000e38ac17e83e300021cfc3a1874b1cfe0e048cc8a9d1c623814045889305c2441200bcdfb1c52001c71580031bda35b401d80170062410200bcd6d002a37ec714846908ea11bc7188e2f0026382429780031bda00ec0038e2b1c520bf41f183711c5a039c03a86ab0d6a1cf4399876325b235c41c084070bda133c94a8e32802b000c6f68dfb000e38ac71483e30746005471680171c4e0ea46e5802f1ada010c23789568087011c7d880318e861d1c73f86b50172413a017c0031bda041c0038e2b07c6004c704804b1ff22c0c0b781911c0a38bc0e1846f1f2e00bc36740179bf600547168e29002e372c13d80071c560d9407b8e2e802f37ec00a8e2d000e38ac71483e3002638240018ded19de2d140d28e050386005c71183691ada00ec07282a708de01d401786aa802f2d1402b8283035d00561d180031bda041c0038e2b1c520bf403380131c12021c00083a7074a372c7138057162242f458181911c0a070c00a80e701da35b4711816f04fa0a1c7178e211c1a11bc74181eb002d00560e180031bda041c71480131c12001c71580150dae1b6437088550306134471888b7080238cc14e82a11c4609f471040158386000c6f68e2900263824827846f1c5e05bc6b6803b0dbe01d2009c015006238b407580071c560f940018ded002638a40218e27008e0bec1d28023080a35b43ae83610e7223bc71740438396004e01880131b96005471680eb0382001c715800105fa010c713836b1c5e11ac77287431e161bbc3ae807725a1010e0038e2b05fa00540188e2d01d60f941d28023080a35b43ae80891e163b92018c0150382001c71580031bda010c713804700b600c41b983591ada38a407180750d5e2152018ce2f000e38ac04380431c4e00541f281c100b600c46b680031bda113c17d835d0e8238a2044c0970029016e02d801506b638a4235895680b702ec02d8d6d000637b40218e27008e001c715801507ca01d435586b10e7a1dd47d88e2906b241ec717405b800e38ac0218e2705f600540018ded06ba0dcc7148e911c5d010e02180150382000c6f6827b00761fc2021c0031bda06440ce8b451b9500560038e2b00860f8c1ed8e291c5a00541a88e26802b00540038e2b008638bc0018ded00b635b401d933d0d5a1cdc1ec8001089e0bec18b83a91fee372a02dc0071c56010c1f18e2907b6016a03bc191028a404202dc35d1c5900c603080e31dae00c2021c0150392000c0be83751c62001c71580031bda0004716801301d6372c04488931c66010c6b6803b00464cf483b8e270d561ad430980570e121d8c71181450162) (q (ReplayFast.packedGroup 6 0x60c2268595003a26720c1c2c1059a237209ac5a50b4e430400e8996823b043c090842f023a042c09185a70b4a00740bc882b138104760858611021e0484091801d00de249a087c11d025a060c091896d026a169c096811d0306048c4ba90c112d2064c0f181970b4a043a0cbc0dd21ea25920c1c12d0306259c08e412d8b4e04b20c9c183023a169c090866d16b6048c00e8970830719fc3228121097a166c898411d8cfe0484322811d097a042a08ec66d0cfe2b9c09a85a715d2430456f8add023a169457282eb01ba298c56d8177891e043209ac5a715da1f54096c121003b19fc32390c103aa456417a8177002e03e4815801d025a0af472190ab05c904764a688cd0215043e572812312dd0386070810f0f161d941f98f4d219a0b52087c11d021e028424f904b15fe2d643f182c104a21f3a08ec0e1023a043c0508bf915863de4870904a823b043c0509006821f043c08e813503060ba44cd90e11341060e08e80d521c22c5a09ac11d021e04d424f818321c2264a0c1c49f05d23f4a09ac49f021e3b5208ec5a3021e19cc0a2811d093e482208ec6730b4605147c4810f882a0382078d0c3110903860708bf501c202847b691010b4643845f840e1893a19540788503026a44b413680e11f220292078c0a10fea03c408681930582197424e8183040619dc3e88721059e0484195810e81e303c490e90230b3204741748b0f15be27e42d19103005d047690e89691332248c2d191031339043e8a684630c9a10ec70d88b3023903c6050849d17f22d84586867705ce0ba43e88aad13621dec281888d026a1fbc0ea8909085a2f9c0da91df173101de1048aac80d72dc45a780f100ee2da41be806b16e602840cb406ba2260c54035801280ef02845ba865116e22d3c174896d10862dcc03b87ab0f1e01ac701801281e30834504406b83f604340508b75098228242cf820d16de450432a85031d7a2dc486a87910f3a01ac98d8fe316e62d3c07885ed021e2da20c9c19316ea16945b6819d16e6167c0868b7716de28240cfc20d11e506760c981978b4e2dd20cac2e70219064e0508b6d243a44c20c6d00b01da037c6ab4183866202ca078c18b01e105f6219850b1c023e7c3f387930ef61e048b740f181e241c20bcc117147d019e936806682df386c06b41698cbe40920b2c2db21ed0576195855082a710e41a14113822647420a2c02f169105061ea8914804b127c012412b848e1bea094d0fb024d045e78a8a03022e3f2c51141278996046429e411f83c61e2c08cc37522b1045e08c8a5d022e06c451641179e1a046452e84ff022e295c217865105ce27b498d8ed9141a285452482c10cd6046e18a8d8682333c3427f82e713da3dac0508a48822f045c52e80a114923dac81b888a822f392c78d411598022dd2088c2e90219043e2a390d2821b042c59680230229042e01185a71655008e5978ae30cca008c08580d5021e2c9c08687eb21d2235a087c10d0fd63ea4597410d821a2cb40878b2701422c94571865f0f46042c06a80231b3a17ac4fe82310b424a7c3e786350b61043e0888b2c821b1a8c086810f164e042c06a85530046392c46b81430bd60efc30b82a51bcd043e597810b01aa008c43585f104662c9470888f2821b043c5778023021603543cb85db021a15841dc820300263f8c4a0410d8a82045a085c9fd021a2cb40858b251d9a2b8a086c10f02172b8c0508b2d02322c2c0858b2f0ca2046c57785430bde205c58c859f021a1654593411ba2d2008a085cb0b02162bbc011862d0b3e27f45938b2f1b7a239a085c0130a862edc3e48791093a1e343f6810b13f9046605081b11659045e2cf8b26821f1694592402393fa008c114811b165604645938a6d0556043c59685a5164a1a84383402395c6045c08c8023164d046e08785a716590466087859f1659045e08782db1659043e7d7810f022b0454595410f821e3fc4059820302222c9c32d86770fae3c745368ae3118227f208ac0a10b462c92088c599021f0284592410d86261304838410ba5422c9a033c067028103f6091801281f708c407bc23f000103c621b84f509e20eec2ac40e3909202ca070c4671ea20a2a06ec3150a8245bc3e487930719036e81b80c7a1c20352062d2cd1da60a42061c4c922b102f685d8f4d0c5502ee4818aea8173034c307409d9d9e3cbc8eb40979d9e0e62044c4f70bbe025c04e8089071617ec51d9236815f2a0c4f989dd041e282a056d191149a2b341048b38811302242ef8097013a02b405785df09ee438a058c8d119b502be77485df09ee025c044809d015a1674057409d8bbe13dc1c790d103da121c7e285cf031a19247638ee909d6027420640af8bbe0f4c7588d9a815b062c3f291cc812f025c1c783870d8636bc72040978bbe13dc04b8686814732740928ce48133318c635935518f9025e31f82e1202502262ef84f7012e41ac6f182b701120a5c14880a300323ba431540898112177c27b906b1bc6025c04c8281127d026615b8de30bbe0a4c0518893081e18aa044c0970bbe13dc273838701321a1c32082b705ca1b0c05184210111026604b838709ce023c2ef82c905ca1b0c15c80a3052e13dc83591d8812f13dc35481990bf613dc2ef87be8113177c1498297224e096471f4077831617bc3a783c7049e0dec40882e480d3) (ReplayFast.packedGroup 6 0x4772015c435001e3cd46ff832d1d663ecc015810b0b46088c872402b806600aa085c10b001e3cd42558fb3086a043c0158e88821f003c6ff843509563cd47598345021e053c24b86471bc1043e0078e4509563ecc1a28dff1b72054c7498379016a42cc6f3410b8116023c406402b8bb6156c015400f801e176c32a86871d663ecc007831f065610d419684f516ba176c11181f50057096c07e401d9bba00d2007c31f09560d5400e810b1f660294195810f0056034c6f18e1b0c16192c005823b106648b4006889f11f6003c441410f825e1174255831f065610d41968eb31f6604dc47c82590aae23b40879029029a3b2c30282f4821f45fc11f8200821710d41968eb31f6649ec342829511da0b8416e82591d6e00d200ec31f065610d41968eb30caa00743388581103a39e40a488071cf6148c08b90d8803b0c7c1958435065a3acc7d9836f021e044486c927b0c2a148c08580d3263a0072088c32b086a0cb47598111022f40f41114111825e117418f832b086a19548668afb0cde461c2d4410f89560d5418f832b086a21348ee84910c8e043c8218db70b51043e0a4831f086a0cb475986151c36007600e803482173a3480882ed165103f62e68d950ba103e601e86c681ef153c85740ef813e03bc28384ab06f1037602e804f06f101de651868680d720ec7f6406983de384a00ec18f1d1d002e16d800a802f083418a82cf0e461c943cb8938802300442e94007802e001c5864017841a01da007c231058219a42a087130b621e42005c5a7001e01a400585a515c9002e007806913e60074007806915da002c00b88e680d3002c0078117003a002c00b8f9f0fd61a8c2f8800f0c2e0a940b2810a802f003c284801700450076007800b0cda0074574400f801619b400785a7003a003c2d3889921822d8c5c6800b0cfe190c336806901ba005c0f190f701f214244478f1914e613cc15e8b5116d6252c5c2854716fe4da2034c00f0b4e2dca014c6470622410a00ec0fb02f1003e2d2800f003a01a4014800b05d224740cf896e80d31694034401da182075400e4069801e00a4189800b0cfe195c33690c101f60dbc0348f45058215048b7857d1dc21e443c6857905d211c44914029801e002c336802901f601ac52140dda182078c8ac406ba182078c00ec36f22b1003e007801d00532ddc46687d4803b1694007802905d20072014c00f001619fc321866d0ca2067c40d88f3015e0ba448e88cd263603f4035401d92de23345b6400f801619fc322866d218219442d280fb001e290c5148a3905d20b9c49389e526364a94508817d1465003e32288cd116214e47a182c11f360ba4491842f01ba20e448f848f2361002e2d2800f05ce002c33f86570cda27a42d3882d0c8603f4014400b803a19b45b7801d001e002c33f86430cda03dc10692270e461e5c86a88df157e30cc07ece4b004e3854306903881ef00743368c2880d307548ac402994aa05e452780691489007601485a5119a003c005867f0cda430400e87990eda03f407b82e905ce26644a1842f091e11544bd40fd919a003c336917a803b2334007866d22f62334007800b0cfe19b486080f7119a0ba44cc842f05ce250c247897b062a2edc00e89c7040643945ae8dee81ef003c3368f568053430408f400f8cda43040078b0e803b0c5494d8454801f042c860866d1682078c00781270cda2d04439867f0c86430427982f508b60a942d382bd12962cf42828146802f078c86081190a75003e284850b0a6e13cc58e400b8242169c00e800b024219b4088800f160243044ad8017089e043459981e321f23e2c7fc8f77205636b200bc67f001619b400785a5166204445808b410b4e2cf407b842f002e0354282921b04ce2bc40bb8a70802f37144398643002e0ad44a54017a1ee042a007c11100160484336800f030604b2007c5a70222003c00581210cda007407e400f823a043c160811101ee002c090867f0cae191c33690c1119a078c87c8f8b20563fe409484f305ea005c22d82a50052169c1728885001e0af42d28ff50902142409a8123085e26f44e3811b12f504d65eb90a5028d0476088800b024219b4860811d01fa13f40f18126825b27340918bd881fb03f44d9411da55a0072088c1210cfe191425e810b0cfe191409084bd0b36002c336832e81ef002c33f81210c8a19b48608b0f01ee2ee42cd82e9133103de09090c10cda002c587812303062662005c0f70cfe0484322800b097a0442005c0f70016043c336823f000208c417489f681ef19b411f812d0016043c33f81210c8a19b40008231124212f4967400b8b4e0474091800b021e048407b801d12610476005810f022f281c07bc2310cda03da005c11d0326045c00588cd03c604a427982f512aa0a942d3850b0aaa257a005c11d022e002c466810f024219b48608f8b21f240ac09a400b919a0484860891b03c63e2c87c8129205613f47fc836f1b66113c005411783260474087866d024603ec46681e3025213cc17a8925054a169c2858555022d064e08e88cd021e19b48608193024603ec4914193823a233408781210cda43044a98f8b21f240ac4fc813583c608c409484fd1ff208fc6d4411d8b4e043c860811d026a27e41188b130b4a2c342a0861c8307169c00e41358246047408781210cfe195c86085a7026a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2075c085047e1674340863d236e4b342e6817900da0a9424e80b181622d9c32980a10bea29342f78a468163195403686530ca21a045128a05149628bc52c8465085e0b9c90d89ef142e02ac28a408581620214329811901860d7c15b821f0c460bb463980011a3e34a466d82450ae9030e0368152810b02c403686830ca60dd41bb862502320adc17686530caa021469280a11ed902c6341863d0c760bb4061836306ea164c312806d024e18f431d86410c7e349c2c48efd0161030e17682f100da1a0c3298681027a030c07982b522b20dac1eb82d10109030e09e806d05e20bb4061856f02823f041ec834922b20dac6678c731a3a348c68f80eb1ff5050631e863b02f60d7c1358127199e31cc6918d1f196e4254693413d85e20bb42ce86530c7a18ec328810106e237047d5817a825b3db461740b782aa0d8c1bb8161196e347c692846f016d045e32986510caa014c87e9339041a3db45fe4111a0f22eaa05fc4ed0163194c328881e815f1d1c09640a782820292042c6530ca2087c058406d8ca6029c10f806d010a194431f84b70146234405787e30f9e393493085091d71028e0518cda814f021405384690c7e160425b814e814f4c640c980850ca618ec32886810c7e02fc2c084b7022e498408892cd0476145444780a71ee202ac6e787e4817f4c64728406d8326021415286530c7a067c0508c5116fa197c05f8ed300da4c3205fd319032e02140cf80a10ca6394459c82e9138a18f40528821259a4c3405f83fb0279067e0cb93190ca619445a68a6118a608341768cdb1da6045e042863d0c7618fc08b40a388d218fc2c084b702a2028a0cbc6530ca2087c0cb88d1033b0bb466d41978ca6028495841938b3a021205fc63d0c7602fc37e40858ca6194404285a8829f053c0ad80b683071ad43b187ca810b194c15b821f047e1a0c3288803010a234408a8cd4810b1a0c4018653056e087c05086a10ca6021466a40ef847e03ba07dc56f01f505f63f488a482ef037c13982ac82d30b1c4ac40cb845e032a0b2c53f174d054e176871a82930a3c86382890529051e0508946826f2bac1188a04817349b405c40679f9219ea025c6530096019a09acbed016a003409a80a117ed04d658782e7155e2fb432985e505d21dac4cc402f8b4600bc06d877e80b7016c8cd412f80b61a42096c05b0d99032e02d80ca8253016c38b40b7816e3492093c4010a49047e18a820d002e18d431b8563242e115208ed3090019046e0f18320823303dc2d44117896e39443649260822310f41a3851d092103be118867d0001030611880c081c7038c613800b01c6133461340e3964648844d780a118361794329876b18210306155870521b902de0928ca2816716a42b48378811b0ba444d40878bfa2812042cc29147208c45b6408389fe3d248618081916a0e7c21480d680ff27544e885ef13b1016e02d807f0cbe1964450407f80fe19dc02d407f811a02cc071811100fe028402d407f80fe020c0438081010a21bc04482e9100a13e40c580b70d0e321c91e80ef1992331c1fc90ad0182035c140913e82231f443bd805b0106021c08b80a10222232208bc7d10ef61ea402d81170142020c04288c911ea447c4518e530c66433a08bc5d51fc6016c050811881c7016c05088f681671f443d485a310f620f4043808505d2202c53f890b0b6a151c918408d8fa20234059805b01421f3c72680e3112223d447f865f04ba1a2c7d4811682332014174886e822f17ac98587f281c7038c02d80a1011a098c3e880b310c618442cc861b0c0d038e02d80a1011a098c3e880b310c6046432980e30ed6045a08ccd9d01a9045e1748d9d1011038e6ce88e28167016c05087a9010e021482f85b50c6623fc44385e50ca61dec041808709b2235417491611025023602d80a10fa21ea4043808501c6417c47f80b3022e20dc7f8808c822f0bac1738ff10ff102ce02d80b304061ea4042808720be215c3d490490ea61c440438081010a09e430982e7075a2172071c0e32032212a071c05b0142038c42388630ca6045c420808701061f443bd901b107e232c42241178ca63fcc42240e385ce016c05087d110de216c40c854d09b61dec388805b0106021c0b481170bd6080c2e580b301c60e3c430901b10c9045e04080852229044680d88ae821717246e4405b8216016c05ac4cb0015023617487f680b7016c046880e80b7042c03f80b500b6243453d863d021f38542ed825d0649016e05a810b09fe07740438085122e2274332904d1226461c2f082b70c82016c259809f224223a4315410b91d603de266800a81df062c27c807f0106021c04080850d0e48f46638cc9190e0fe406b886701e603d431540b591020b9c428408d85d22202019c08d011e034c9a2402b8cca12e2014cf33052d003e2558fb31d66003c7228e931bfe3cd4342802b006600a420e80b5207a0cca05ac685068a03dc1d78297016a03bc3cd4029821600a41a38435065a3ecc75990330956003c6ff8f35005600cc15a82ed01ae35543ff82e910bd042e1ad802980523ecc255800f1bfe3cd40158033025e10d4722832d1d66042c6e786292166034c1f9849b06220072085c00f005212ac79a8e451cc6124a014c4351f6612ac0078dff1e6a00ac0198379029e00a424b4033a52212649498379029e) (ReplayFast.packedGroup 6 0x338c353824704224cba014c6530ca216a401480250ca61944034821f00a231ec63585871902184c0a281790b76082456440518b1601a4014802500a2161c3288653043e15bc1b5806b010a184c6748d4b049200f446880911a7a127c16c40918caa287c4fb408582f2092467280a300f31a0c32886550c4a37c2035cd471a6e338c14e8249007a052c35586b30e7a1c7496c81771a7e4c9c64a40518ca6162c034821f005215bc012858700d6014469b406b8092008c01286a70ade01ac69e8d3519d206147ae814a80d7194414e8613028a05e41248cdf19ba06143a2871d05ce0ac2034c0230d020312028c0230d4e351c6d28d2e8053009401186811a2a31c42c580e71a2200a402892cd0521014601180250ade31c42c58d110b0e346c68a8069191a039c0148cd91c7a194c31e86510d02234405280ad074601ac0e88d0f264e344c2e58f4723761cfc67f8efb00a101ae0118c71007a009468a8d1101ce15bc035836b1a1e0be40c2873f0e8e1cdc35a8319041601ca035c025004634546388d110ca615bc1bc93271a263d1c17e873f00f21d2c35f9321070101a60118d1501ce00a466c86530ca21a04048829711a202941d18277218900a601186530ca200a47b78069043e343c01b8c8d04c601aa014c05d1edd00961b880290c7a18ec32086510d0218fc05383f107de0fd41f984111dfa172c248802501c2135c08b8ce6804b021405383f30c76190431f863d07de3bf420883f109221a041fa85cb0186039432886550ca600a4672812b1a7235046a58d49007a09247b2869b214a1be46de8beb22660092053c0290ca619440538ce506b604ac2d440a7810a00a4011814f06b60d9c02480a7016203fc08286ab0232336434e8cd48233008c0a58fdf19d90416011868105221cf4776810502321944124932f028233c467591d31a9a3bd4132846919f616ac29880e1158904160118cd919aa335c12386f681630414355873d1dda04bc01180b1023334446768d0f05f2091408c40b184924cbc0a08cf105f24b648e98d4d067633d42348cfb07d6023c0588cfc814f00a4042814f06b60d9c02492cd014d0416011933d199a052c66540ff81fe1b0a053c36700461a0414881050d5604f499e80230d06194c32886810296333445b80a711a1052e12488da820b0d9c39e812f020a340c68291d31a9a0be496c84691a120cec68383eb011e22140938d0a825f337c66e82f925b2474c6a6833b19c211a467383eb011e22540588ce8820b1cf4030802303d605546888d0f05f2474c097846908de04140a58cb482ab0924072829903ed054e9708072829f15bc45440858ca2194c042856f0b5102161ad8c7706ce31d40148c6b18fa008c638808518da053c12191a0829f474c96c933918f210947514085805231ac01186530ca21a040a78417259a0a44042414f8ca2194c2d4802918d631f431f81170132436c0a88c728283008c688932f19e504f6011908319b101e601e856f004601e4355873d1dda0cec08c83eb19da161c68d412b8ade008c63e8d171a720d9c01e824901ca34c403982f90d561cf4776833b07d6352c2c38cf9023307a48a840c38046194468b8d1901c2135a036cc7518ee31ac9798c6c809301b463a804918d500a6061802881631a0c777812680530d6c08c86530ca20dc42d4812b0ca6087c86380b100461a04014813d03de4b3477b413d827605d407f863d0c76164c1fa80d68053194c8ec821f218e008c341863d0c76195434092fd201e47440b18593005207c488683f501ea10ac44989068257194432980b10b5215bc10f8263004604f497e8151196604ac65a413d8ca2194c2d4856f043e098c0118681027a328409580c5193d04f632886530b5215bc1b8863f027a436c6608cbb02ea049498783f30a62149209ec65323b2087c13180230d02052c23480c5024a33e40958d16823302c4329865118ee31d417c837123b216a463e856f01d631940a88c63024a11a40a540eb8ca6476410f80230caa1a042378125067a318c3a1900f23a239fc0148a9d0352319a058c0b11a3a030e02e80230ca61954340821f075e400419a83c5005102c601186530c7a18ec3288655075e3434639803f0b520d6c1b8856f1a3e349405880010b26091c34e8fd90d560f8c39e8eed1a42474c37b84691a0243f420b88668163008c68680e51ee63694694408585a22342036c03f007a3372011d319010a08a431e8681047e4b3476991b70b3a173405880c301d604640368023041a0672036c06d054a194c3288655180a05144728be118b6083433582c1085e150c1258f1d0f85046617886830c823544264839f02dd03ae32886530d0218f404291b7259a173411f859d01860bc40368683189e2dec5fe8c4b0cd603ac26486250a6e0f4462940eb8ca6194461740c381620a94042822900da19545b386810c7a46dc96685cd01c219d43eb8f1d04961f443b38653014208fc2ce8651018605145fd8bd1059a114a061c0b1054a0214114806d16ce1a0431e91b7259a173407086750fae3c74125824d007a01c476980a50ca6028411f859d0476079c34190930806039c7dd86ad0de6030c1b583d701e60af4131822d042e4014174928f138902c6340863d010a46dc96685cd047e167403682a50d06194432a817901d6030c1ba862521fa)) (q (ReplayFast.packedGroup 6 0x56468e8d271a46333c0c1931e80cf008c03186a7003e00a43088d431a4a35241ef81511956102479e907480c7001c0148c6526ce31f202ec01f0c22008c68a8c710b5a344a003c13b0c7618fc8738029003e008c340862b0bd6194c0038203218e087c8ec83af1ee6098c03b805d00c601ac03c80670ca23c8c58a406780461a0431586030c0218f431d86410ca218fc76d84d71dfa3b1c0338a9880f319443298bfd00461a0c340863f180642346ec837b049e1f942758293031e02ac15f406b8bd6194c0508ed117fd018e32880290046007c30886530caa351463f8d191a7633ec14d83dd048e061c38f8a2b145e286c2bb882e80bb008c00f86810c56194c00383af00ee087c1318f73005217ac30886510caa018c6a28c7f1a3234ec67d829b07ba091c0c3871f00d615c402e87c9144901ae32986550cba19d43e887931552289c23c8a4c80c7018c0e3847500d501de1ff8f9c80d7007c30880231a6e344463b8cf300760f7c14d82470251001e014801f00461a0431585eb0ca61944003806b00d2161c1208591052201dc46880ad1d8611d4688824918ed01de673847519bd01ae32886550b3a01740358a25001a15043e48a170ca2167401186530d0218ac3418a6100ee3524673836b11a23e14033829080ef19442858089146d01ae050805d8ca627fc1748929071228e2003c01f0b3a194401480230ca619540038a2b145e27e450d8b3b05d220bc4918a0f05ce0bcc4f140078046007c03180290d0218ac03482410b220a44028836b000e31ac6718ce719b2335c66f8cdd0d4e071c1ef87611e163592003c653000d014601183848053007c341863b0ca2195431f849d0a6a00a409d84950b3a43f4028823f00d1014624e863b0c7e00a409d84950caa1a0c29a8651003e008c2ce80530ca61a04315821f075e4ecc1bc80dd26c205ac055808c8077008c0284029804600ec01480518d4e03b4638403b8d06127429a801f00461a043158653197e351401d8ca9024a11a42358d370b3a0ffc1a79355075e338a01dc1511a4500a624e803b18fe00a4632805d00a2318a02ec125089e11ac63a835518ed01460118151029a0bd201dc01f007601443ae875f0d5e1bbc98f8fbb1abe41d402e806b00ee058c0a88cae80ef326c0ab8c9880d70704843405d8d06194c32a8681196e01dc68e8cdb191e05347bb821f075e02ac9b0403b9986167469380231a3218440a88cad047e00ec79c8cfa80a30f7c00f8611081100a632a8e3b0025009624f8124803f00a40128023115215bc028805d003e31c467f8ced0d4e3e3437b401f80ba0144454856f0052009401186530d0201ac10f8ef703ce01e4353801f19ee3e34996401f80461a9c34080230ca6087c77b81e7003e0a4c1d791d90ade01ec3558eed265a021203cc0510d02008c329806b043e3bdc0f3829300ba05e4454856f0052009463d8c6d0c264cb464087010b0a1d1c048405d80a222a42b78029004a008c329868100d2087c149805d012631ec6368c7318de019405180a718ee16141a5835f190231f43098078814f0c4c63d80ed066e0f740c283791e16057c0b8876118ca06fc63440a38ca60ebc32a8c7526460dac993936118ee31f463c83a305fa4b640758f0b18ca1d740ab8fdd18d1024e34080230ca6087c77b801f05260ebc8ec86a7048e33dc042c56f010a33c498f86ab0d6a1cf43b1818519e6161452f8cfc810b194c32a8355264e4d846798cf501563d1c09c8747010a327a02ec0510d02008c329802900d2087c77b81e7003e0a4c1d791d9115215bc01286551a2a31c467f8ced0d4e01746878de9264e4d8468980ab1e8e04e43a38ca1010b1ad483a405d807e0a7c329821f04c63ef2028c0250046194c028821f03e23cc4131900100ba021468a8c71191a423c6874085810a01440f8900100ba194c10f82631e6200a40128093048e33dc645908f19e1024e011802500a23cc40c681f12002017401b8653043e098c454865118f6318463a8fed07561b04418876318ee1f7c2c28c80810b0144798802503e2400402e80370ca6087c13188a90052008c3288179010a06340498c7b18c231d43098fed07563204418858518ed024e0498cf70536054a049c56f0c26024c6788d35030e161469540938ade171435586ad0e7a1ae40c28fed192e16146484085804634546388c8d1a1e024c2e24051804601ac66c802919da07a4638803d004a1a9c68a865100d205e4454856f0caa01441318fe9046e085435586ad0e7a3bb4379823522aa084c9988bbb058216145128d1105b206143da866b085e0c04770406b805201a40bc88a90ade0094011868100d6021463d8c6d0c264cbc640870100a216143a38297012331dc96c818524ad0216454802900d205e4035856f004a008c34086a7010a33dc3098cfd00a2161414b8cf31fd21aac39e8f47030a33d49938cf0810b22a4014806902f201ac01e856f265e3bb4355869c80d715bc014802518d6335467181870c26337c2c28ce880d301a40358c6b048e3352035c249019d01a60118c7119b209146764051915215bc329865100a200a4012802302f201a46388cd919da1a9c11b8fe911a2197c35585f51dda4552034c56f0c2601a46358cd519d2061c2c28cde80d3194c32888d11c9e02b2028c029004a008c63d8cf71a2a) (ReplayFast.packedGroup 6 0x19542278012804b00b432a80050c76194431f8cab021a056c873808c803f195400f801300520094652402d82ce0012014c36f0009007e002836f1a61006e0b9800480330024002868302e614da004c005004602dc17a400786ea001601186830d02007c00380050b3a0064004842309622ebc31583790062006c0f04009800e002400f80230d0200a431583f3084e1b0c3f24029800e002400f859d0d06190431f840100623c5c7c18397258200da00cc007003e00642118b9480330024003801f00461a0c340863f0c56006427890ba8033023c00f80230d0218ac00381271aa2224a004c019000e0024273801f00461a0405e4019800e002404580050c7618fc25b84971ade076c8da4009807e00b400f803b001200a401c80690092008c35380730d6a1d8c02e80070d0218ac00c800506f200f42348d51253100f600f8653005201a42ce8651096e04d451789f9216228aa016c01f000e022c0164039803e00ec004800700720fcc21386c280733cc40028007003e008c340862b06f2100400c8103096e42d2004c03b06ce1a0c32986550d02011400f859d000e008c34083670c561004307801f00461a041b3862b0bd600fc0148069000a001c2848611007234446798cdf053600f49558263001100e6011801f06ce16ac003803b0d0218ac00c8401007e1a9c1b586830c7a00e445b80510a7a02241514039805201a4003805700720bf402c4039807200f4644405987c601cc34d86ab08d21ccc95d84cf0705015e0148069003e18440118d1319ea3384649829b007a09cc95540518046007c1b385ab000e00ec340862b00320dac0148069007e1a0c329865500ae2c0c19a853d05ee4a647468469099e014469f80f919c101461f190b7208100fe01d808b000a007c30886830ca618f432a868118ee31e41f182fd007e16ac2e58ec701b2109c63d935d07460e9c1d28c6118ea015c7988b0306d60cd429e80990352364201fc01f0b3a001c0118681007e0d9c018862a808b0ebc79883d326c100fe00f80050052167463c800718ea00fc034806d0062320201fc01f000a31dc0118c710ca61944798821f18c205ac13180df008a3ffc1d480590d7620c4631873918f635641b88c7c8077001c00f863d0b3a1a042e88031000e022c00f80230d0218ac016c427019900a600f859d047d0026329865100c500160038509003e008c32986510d0200142ce835b0c5617ac0048f730482019c6354009800a0d7c1ad8c7b005a31a4341853d004631c4636829b00ca00ec00f86810c5616741aa8c75000e190401880291e2e049c6328e95068a06fc0048c79226e00de43382e4805b007c011868106b618ac2ce80070c7a00c445e8874800b0d6c003801f0c22008c340862b0b3a0d7c1aa80051a62350c01f802d19ca01442d6806b1a8100b60118d17003e16743088653043e42e41318ddf19f1001601684690046007c1aa86810c56194c32a8125000a016c01b803f009205ac652821f23b201e48e8405b800a00b423481250046007c1aa859d0d4e1a0431586530caa01d435586d500c2087c8ec90b904c6016c03b91d100f201640b54079811e02ac04f8ec7247d01de00f8611004632846548d93193d0186002801f00461a04315859d000e0184035c031003e008c340862b0bd6001c28486530ca2171c033c29100c7234455480ac80c300140168469024a007c1aa8029000e1a0c64e8cb1153a331489b84e70192449a002c02d08d20d54014806300461a9c030875d0d5e01d400f80050091018e011801f0b3a1a04315800707fa18f412085d1229244a2030c023003e1a9c308865300c2087c131800500b6018c00f86110046345485f8d1280b7007c308802300cd00163408683079e04940118653006e001401f816b1a1e34bc6788d2d197232942e483db0536016c668405d803e1844011805d00cf343c6ef8cf080bb008c353801f0c220174031cddf19ea42fc67b406180461a9c024806900c20174033806900e61acc38e86ab0daa007c3088cbd19c233d454e8fe719920b84683406180460124034801f0c22343c678829b00c500b6011801f06aa0d7c2ce86a70d0218ac00383fd0ca6194432a80770b224b2c01683af009201a403986b50ec6018487e801f0d063bcc831406780461a9c03480730d6a1d8c00f861100ba42fc67b8ce304e2377a030c01f0c2234c46a190bf1a8100a6003801f00461a04245835b0c564bc403b4007800e0dc431f863b00ce1244003801f0826108c213802900c2008c035862100f2352468b8d391a960fb4072829d00f6330423a81c7015e3ec203dc6830c7e40ac05f40798caa194445680d680d718fc31d80670922007c003802900d6108c01186510caa0d9c87e81171a1e091c66e8ed319e101ae1b38d3080cf0d6c003406381ca0aca014c0070c7618fc63f802918ca018c63e849508da049400f86530ca219542118419025a014c0b2801317e6047c72f406398fe00a463281c7000e0d641b28c7718ea11d41f48fb10e8639fc827935718c500a66398c7f000e1a0c32a815f02ae054463e853718c60494009846b089e31dc1a88c74800f001c014801f00461a04315861100c61a9c0338cbf198633041af836b197632e498f86b50ec61f2c85f8255195e32f41d583fb116e3212033c063003e1844033836b02be))) (q (q (ReplayFast.packedGroup 6 0xea02dc0290042016c0318029099e008401f8a7f05c2007a02dc021007e010c0148a7f02d201da000c121099e00a4010803f14fe168c02a8043032201640118f250626011c85187d10ef6406c7ed817f038a04240c086db00c6007c0008f310365000653f816900c601e435e85d7217249b40c8805b1d9e074c00081ff1b021c9c0b88d551ba202546ed400187b20fbc1fb871902e212dc0008dd10e5e032c7b24079809e087203bcef903650156010803f008600a453f926d0b46493c2a685d701ae04040748d7300ea016404b868e807f00a401f802100c60b4201fc0290042186402c87a68053015403c80a1029200fc02c802105d200a44e289bd027e270202ac02100f2176c02c8054807f01640108079007e176c02ac5a30c3500fe010807d014a00fc10180790bb6016401180a116622b948ec8077054a379c12e80291e7e0154853909680fb01e403dc009021901e605089470b46222c03c87d300b20b9c174813f128501e63e98059027e371203bc2310e0a168202cc07700b2166416840778042018c02c80a10b32251a02cc021268e097402c90351d49016601080a50b32015e9a38553075e24d412e81431c2a176c7288ef702d2138401d40379b9a091c6eb40218042166401b80210b46428c011805701aa30cc3e78729170601647548b8480b300dc01085a30046015c6198b7100de30fa02bd0a30fae1e8c02b8c351ba6365c5b94057a1461f3c726805721c2440c5bb40579706229461c4037804200dc2d180230ce6015c0a28aed01aa440c93f4057806e00842d1806900460ba44eb89d312f2440c909403787621f8c3e787290cb20084011803701aa0ba44b982c10b323a9c4e340378042168c3f183b10fae1e8c33990e10b3200da010c0570042051a02bc0570042028445c40578042015c050900480af17e4010867321c205140509200804301a40508c2b00ae1f8c3e78e4d0cb2028401088a51859015e05080691861008602c84ff00ae008202cc059014230c43f187d10f5230ac14585e1173e00ec27c800706fa49a490f407589f2062c039c1b91f29008e050807313fe043450385a302f2008c06d8918804702844ff85a302f2281c01180c680e702840398a3900d23d12039c2e905ce01cc48c89f113ca168c81b817921c227aa039c5a302f201cc0348a7f1486438451e40738b4605e4498802321c224aa032c065000d01b6470800680d71e944b0406989fe03c43124005966e24048798c2f09fe00140048057189e312c62985ef16f6199445287eb0d46441c37f87e70ef601a43fe83d1116901a645d84b5022100160028a7a80cf00147f94065800a4582031c00507910186002906080bb00140f2405b800a06ba02cc0051f71015e002918680a300147334049800a193a022c005122101060028eac807f49b4863403da44e29f201dc0050d0d00de0bc814505d225d44eb9053139100be00a8006805b062c0034021800a00b2003c0f7000d00662f780d4800f00640508021000e4a240174021800e27ec01780190042038c2f88007006e19648128a6a804300ec003c2e7004200bc01b8007206e2ac2010c021007a006406380e2807b008401dc02f0b462c7a010c02f006e00842d191ea8043008401bc5e5000e00dc01cc0050ed500de00c80e3007200dc8708c0a807329fc0034037800e29fc00c85a302f2038c60f87e30fae1e8c550905316d500be002801901c6001c60384ff005e29ec60a90e1230e305a017c005000e301c0ee84ff146a00640718659156600bc60b928126420aac2f585f1182a424c6098f610806154c0528877044206ec95491c10ba500be0028007003200b67dc82d0805300140139186804300640718007051600bc8708edc803300140038c0f09fe038c84d8021183200645ce8a7b18423f2c40186251782308c012c4030d490086002909b000e17943b58c0e803f15342eb8fa501fa0c141c98021013a098200dc5eb0be2047200cc005109e001a004c0051cad001e00482e90efe006c58d85e50b46001c00c80d4800f0024174801b1636168c58f801f000e2c82011c5e50031007e005859715c227ec0778b1c80370024174822501ee2c82004c009135a006c2cf89a6803725ac49282db01f500263bf8225134a17942d18009135200662cc861a801308944d285a31356001e87080e2800b007c00d849d0032001401186830ca618f431d86510d0218fc004816d02ce001c315853d06c616a424b8593022e31249b1401f800a056c004401b8032001401186811b16006400d8d4b0046345c00286530c7a18ec328868106c60dd46a18613028a16a40bc8593189233949668209041a0a445644019800a00240ad817302ce007c1ba836306de329c00c80251982350c6988d49020e010200cc009000a05cc0b3815b003e0d8c653863f0c76439c0b686830a6e0064328930f17e50096002817300490066004800502da006400fc00500fa4c64449401b8036002200cc009000a006400f81730caa0014329863b0ca218fc0ad816721ce32ac08b812d1d8a3ca2012c1671955007e004800502e600940908191003219542f580230ca6001c00f80291a2e334c6a48d4301da07041ef8013039a1bc43b18405062a3b446184025801200140b98009005a006432a85eb003e00940148013021a048c76889ba8053) (ReplayFast.packedGroup 6 0x1a401e805b04361094018856906b63f94028816f022618e404580b900ad016e01e84250b52179400a829501ad014e029803a807b189482d878b0a12014c2d491a3002a18340068937047e00a406680dd00b6189c1be84311c6e00f411880a480b702f402d808500de031200ac41120b6003402f80290a8e034c2d4815d234601a4284851b0112036c06e87af017a02c4174801480bf13942d4405781ba03346f28df509a237ca018c0e1016a015c073803080af02d407380e5016a006c05a800101ce03840718123010e01c415280bb00fe017c332859900ae001406c84c50051015e004859900ae236203fc123016a000407080e701c60034037805e80e302d400080e101ce038c09180710f7a01fc006890500bd01fe03887bd016a000407080e701c6048c07380b50002185c2f588d700fd01c605a80e101ce132400481230162021c090878f059a0b2c05d8071001a166426a800480e31cb438182310cd2093416b8071027621b2043c0870165039e07380e989921ff2073c121099200960ee84ff036a3ff445a80f5004903860908e9b1f7e1e2a06cc005041a006c07340d581aa01f2067c4cf0a4d0336267839c800f13b400340ab89de001a053c4f1000d026e1cb800681230e4400340898a32001a03dc51d000d01de221800680cf1114003405d89f2001a029c4f3000d012e21e8006808319c41a040258116033200dc01b002b01ec0608025000e1844025800500a6005405380290032111a012c02500820302012c3a3004a01d4006804b000a014c070859480a7030403a86110096001400a80290032150c00780c7102e001c012800d01220432012c025086e014c18988250219014e03a804b000a184402e800f018e198c00a80d900510096060804b000a01d405380e1002a00a403386850112031c331842f00ee127402980251e3d022628b810c80ef11443b4817c80cf019c086405d8bd6235c00c404b8b4605142cc800d009603042f280750c22186c014810d00ce001c027c37d2495012e8d1810c808f050c2a98fa90019009e2cc800c802b005400dc001028900560558075008e0054037800c802b176c12e8075003602ac332855302860dec73780750ef6033c00a8007118e031c0138eb3014e406c0bf810d09fe2522013c10d0ef6033c00a8007118e031c3a985db04ba1fec00480a701823f6c0138509075a100c258856d0a7500560cc8014804f406c0cd810d00d2013a00ac0270902176c14a801511b203ac07480f301120a94025800504ba176c2a9800d02620e542e785eb07ea0ffc30b879b0f761ee424e92671c9a3ea403b4027802a009c2ed86110066097481c8143072e03b47828f810136429c47c858300b9009e101804b000a154c00688f3004d03b62ed803301d7385472840e981da030206cc5430abe445c3c8837b1c9a40c462e4091886e43b42ca40899e7e2502035c4310ead00c605382e9006d009e03a800385d2017a000c0010052018486485a3004d000615b80010bc2106431580030802022403584c7006101ae000808903c600c600082b70bc2106431585a3000a17ac2ce800d000e028c03588710155000e15b85e100021064315859d0b56183a000c00123ce104c21390c901ad00062d5859d012200040188ff5056e168c00285eb0bc200343ca879f000603a42bd40018b4600142f585e10b3a003415b87950f3e07540ef8f05049e000c6ec857b00020ba407540918826183a035c4cf0b460014051809101de032400780d900d503be2d18005086601ae415806a81db0ba4058406b8b3a0032000c00100d5001600080048037000400d40eb800204da05dc001017501fe000807e810f000404340e980020452006c0010019039e00088d081cb000446140e380023f42070c0010895037e0008e7281bb000437c40db8002107a06cc00124c50356000830e819f000444140cb80023012064c00117e5031e0008b14818b00045a940c380022a4a060c00115ed02fe0008b9a817b00045d940b780022e9a059c001125d02c60008980815f00044dc40ad80022752055c00115d5029e0008b06814b00045af40a380022902050c00114c1027e0008aa4813b000456b409980022b1204bc00115b10256000885281270004620409180022dd2046c00118bd02160008bb480fb0004622407980022e3a03bc00117c901d60008b4c80e70004544406380022e2a02fc00113b1016e0008a1680b3000453b4055800227ba027c00112c1011e0008a04808700044cf403f800225da01ec001144900de0008990805300040148069187900a60008edf13a1008e0008b87171617bc5c7401980022d3400c814480430624003401f886e001a000c029004200fc81b80210052018c011800700021274010803f008619cc0148a7f24da168c2a685d700b2007c12f8ecf17d23cbc469804f0e3207fc347872707fe02ca011c021007e010c0148a7f00e9000602c8029004200fc53f85a30cf21f443b380011d5e133c39080430406487402c8023095e00f449d8add0182299a000c05b00b200a4010803f14fe168c33c87d10ece01542eb80430a9a42e42d5802301420004792837b0626011c7d281ff0d1e3cc4797872707b2013c3a6805f07520e9401b405b8242016c0148021007e29fc02180730a06004a02dc05b0052008401f85d7034e)) (q (ReplayFast.packedGroup 5 0x4c07240158022000400a8007800e006a008c01901c9003e00c80e5001e006a003c2e9000d003e00782e9000e003c0088611002a00c401982e9006e00fc0598009058202c400b85990009007601080e48023007400085a3002100760a282e905ce007405640259efe231c014837b0aa6050a003c007015d003e01980e48017003c012800b00210096005800f009a0392005c4ad0015004600880e4804300442eb80248033001c00880250bae0a2c010868503ba006453290ca8033004401285dd000e175c1458029004200740bf802d004e0b9c0a2801900ea1a2415780c70a121f62013c2e70181009600e8039032900460088013832a0072008c00709fe00e4010802b00c2004c2d485532186077427f8699096a3cdc012813302a2042c02081b71aa623f412f8010802700e4010802b002613fc03081dd0b52009c2a9802f0c8e0b1c11d803510ee1b2406740358a5a03a2017c039004200ac27f80610b52154c00990c3005e00d44428876806b033c783840105c2174a013c0270a6d00ce173801c805f00e40038033005e13fc0ee81b7117e21da017c4ff005d00ce70d82e5000e00ac00981690b7e075c27f81b7036a1b1488d810b01a2033c349847d0091004e27f802d00ca004c0b480331c360b942e0803d014e022403382bb0c5d00ce016816909fe004c32682c9014e023c01a802f83ba1b12015c007000a02a424e8039010617a2013c39f019d008e00f806d014e22c4044924c8043001c2ec92bc803b001c00e80310072008481b85d9000a030c02a8fcb013e047c02c402180420e2400e40218052001c0108073013a100c01580968043007427f81dd0072001c04a85dd00c20014054849d010100760038098802701dc04d80a6801b031449e80be800f01a40228001004e001401780290a86004c02e802d00fa07640258b65000e00f40538509085a193434682e5049e409c00d82c10045001e009802d00ba0764017802900fa0dec047923f240e492c06b800d01220fe400380210c8a192400e915b0b2500be01780138002024c022807d004e001401980290bde02dc1be913b078e03243d58eb30f1e1da406f80131c0643c4166801a8067184402385db20ce00cc325810e808f028c022802700fa05fc00080d90036024c00280b7008e3acc06a80c9055e239c3448029106a0032023c0b701be004c4f3856500d61f9c3c880290ef24a14023400780ba076402580a724ba001a025c04b009e001a013c02700a1013e03d8e34804f009c53f85a300d200a482c80b7009e0234050885900f1014602e8f6a807b00b402e80aa802b16a449b80150b52179402991a3019a) (q (ReplayFast.packedGroup 2 0x46a001c00f000e00043c584fb003e12fc22f8227014e022c01d8765112e159c1e14001801e001c00887fb005201a400d8001002e13ec00a80091ed600142a18003001602f4009877d0049002e007800b125a44ec00687e8802f003c00580c7000e01a417480428027003c005808d01961e840314007800e) (ReplayFast.packedGroup 1 0xf7001e001c27d803b0002176c00e40018002003c0038003168e13ec25d80230116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32402 : (runProg 6 (evenMask 217) (s32402,get4 s32402 0) p32402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h76 h84 h90 h93 h95 h96 h100 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u96 (R u95 (R u93 Z1580 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1581 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1582 93) 95) 96)
  have u127 := (R u96 (R u95 (R u93 Z1583 93) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4096 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R (R Z5084 u84 84) u90 90),Z859,Z859⟩,⟨(R u71 Z2023 71),(R Z5810 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z7299,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5215 u48 48) u91 91),Z1108,Z1108⟩,⟨Z2224,Z6026,Z2224,Z2224⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z370 71),(R Z4692 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1675 1),(R Z5377 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),(R Z6454 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩,⟨⟨(R Z620 u29 29),Z5010,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1894,(R Z5501 u91 91),Z1894,Z1894⟩,⟨(R u116 Z2642 116),Z6870,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5153 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2072,Z5833,Z2072,Z2072⟩,⟨(R u116 Z2910 116),(R Z7568 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z288,(R (R Z4367 u91 91) u127 127),Z288,Z288⟩,⟨(R u7 Z1145 7),Z5273,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6126,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3333⟩,⟨⟨Z440,(R Z4911 u84 84),Z440,Z440⟩,⟨(R u100 Z1741 100),(R Z5395 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6546 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3564⟩,⟨⟨(R u30 Z669 30),(R Z5028 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1923,(R Z5733 u48 48),Z1923,Z1923⟩,⟨(R u116 Z2703 116),Z6900,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4223,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5176 u48 48) u84 84),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2125 121),(R Z5850 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),(R Z7742 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4607,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1239 57),(R Z5294 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2282 100),Z6218,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3380⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨Z1791,(R (R Z5411 u90 90) u127 127),Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z6658,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),Z5044,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1960,Z5766,Z1960,Z1960⟩,⟨Z2755,Z6947,Z2755,Z2755⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u87 87),(R (R Z5192 u84 84) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2185,Z5954,Z2185,Z2185⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z338 7),(R Z4658 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5319 u90 90) u91 91),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2330,Z6378,Z2330,Z2330⟩,Z3443⟩,⟨⟨(R u76 Z583 76),(R Z4950 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u100 Z1853 100),(R Z5475 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6793,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3694⟩,⟨⟨(R u76 Z802 76),(R Z5063 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z7060,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4107,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R (R (R Z5095 u48 48) u84 84) u91 91),Z875,Z875⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5818 u48 48),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z2874 u87 87),(R Z7413 u28 28),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5220 u91 91),Z1115,Z1115⟩,⟨Z2232,Z6046,Z2232,Z2232⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4707 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6482,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨Z1900,(R (R Z5505 u91 91) u127 127),Z1900,Z1900⟩,⟨(R u116 Z2647 116),Z6886,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4167 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5158 u48 48) u84 84),Z917,Z917⟩,⟨Z2076,(R Z5838 u48 48),Z2076,Z2076⟩,⟨(R u116 Z2923 116),(R Z7590 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z292,Z4556,Z292,Z292⟩,⟨Z1189,Z5277,Z1189,Z1189⟩,⟨Z2269,Z6150,Z2269,Z2269⟩,Z3341⟩,⟨⟨(R Z462 u12 12),(R Z4915 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u100 Z1750 100),(R (R Z5399 u48 48) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2482,(R Z6566 u28 28),Z2482,Z2482⟩,Z3572⟩,⟨⟨Z683,Z5032,Z683,Z683⟩,⟨Z1931,Z5740,Z1931,Z1931⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6919,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5180 u84 84),Z982,Z982⟩,⟨Z2136,Z5857,Z2136,Z2136⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),Z4627,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5300,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6270,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3386⟩,⟨⟨(R u76 Z523 76),Z4935,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u100 Z1797 100),(R Z5415 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2522 57),Z6690,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1966,(R Z5770 u48 48),Z1966,Z1966⟩,⟨Z2764,Z6960,Z2764,Z2764⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4287 u48 48) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5199 u90 90),Z1079,Z1079⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),(R Z4666 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5324 u90 90) u91 91),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2339,Z6398,Z2339,Z2339⟩,Z3469⟩,⟨⟨(R u76 Z587 76),(R Z4957 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u100 Z1857 100),(R (R Z5481 u48 48) u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2602 116),Z6798,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩,⟨⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),Z5794,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2821,Z7074,Z2821,Z2821⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4118 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R (R Z5141 u48 48) u84 84),Z884,Z884⟩,⟨(R u100 Z2061 100),(R (R Z5822 u48 48) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,Z7495,Z2878,Z2878⟩⟩,⟨⟨Z247,(R Z4347 u91 91),Z247,Z247⟩,⟨(R Z1124 u94 94),Z5265,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,Z3317⟩,⟨⟨(R u65 Z418 65),Z4722,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,(R Z5386 u90 90),Z1706,Z1706⟩,⟨(R Z2423 u48 48),Z6506,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3528⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1908,(R Z5710 u48 48),Z1908,Z1908⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z5164 u84 84) u127 127),Z926,Z926⟩,⟨(R u57 Z2089 57),(R (R Z5842 u48 48) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,Z4571,Z296,Z296⟩,⟨(R Z1206 u32 32),(R Z5285 u48 48),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2273 100),Z6178,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨Z473,(R (R Z4920 u84 84) u127 127),Z473,Z473⟩,⟨Z1755,(R Z5403 u90 90),Z1755,Z1755⟩,⟨Z2489,Z6614,Z2489,Z2489⟩,Z3613⟩,⟨⟨Z696,(R Z5036 u48 48),Z696,Z696⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5749 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6926,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),(R Z5184 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5861 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5307,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2310,Z6318,Z2310,Z2310⟩,Z3413⟩,⟨⟨(R u76 Z575 76),(R Z4942 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u100 Z1845 100),(R Z5461 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),Z6720,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z5052,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1972,Z5776,Z1972,Z1972⟩,⟨(R Z2770 u125 125),(R Z6982 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4295 u90 90),Z141,Z141⟩,⟨(R u30 Z1087 30),(R Z5203 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2200,Z5986,Z2200,Z2200⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4671 u48 48) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5368 u90 90),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2346 u125 125),Z6418,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3475⟩,⟨⟨(R u76 Z591 76),(R Z4961 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5490 u48 48) u91 91),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2629,Z6818,Z2629,Z2629⟩,Z3726⟩,⟨⟨(R u65 Z843 65),(R (R Z5072 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z5799 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2830,Z7158,Z2830,Z2830⟩,(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4127 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R Z5147 u84 84) u127 127),Z897,Z897⟩,⟨(R u100 Z2068 100),Z5826,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7514,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z271,(R Z4360 u91 91),Z271,Z271⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1735 u36 36),(R (R Z5390 u48 48) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2429,Z6522,Z2429,Z2429⟩,Z3546⟩,⟨⟨(R u30 Z658 30),Z5024,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1919,Z5719,Z1919,Z1919⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6895,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4194 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5172 u48 48) u84 84),Z943,Z943⟩,⟨(R u121 Z2117 121),(R (R Z5846 u48 48) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7637,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4587 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R u76 Z2278 76),Z6202,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3373⟩,⟨⟨(R Z491 u90 90),Z4927,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1787 u36 36),(R (R Z5407 u90 90) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2504 u128 128),Z6638,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3635⟩,⟨⟨(R Z703 u94 94),(R Z5040 u48 48),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1955,Z5756,Z1955,Z1955⟩,⟨Z2746,Z6934,Z2746,Z2746⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4254 u90 90) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R Z5188 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2171,(R Z5868 u127 127),Z2171,Z2171⟩,(R u57 Z3019 57)⟩,⟨⟨Z334,(R Z4651 u48 48),Z334,Z334⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5312 u127 127),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6358,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R Z4946 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u100 Z1849 100),(R Z5467 u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2550 121),Z6753,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩,⟨⟨(R u96 Z798 96),(R Z5056 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1977,(R Z5782 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2806 126),(R Z6993 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4300 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1099 u54 54),(R (R Z5207 u90 90) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2216,Z6006,Z2216,Z2216⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4686,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1663 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6434,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩,⟨⟨(R u76 Z596 76),(R (R Z4965 u91 91) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 Z1866 100),(R Z5496 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2634 u52 52),(R Z6841 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩,⟨⟨(R u65 Z851 65),(R (R Z5079 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z5803,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z7216,Z2836,Z2836⟩,(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4098,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5085 u84 84) u90 90),Z864,Z864⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨Z2854,Z7303,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5216 u91 91),Z1109,Z1109⟩,⟨Z2226,Z6030,Z2226,Z2226⟩,(R u126 Z3205 126)⟩,⟨⟨Z386,Z4695,Z386,Z386⟩,⟨(R u65 Z1689 65),(R Z5378 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z6462,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3510⟩,⟨⟨Z621,(R Z5011 u127 127),Z621,Z621⟩,⟨Z1897,(R (R Z5502 u91 91) u127 127),Z1897,Z1897⟩,⟨(R u116 Z2644 116),Z6880,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4162 u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5154 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z2073 100),Z5835,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z2911 116),(R Z7578 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z289,Z4531,Z289,Z289⟩,⟨(R u7 Z1148 7),Z5274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6130 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3335⟩,⟨⟨Z459,(R Z4912 u84 84),Z459,Z459⟩,⟨Z1743,(R (R Z5396 u90 90) u127 127),Z1743,Z1743⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6550 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3568⟩,⟨⟨Z679,(R Z5029 u48 48),Z679,Z679⟩,⟨Z1924,(R Z5734 u48 48),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6904,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4226 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R (R (R Z5177 u48 48) u84 84) u127 127),Z971,Z971⟩,⟨(R u121 Z2126 121),(R (R Z5851 u48 48) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R Z7743 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4615,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1244 57),(R Z5295 u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6222,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3382⟩,⟨⟨(R Z514 u12 12),Z4932,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u100 Z1792 100),(R Z5412 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2512 57),Z6674,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1962,(R Z5767 u127 127),Z1962,Z1962⟩,⟨Z2757,Z6948,Z2757,Z2757⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4279 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z5193 u90 90) u91 91),Z1076,Z1076⟩,⟨Z2186,Z5958,Z2186,Z2186⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z339 7),(R Z4659 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1490 93),(R (R (R Z5320 u48 48) u90 90) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2332,Z6382,Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u76 Z584 76),(R (R Z4951 u90 90) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5478 u91 91),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6794,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5064 u84 84),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z7064,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4111,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5096 u84 84) u91 91),Z877,Z877⟩,⟨(R u100 Z2057 100),(R Z5819 u48 48),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7418,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4334 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5221 u91 91) u127 127),Z1118,Z1118⟩,⟨Z2233,Z6050,Z2233,Z2233⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4711,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R (R Z5383 u48 48) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z6490,Z2413,Z2413⟩,Z3519⟩,⟨⟨(R u93 Z635 93),Z5016,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1902,(R Z5506 u91 91),Z1902,Z1902⟩,⟨(R u116 Z2649 116),Z6887,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z5159 u84 84),Z919,Z919⟩,⟨Z2080,(R Z5839 u48 48),Z2080,Z2080⟩,⟨(R Z2928 u128 128),(R Z7591 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z293,(R Z4563 u48 48),Z293,Z293⟩,⟨Z1195,(R Z5278 u48 48),Z1195,Z1195⟩,⟨(R u100 Z2270 100),Z6154,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3351⟩,⟨⟨(R Z464 u12 12),(R Z4917 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u100 Z1752 100),(R (R Z5400 u48 48) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2484,Z6602,Z2484,Z2484⟩,Z3574⟩,⟨⟨Z685,Z5033,Z685,Z685⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨Z2719,Z6920,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4239,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5181 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2140,Z5858,Z2140,Z2140⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),Z4631,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1294 30),Z5301,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u76 Z2287 76),Z6294,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3388⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4936 u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u100 Z1799 100),(R (R Z5416 u90 90) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),Z6698,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5049,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1968,(R Z5771 u48 48),Z1968,Z1968⟩,⟨(R Z2766 u125 125),(R Z6961 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4288 u48 48) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5200 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z343 7),(R Z4667 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5325 u90 90) u91 91),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2342 u125 125),Z6402,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3470⟩,⟨⟨(R u76 Z588 76),(R Z4958 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5485 u91 91),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2605,Z6800,Z2605,Z2605⟩,Z3712⟩,⟨⟨(R u1 Z817 1),(R Z5069 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z5796 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z7078,Z2825,Z2825⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4119 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R Z5144 u84 84),Z885,Z885⟩,⟨(R u100 Z2062 100),Z5823,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2888,Z7504,Z2888,Z2888⟩⟩,⟨⟨Z268,(R Z4350 u91 91),Z268,Z268⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z4723,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,(R Z5387 u90 90),Z1712,Z1712⟩,⟨(R Z2425 u48 48),Z6510,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3530⟩,⟨⟨Z653,(R Z5020 u127 127),Z653,Z653⟩,⟨Z1909,Z5712,Z1909,Z1909⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R Z5165 u48 48) u84 84),Z935,Z935⟩,⟨(R u57 Z2095 57),(R Z5843 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z7596 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,Z4575,Z297,Z297⟩,⟨(R Z1207 u32 32),Z5286,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,Z6182,Z2274,Z2274⟩,Z3357⟩,⟨⟨(R u76 Z477 76),(R Z4921 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1758,(R Z5404 u90 90),Z1758,Z1758⟩,⟨Z2498,Z6618,Z2498,Z2498⟩,Z3620⟩,⟨⟨(R Z699 u94 94),(R Z5037 u48 48),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1951,Z5750,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z6928,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5185 u84 84),Z1046,Z1046⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z326 71),(R Z4646 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5308,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6334,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3415⟩,⟨⟨(R u76 Z576 76),(R Z4943 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u100 Z1846 100),(R Z5462 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2544 121),Z6723,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3672⟩,⟨⟨(R u76 Z795 76),(R Z5053 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1974,(R Z5778 u127 127),Z1974,Z1974⟩,⟨(R Z2771 u125 125),Z6985,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4296 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,(R Z5204 u90 90),Z1088,Z1088⟩,⟨Z2204,(R Z5990 u28 28),Z2204,Z2204⟩,Z3071⟩,⟨⟨(R u71 Z363 71),Z4675,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1649 96),(R Z5369 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2377 126),Z6422,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨(R u76 Z592 76),(R Z4962 u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1862 100),(R (R Z5491 u48 48) u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2630,(R Z6829 u28 28),Z2630,Z2630⟩,Z3727⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),(R Z5800 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2832,Z7162,Z2832,Z2832⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4132 u84 84) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R Z5148 u84 84),Z909,Z909⟩,⟨(R u100 Z2069 100),(R Z5827 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u116 Z2905 116),Z7516,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z285,(R Z4362 u91 91),Z285,Z285⟩,⟨(R u7 Z1135 7),(R Z5270 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,Z3324⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1736 u36 36),(R Z5391 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2432,Z6530,Z2432,Z2432⟩,Z3547⟩,⟨⟨(R u30 Z660 30),Z5025,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1920,Z5723,Z1920,Z1920⟩,⟨(R u116 Z2697 116),Z6896,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4195 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5173 u48 48) u84 84),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2119 121),(R Z5847 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),(R Z7692 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4594 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1228 96),(R Z5291 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2279 100),Z6206,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3375⟩,⟨⟨Z493,Z4928,Z493,Z493⟩,⟨(R Z1788 u36 36),(R Z5408 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2505 u128 128),Z6642,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3641⟩,⟨⟨(R Z704 u94 94),(R (R Z5041 u48 48) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1956,Z5759,Z1956,Z1956⟩,⟨Z2748,Z6938,Z2748,Z2748⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4255 u90 90) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R (R Z5189 u84 84) u127 127),Z1056,Z1056⟩,⟨Z2177,Z5869,Z2177,Z2177⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z335 7),(R Z4654 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5316 u90 90) u91 91),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2321 u61 61),(R Z6362 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3427⟩,⟨⟨(R u76 Z580 76),(R Z4947 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5468 u91 91),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2551 121),Z6781,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3690⟩,⟨⟨Z799,(R (R Z5057 u84 84) u90 90),Z799,Z799⟩,⟨(R u7 Z1981 7),Z5783,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),(R Z6995 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4303 u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1103,(R Z5211 u91 91),Z1103,Z1103⟩,⟨Z2220,Z6010,Z2220,Z2220⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4688,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1666 1),(R Z5373 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),Z6438,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨(R u76 Z597 76),Z5007,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1871,(R Z5497 u91 91),Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z6857,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),Z5804,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2840,(R Z7217 u28 28),Z2840,Z2840⟩,(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,(R (R Z5086 u84 84) u90 90),Z866,Z866⟩,⟨(R (R Z2052 u36 36) u48 48),Z5814,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2863,(R Z7322 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4310 u90 90) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5218 u91 91),Z1112,Z1112⟩,⟨Z2228,Z6034,Z2228,Z2228⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,Z4699,Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z5379 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6466,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3512⟩,⟨⟨(R Z625 u29 29),Z5012,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1898,(R Z5503 u91 91),Z1898,Z1898⟩,⟨(R u116 Z2645 116),Z6884,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4163 u48 48) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5155 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z2074 100),(R Z5836 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2916 116),Z7581,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z290,Z4535,Z290,Z290⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6138,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3337⟩,⟨⟨Z460,(R Z4913 u84 84),Z460,Z460⟩,⟨Z1746,(R (R Z5397 u48 48) u90 90),Z1746,Z1746⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6554 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3569⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨Z1925,(R Z5735 u48 48),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6905,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4227 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨(R u121 Z2128 121),(R (R Z5852 u48 48) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4618 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1250 57),(R Z5296 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2284 76),Z6238,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3384⟩,⟨⟨(R Z515 u12 12),Z4933,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u100 Z1793 100),(R Z5413 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2515 57),Z6678,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R Z5046 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1963,(R Z5768 u48 48),Z1963,Z1963⟩,⟨Z2758,Z6951,Z2758,Z2758⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5197 u90 90),Z1077,Z1077⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z340 7),(R Z4662 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5321 u90 90) u91 91),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2334,Z6386,Z2334,Z2334⟩,Z3446⟩,⟨⟨(R u76 Z585 76),(R Z4955 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u100 Z1855 100),(R Z5479 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u96 Z804 96),(R (R Z5066 u48 48) u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z7067,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4114,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R Z5099 u84 84) u91 91),Z879,Z879⟩,⟨Z2058,(R Z5820 u48 48),Z2058,Z2058⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7491 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4342 u48 48) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5261 u48 48),Z1121,Z1121⟩,⟨Z2234,Z6058,Z2234,Z2234⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4715,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1703 65),(R Z5384 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2420,(R Z6494 u28 28),Z2420,Z2420⟩,Z3521⟩,⟨⟨(R u93 Z644 93),Z5017,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1903,(R (R Z5507 u91 91) u127 127),Z1903,Z1903⟩,⟨Z2651,Z6888,Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5162 u84 84),Z922,Z922⟩,⟨Z2083,(R Z5840 u48 48),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z7592 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4564 u48 48),Z294,Z294⟩,⟨(R Z1203 u32 32),Z5279,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2271,Z6158,Z2271,Z2271⟩,Z3352⟩,⟨⟨(R u76 Z467 76),(R Z4918 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u100 Z1753 100),(R (R Z5401 u48 48) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,Z6606,Z2485,Z2485⟩,Z3575⟩,⟨⟨Z689,Z5034,Z689,Z689⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5742 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2735,Z6924,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4243,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5182 u84 84) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2145,(R Z5859 u127 127),Z2145,Z2145⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z318 71),Z4635,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1305 30),(R Z5302 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6306,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3390⟩,⟨⟨(R u76 Z573 76),(R (R Z4937 u90 90) u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1805,(R (R Z5417 u90 90) u127 127),Z1805,Z1805⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5050 u127 127),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1969,(R Z5772 u48 48),Z1969,Z1969⟩,⟨(R Z2767 u125 125),Z6966,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4290 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5201 u48 48) u90 90),Z1082,Z1082⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),(R Z4668 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2344 u125 125),Z6406,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3471⟩,⟨⟨(R u76 Z589 76),(R (R Z4959 u48 48) u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u100 Z1859 100),(R (R Z5488 u48 48) u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5070 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z5797 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,(R Z7097 u28 28),Z2826,Z2826⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4123 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5145 u84 84),Z887,Z887⟩,⟨Z2064,Z5824,Z2064,Z2064⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7506,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z269,(R Z4354 u91 91),Z269,Z269⟩,⟨(R Z1127 u94 94),(R Z5267 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R Z4730 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z5388 u90 90),Z1729,Z1729⟩,⟨(R Z2426 u48 48),Z6514,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3534⟩,⟨⟨Z654,(R Z5022 u48 48),Z654,Z654⟩,⟨Z1911,Z5715,Z1911,Z1911⟩,⟨(R u116 Z2693 116),Z6893,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4186 u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z5166 u84 84),Z940,Z940⟩,⟨(R u121 Z2112 121),(R Z5844 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z7619,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,Z4579,Z298,Z298⟩,⟨(R u96 Z1222 96),Z5288,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u76 Z2275 76),Z6190,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3359⟩,⟨⟨(R u76 Z479 76),(R Z4922 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1763,(R Z5405 u90 90),Z1763,Z1763⟩,⟨(R Z2501 u128 128),Z6626,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3632⟩,⟨⟨(R Z701 u94 94),(R Z5038 u48 48),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1952,(R Z5752 u127 127),Z1952,Z1952⟩,⟨(R (R Z2744 u54 54) u61 61),Z6931,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4250 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u29 29),(R (R Z5186 u84 84) u127 127),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z329 71),(R Z4647 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5309 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6350,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R Z4944 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5463 u91 91) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2547 121),Z6725,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z5054,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1975,Z5779,Z1975,Z1975⟩,⟨(R u126 Z2800 126),Z6986,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4298 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u30 Z1090 30),(R Z5205 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4679,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5370 u90 90),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2380 126),Z6426,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3495⟩,⟨⟨(R u76 Z594 76),(R Z4963 u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5492 u48 48) u91 91),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2632,Z6832,Z2632,Z2632⟩,Z3729⟩,⟨⟨(R u65 Z847 65),(R (R Z5077 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R (R Z5801 u48 48) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,Z7171,Z2833,Z2833⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5150 u48 48) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2070,Z5829,Z2070,Z2070⟩,⟨Z2907,Z7556,Z2907,Z2907⟩⟩,⟨⟨Z286,(R Z4363 u91 91),Z286,Z286⟩,⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u65 Z431 65),(R (R Z4906 u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1739 100),(R Z5392 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2438,(R Z6538 u28 28),Z2438,Z2438⟩,Z3550⟩,⟨⟨Z663,Z5026,Z663,Z663⟩,⟨Z1921,Z5730,Z1921,Z1921⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6897,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5174 u48 48) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2121 121),(R Z5848 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),Z7717,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4596 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5292 u48 48),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2280,Z6210,Z2280,Z2280⟩,Z3376⟩,⟨⟨Z506,Z4929,Z506,Z506⟩,⟨(R Z1789 u36 36),(R Z5409 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2506 u128 128),Z6650,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z5042,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1957,Z5763,Z1957,Z1957⟩,⟨Z2749,Z6940,Z2749,Z2749⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4271 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),(R Z5190 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2180,(R Z5871 u127 127),Z2180,Z2180⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R Z4655 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5317 u90 90) u91 91),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2323,Z6370,Z2323,Z2323⟩,Z3430⟩,⟨⟨(R u76 Z581 76),(R Z4948 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1851 100),(R Z5469 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u96 Z800 96),(R (R Z5058 u84 84) u91 91),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),(R Z6996 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4304 u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1105,(R Z5212 u91 91),Z1105,Z1105⟩,⟨Z2221,Z6014,Z2221,Z2221⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z368 71),(R Z4690 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1672 1),(R (R Z5375 u48 48) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),Z6446,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩,⟨⟨(R u76 Z598 76),Z5008,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1879,(R (R Z5498 u91 91) u127 127),Z1879,Z1879⟩,⟨(R Z2637 u52 52),Z6858,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),Z5805,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,(R Z7254 u28 28),Z2848,Z2848⟩,(R Z4063 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4103,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R (R Z5087 u84 84) u90 90) u127 127),Z873,Z873⟩,⟨(R Z2053 u36 36),(R Z5817 u48 48),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7359 u28 28),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5219 u91 91),Z1114,Z1114⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4703,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R Z5380 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z6470,Z2396,Z2396⟩,Z3515⟩,⟨⟨(R u93 Z631 93),(R Z5014 u48 48),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1899,(R Z5504 u91 91),Z1899,Z1899⟩,⟨(R u116 Z2646 116),Z6885,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z2075 100),(R Z5837 u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2917 116),(R Z7589 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z291,Z4539,Z291,Z291⟩,⟨Z1183,(R Z5276 u127 127),Z1183,Z1183⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6142,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3339⟩,⟨⟨(R Z461 u12 12),(R (R Z4914 u48 48) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u100 Z1749 100),(R (R Z5398 u48 48) u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6558 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3570⟩,⟨⟨Z682,Z5031,Z682,Z682⟩,⟨Z1928,(R Z5736 u48 48),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6906,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5179 u84 84),Z976,Z976⟩,⟨Z2131,Z5855,Z2131,Z2131⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),(R Z4623 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5297 u48 48) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2285 100),Z6246,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩,⟨⟨(R Z518 u12 12),Z4934,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1796 100),(R (R Z5414 u90 90) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2518 57),Z6686,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),Z5047,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1965,(R Z5769 u48 48),Z1965,Z1965⟩,⟨Z2761,Z6953,Z2761,Z2761⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4286 u48 48) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5198 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2188,Z5966,Z2188,Z2188⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),(R Z4663 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5322 u90 90) u91 91),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2336,Z6390,Z2336,Z2336⟩,Z3449⟩,⟨⟨(R u76 Z586 76),(R Z4956 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5480 u91 91) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2598 116),(R Z6796 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3708⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z7069,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4115,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5139 u84 84),Z882,Z882⟩,⟨Z2059,(R Z5821 u48 48),Z2059,Z2059⟩,⟨(R (R Z2877 u87 87) u127 127),Z7493,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4346 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5264,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2235,(R Z6062 u28 28),Z2235,Z2235⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4719 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),(R Z5385 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2422 u48 48),Z6502,(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3524⟩,⟨⟨(R Z647 u79 79),Z5018,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1905,(R (R Z5508 u91 91) u127 127),Z1905,Z1905⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4178 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z5163 u84 84),Z924,Z924⟩,⟨(R u57 Z2086 57),(R Z5841 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,Z4567,Z295,Z295⟩,⟨Z1205,Z5280,Z1205,Z1205⟩,⟨(R u76 Z2272 76),Z6174,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3353⟩,⟨⟨(R u76 Z470 76),(R Z4919 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u100 Z1754 100),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2487,Z6610,Z2487,Z2487⟩,Z3579⟩,⟨⟨Z693,(R Z5035 u127 127),Z693,Z693⟩,⟨(R (R Z1949 u46 46) u54 54),Z5748,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6925,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5183 u84 84),Z1023,Z1023⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4639,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5305,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z6310 u28 28),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u76 Z574 76),(R Z4941 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1817,(R (R Z5457 u48 48) u91 91),Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z6716,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z5051,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1971,(R (R Z5773 u48 48) u127 127),Z1971,Z1971⟩,⟨(R Z2769 u125 125),Z6976,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5202 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4670 u48 48) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5366 u48 48) u90 90),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2345 u125 125),(R Z6410 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3472⟩,⟨⟨(R u76 Z590 76),(R Z4960 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5489 u48 48) u91 91),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3725⟩,⟨⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R Z5798 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2827,(R Z7129 u28 28),Z2827,Z2827⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4126 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z889,(R Z5146 u84 84),Z889,Z889⟩,⟨(R u100 Z2067 100),Z5825,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7512 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,(R Z4358 u91 91),Z270,Z270⟩,⟨(R Z1128 u94 94),Z5268,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,Z6098,Z2239,Z2239⟩,Z3321⟩,⟨⟨(R u65 Z424 65),(R Z4731 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u36 36),(R (R Z5389 u90 90) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2428,Z6518,Z2428,Z2428⟩,Z3545⟩,⟨⟨Z657,Z5023,Z657,Z657⟩,⟨Z1914,(R Z5718 u48 48),Z1914,Z1914⟩,⟨(R u116 Z2694 116),Z6894,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R Z4191 u90 90),Z35,Z35⟩,⟨Z941,(R Z5170 u84 84),Z941,Z941⟩,⟨(R u121 Z2115 121),(R Z5845 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z7622,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4586 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1223 96),Z5289,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6194 u28 28),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3372⟩,⟨⟨(R u76 Z481 76),Z4926,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1765,(R Z5406 u90 90),Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z6634,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3633⟩,⟨⟨(R Z702 u94 94),(R Z5039 u48 48),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1954,(R Z5754 u48 48),Z1954,Z1954⟩,⟨(R Z2745 u61 61),Z6933,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4251 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),(R Z5187 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3018⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4650 u48 48),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R Z1365 u28 28),Z5310,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6354,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u76 Z578 76),(R (R Z4945 u48 48) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u100 Z1848 100),(R (R Z5466 u48 48) u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2548 121),Z6726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R u76 Z797 76),(R Z5055 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1976,Z5780,Z1976,Z1976⟩,⟨(R u126 Z2803 126),Z6987,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3862⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4299 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1093 30),(R Z5206 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4683,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6430,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩,⟨⟨(R u76 Z595 76),(R Z4964 u91 91),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5493 u48 48) u91 91) u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2633,Z6833,Z2633,Z2633⟩,Z3732⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z5802,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2834,(R Z7178 u28 28),Z2834,Z2834⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5151 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2071,Z5832,Z2071,Z2071⟩,⟨Z2908,Z7563,Z2908,Z2908⟩⟩,⟨⟨Z287,(R Z4364 u91 91),Z287,Z287⟩,⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6118,Z2245,Z2245⟩,Z3328⟩,⟨⟨Z436,(R Z4910 u84 84),Z436,Z436⟩,⟨(R u100 Z1740 100),(R Z5394 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2449 u79 79),(R Z6542 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3551⟩,⟨⟨(R u30 Z666 30),Z5027,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1922,(R Z5732 u48 48),Z1922,Z1922⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6898,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4215,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5175 u48 48) u84 84),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2123 121),(R (R Z5849 u48 48) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),Z7719,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4603,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5293 u48 48),Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z6214,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3378⟩,⟨⟨Z509,(R Z4930 u48 48),Z509,Z509⟩,⟨(R Z1790 u36 36),(R Z5410 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,Z6654,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5043,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1959,Z5765,Z1959,Z1959⟩,⟨Z2752,Z6942,Z2752,Z2752⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R Z4272 u90 90),Z88,Z88⟩,⟨(R u93 Z1067 93),(R (R Z5191 u84 84) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2183,(R Z5872 u127 127),Z2183,Z2183⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R Z4656 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5318 u90 90) u91 91),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2325,Z6374,Z2325,Z2325⟩,Z3441⟩,⟨⟨(R u76 Z582 76),(R Z4949 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5471 u91 91),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6787,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5062 u84 84),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u7 Z1986 7),(R Z5785 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z7055,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3868⟩⟩,⟨⟨⟨Z194,(R Z4306 u90 90),Z194,Z194⟩,⟨Z1106,(R Z5214 u91 91),Z1106,Z1106⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z4691 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1674 1),(R Z5376 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2390 126),Z6450,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩,⟨⟨Z599,Z5009,Z599,Z599⟩,⟨Z1893,(R Z5500 u91 91),Z1893,Z1893⟩,⟨(R u116 Z2640 116),Z6869,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3738⟩,⟨⟨(R u65 Z856 65),(R (R Z5082 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R Z5806 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2851,Z7294,Z2851,Z2851⟩,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32402 ok32402)
