import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s41603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 7305793441184017317910) (lf 57349)) (node (lf 123705863905425) (lf 125353654517788) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115288703129) (lf 1035933477612863552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549304248956297288) (lf 8265042167208377647162) (lf 1549304248956297288) (lf 1549304248956297288))) (node (node (lf 10268778629) (lf 3375405) (lf 87966836457504) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 963870384875814966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691421873) (lf 837769590141796380) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 8855473100950141190230) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3391835) (lf 891809489148756016) (lf 9731940489)) (node (lf 130303739125901) (lf 1116998269764829248) (lf 130303739125901) (lf 130303739125901)) (node (lf 7896134315035445444742) (lf 1117024657037197340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145161) (lf 7305676339897124077576) (lf 16175145161) (lf 16175145161))) (node (node (lf 828750302635278472) (lf 94568201642028) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 1117019160754192486) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 8633977045384704884788) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107241) (lf 7010501415318493364236) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335429) (lf 3244301) (lf 6272631660065350516762) (lf 1335429)) (node (lf 12013838499) (lf 837764098019508268) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559963) (lf 1080981568514555990) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 9150593969139103825978) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 3408183) (lf 7305766427282834440228) (lf 1663115)) (node (lf 15637717129) (lf 1080963975187660854) (lf 15637717129) (lf 15637717129)) (node (lf 5570601027) (lf 1026922976333217820) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 8855491117547673960538) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 12013707411) (lf 3457381) (lf 1071965575314260038) (lf 12013707411)) (node (lf 3154468903) (lf 1008923970718318603) (lf 3154468903) (lf 3154468903)) (node (lf 12101460473106039095364) (lf 9150422824656682041388) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690250) (lf 882780299661443080) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 981886983751221386) (lf 119856968712199) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101716973740181) (lf 125354526933020) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 8855446060660679245876) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 891813890684928012) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1044928582373425178) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1116987273641295883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 1117018062114979940) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 9150566950839874437184) (lf 15101321423) (lf 15101321423))) (node (node (lf 647179) (lf 3522881) (lf 999900283486847014) (lf 647179)) (node (lf 90068884478223274941366282) (lf 1026922978682372154) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 55530236715013) (lf 1008916274136809500) (lf 55530236715013) (lf 55530236715013)) (node (lf 128108608643271) (lf 9150666050922397696102) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268876933) (lf 3408241) (lf 891820484265033796) (lf 10268876933)) (node (lf 1450033) (lf 1035947767908483083) (lf 1450033) (lf 1450033)) (node (lf 12175256455500754599946) (lf 9150566939844758159404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 4228128799) (lf 131951596986480) (lf 4228128799) (lf 4228128799)) (node (lf 11437512784544503578662) (lf 1116987275789402156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14094467220) (lf 8633941017687197483062) (lf 14094467220) (lf 14094467220)) (node (lf 2023655) (lf 6272613642368306118676) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7231862348606289805445) (lf 3326241) (lf 747685504442744864) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 1026919680147488820) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 1035922479140667420) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 8634085142770878251080) (lf 6510223393) (lf 6510223393))) (node (node (lf 1695879) (lf 3195211) (lf 1044931881982099498) (lf 1695879)) (node (lf 8633913991695749628042) (lf 963875882433953856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15369543813) (lf 1053962166686400540) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 7305604282303086018568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 130857453862992) (lf 7895918115861830975622)) (node (lf 106114751766673) (lf 1080987063388209159) (lf 106114751766673) (lf 106114751766673)) (node (lf 13557596300) (lf 7896044232040197341236) (lf 13557596300) (lf 13557596300)) (node (lf 132507192058031) (lf 7305586270103599759372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14966579351) (lf 102263641554972) (lf 14966579351) (lf 14966579351)) (node (lf 135801968320663) (lf 1026920780799967286) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 8412724203990356328502) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941693) (lf 7305631311597431685142) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 1044943975268007958) (lf 548869)) (node (lf 1008894837821472912) (lf 128651921014812) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16711688377) (lf 963880281621315656) (lf 16711688377) (lf 16711688377)) (node (lf 6107586635) (lf 8855401027962940342330) (lf 6107586635) (lf 6107586635))) (node (node (lf 110511187435657) (lf 3522861) (lf 1071984265401319456) (lf 110511187435657)) (node (lf 15637733541) (lf 981884783653765174) (lf 15637733541) (lf 15637733541)) (node (lf 106115557171377) (lf 981884780365135900) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 8412724223781565628506) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 3539291) (lf 127555160703024) (lf 11879456905)) (node (lf 103915460010125) (lf 1008916274136809479) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 8264952087519248678956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 792708306576998408) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 50031738724379) (lf 98966248185908) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 1117021359777448042) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 8486466143189543338036) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 8781388846397831544844) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1597575) (lf 3162383) (lf 7453223280784909303834) (lf 1597575)) (node (lf 15235080355) (lf 963864884028997643) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276699) (lf 1035947771264024666) (lf 105015911276699) (lf 105015911276699)) (node (lf 191321466421276) (lf 9150666026733141884986) (lf 191321466421276) (lf 191321466421276))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 127554355331108) (lf 9887652990688889487364)) (node (lf 15637880969) (lf 1116992772475125814) (lf 15637880969) (lf 15637880969)) (node (lf 13356277955) (lf 1116994970222805020) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 8634103170363527299168) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14161207443) (lf 3424615) (lf 15570763856) (lf 14161207443)) (node (lf 7449468967) (lf 1026938372113596502) (lf 7449468967) (lf 7449468967)) (node (lf 128106595147973) (lf 8043681230626878980140) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071985919098699946) (lf 891787498379329544) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214830107) (lf 123155503644679) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 136349643374620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 8855464075059188760628) (lf 1794259) (lf 1794259)) (node (lf 135255098540210) (lf 7305766414088694906892) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 891813891624452122) (lf 4630683653)) (node (lf 15369281699) (lf 837768495797583924) (lf 15369281699) (lf 15369281699)) (node (lf 35738356244535) (lf 1080992563630833770) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 8634103152771341254720) (lf 14967070879) (lf 14967070879))) (node (node (lf 647215) (lf 3195205) (lf 855775194571587622) (lf 647215)) (node (lf 102816082665643) (lf 1035930175722176523) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907571876035) (lf 1080973869248479260) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 630578719991365640) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1237015) (lf 3539313) (lf 127556502880324) (lf 1237015)) (node (lf 62126769446957) (lf 1080983766665396314) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698537163) (lf 9150593961442522431532) (lf 14698537163) (lf 14698537163)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6375596059) (lf 94567060045852) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957927) (lf 900818891721736244) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 8043744286519220420662) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 828755799856988180) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 319495) (lf 3326245) (lf 765699903489130528) (lf 319495)) (node (lf 56628540203047) (lf 1035926877187244043) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325103) (lf 819754091852234780) (lf 12819325103) (lf 12819325103)) (node (lf 15101313184) (lf 8412697199984778100822) (lf 15101313184) (lf 15101313184))) (node (node (lf 7600842271574581133446) (lf 3211601) (lf 909828291207708714) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 1008911876090232839) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630151028807) (lf 1035951066443415580) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659657) (lf 7305631303900850290696) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174817457) (lf 1117015860944044043) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 9150422829054728552500) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 6493947545257412608012) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 53330676293663) (lf 105562444922908) (lf 53330676293663) (lf 53330676293663)) (node (lf 9076626847213796245654) (lf 1116992773347541046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577716415) (lf 828753600967917590) (lf 16577716415) (lf 16577716415))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 127553415872534) (lf 548875)) (node (lf 1008911880453030032) (lf 136347495137287) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1531963) (lf 1035937875659374664) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 8486484160886587736122) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3260721) (lf 7305676355290286866468) (lf 1138699)) (node (lf 12416508041) (lf 1008906381418037302) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 1053942375476805660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8634112179769926238370) (lf 9150593986731289870426) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1543675923) (lf 3277151) (lf 891820490707484740) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 1026930675263766600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 6863008545114027376684) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 101164197216264) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 85232590831888008332066826) (lf 102264783036474) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140480991253) (lf 98966247473180) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 8412697181293080428596) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 3293455) (lf 7453232287984164061210) (lf 1335443)) (node (lf 1351717) (lf 1008900883591462956) (lf 1351717) (lf 1351717)) (node (lf 855787295844221082) (lf 1026943870544150624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913148743045081579550) (lf 8043744292016778559552) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11610988677) (lf 3244351) (lf 828759099599880230) (lf 11610988677)) (node (lf 1044936279761125512) (lf 963872583899070522) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13624729795) (lf 1008911876090232860) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070777794724) (lf 9150621011627589025888) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1220629) (lf 3441003) (lf 130854232637528) (lf 1220629)) (node (lf 12819243183) (lf 1117010364392734806) (lf 12819243183) (lf 12819243183)) (node (lf 127556839325892) (lf 8412679162496524402732) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726061) (lf 909801897425715208) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888187405) (lf 125354527219812) (lf 18143888187405) (lf 18143888187405)) (node (lf 828761849185206420) (lf 900814493675225132) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134467) (lf 8043618185729653817398) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 76971720179724) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 7453376403172240179226) (lf 11074084997)) (node (lf 11611185285) (lf 963869285364187188) (lf 11611185285) (lf 11611185285)) (node (lf 96111964126363120197550110) (lf 819749693805658140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 8412679177889687191624) (lf 1843297) (lf 1843297))) (node (node (lf 1302673) (lf 3162439) (lf 891803991590617126) (lf 1302673)) (node (lf 129205167038635) (lf 1080966174210916410) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646789) (lf 1026938369496236060) (lf 1646789) (lf 1646789)) (node (lf 127008828350631) (lf 666607517547266056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10256777044238822162438) (lf 3473779) (lf 999907975236354118) (lf 10256777044238822162438)) (node (lf 11216124835161333678096) (lf 1026943867054456839) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15772377291) (lf 6863008549512073887796) (lf 15772377291) (lf 15772377291)) (node (lf 13503521126143666798638) (lf 7231790286609372577804) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805829787) (lf 98965106622492) (lf 10805829787) (lf 10805829787)) (node (lf 135802505339063) (lf 1026919681288339508) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 8855401025763917086774) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 127555698065428) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1368199) (lf 3260711) (lf 891813892027105312) (lf 1368199)) (node (lf 10847144912193109417990) (lf 1116991672695062580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7084410014100092207262) (lf 963869282075574300) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 9150566962934502342742) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3342673) (lf 891806190613872682) (lf 3288473613)) (node (lf 1351104630041640972) (lf 1026926277485690944) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 98531217785703672605851654) (lf 1035953265466703900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 7305649318299359805448) (lf 16712016103) (lf 16712016103))) (node (node (lf 101715631349911) (lf 100064618266635) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 1080989263955099748) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 8265006135112823734324) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 10625612834976808796176) (lf 119855827861532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12416639157) (lf 1026922979823222842) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 9150620988537844842550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16510599358) (lf 7305703369191469744150) (lf 16510599358) (lf 16510599358))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 6493974574551758274586) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 810742494416699403) (lf 2886000675) (lf 2886000675)) (node (lf 1414164371814563866) (lf 981902376712224854) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060489244874) (lf 8412724206189379584058) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 614411) (lf 3424565) (lf 792723700276658212) (lf 614411)) (node (lf 11879620745) (lf 1035927978913873974) (lf 11879620745) (lf 11879620745)) (node (lf 869298094524989600) (lf 900822184887795740) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 195719848542244) (lf 9150612001129799385178) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 5570256915) (lf 3514795) (lf 108863999836230) (lf 5570256915)) (node (lf 3288719403) (lf 1117002667811340360) (lf 3288719403) (lf 3288719403)) (node (lf 48933703852101) (lf 9150404810258172526636) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 7305766411889671651336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 120409073868947) (lf 109961364430920) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387137825643986964) (lf 109961363914780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716473473078771728) (lf 9150566944242804670516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987)))) (node (node (node (lf 872488965) (lf 3195157) (lf 7231889373497756303386) (lf 872488965)) (node (lf 55528894341157) (lf 1035922479140667403) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559227) (lf 1117015863091724384) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 8412697187890150195264) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385041) (lf 3375425) (lf 891813892429758502) (lf 385041)) (node (lf 58827831877675) (lf 981886982677020730) (lf 58827831877675) (lf 58827831877675)) (node (lf 15235375299) (lf 1080969471201902620) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 9150621013826612281444) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 99516071190675) (lf 3285391) (lf 891817185730150462) (lf 99516071190675)) (node (lf 16040452267) (lf 1008926172627337306) (lf 16040452267) (lf 16040452267)) (node (lf 127556839325832) (lf 8412697176895033917484) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941733) (lf 127552476348424) (lf 1941733) (lf 1941733))) (node (node (lf 10477894764999764770828) (lf 128653061865479) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638307680295) (lf 1026915283241828396) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161584277) (lf 9150422830154240180278) (lf 14161584277) (lf 14161584277)) (node (lf 2040055) (lf 6493947549655459119124) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221601413) (lf 3178785) (lf 7305649331493499338784) (lf 13221601413)) (node (lf 15369281669) (lf 981883680853491723) (lf 15369281669) (lf 15369281669)) (node (lf 106115691372719) (lf 963864884028997660) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 8486484168583169130568) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433739) (lf 3293511) (lf 127554489614374) (lf 1433739)) (node (lf 6862972516324592599178) (lf 1116994970222805003) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125907571875973) (lf 1117010363385823260) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 675614716802023432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 100615985504407) (lf 3375481) (lf 111056580640842) (lf 100615985504407)) (node (lf 132504104607919) (lf 1035951068658057312) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906463941) (lf 8412535051706494795828) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 666609716570521612) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579287) (lf 100064618266652) (lf 10671579287) (lf 10671579287)) (node (lf 105015642841255) (lf 900819991233364022) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 8486484158687564480566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708339384) (lf 127553281654804) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 1044939577892519968) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 837769590141796363) (lf 12282355879) (lf 12282355879)) (node (lf 175926223028256) (lf 1035926877187244060) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 9150593984532266614870) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3178841) (lf 101166881636400) (lf 5435957257)) (node (lf 97318390292621) (lf 1053947875249963072) (lf 97318390292621) (lf 97318390292621)) (node (lf 127007486189767) (lf 1053968763756265500) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016101) (lf 7305658325498614562824) (lf 16712016101) (lf 16712016101))) (node (node (lf 6789122479188201341064) (lf 123154362793995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 1117018061242564708) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 7896107282434980642868) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 7010483400919983849484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106113677910169) (lf 123151744991243) (lf 106113677910169) (lf 106113677910169)) (node (lf 12416639129) (lf 963875883574804544) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769431) (lf 8265006138411358617658) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 101165136805910) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 7453376400973216923670) (lf 90117)) (node (lf 123708011454617) (lf 126452897726492) (lf 123708011454617) (lf 123708011454617)) (node (lf 12416622745) (lf 1053947876122378304) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8043744288718243676218) (lf 1794139) (lf 1794139))) (node (node (lf 110511187370117) (lf 3391789) (lf 999887084515360800) (lf 110511187370117)) (node (lf 11879637157) (lf 963870381587218443) (lf 11879637157) (lf 11879637157)) (node (lf 106115691389105) (lf 864791188308672540) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 9150621006130030886998) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3440987) (lf 1044943977012838448) (lf 10805715085)) (node (lf 97318390243469) (lf 963880280480464968) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486430125394151096454) (lf 6715425585324827770924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 765686708812726280) (lf 16712016073) (lf 16712016073))) (node (node (lf 828750302635262088) (lf 94568200896523) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550856883) (lf 1080992560946429963) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 8043744285419708792884) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 7453223273088327909388) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1597573) (lf 3260685) (lf 6493992588950267789338) (lf 1597573)) (node (lf 15235063971) (lf 900814492534374444) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648939) (lf 1117010365533585494) (lf 103916399648939) (lf 103916399648939)) (node (lf 794715) (lf 8486529196882861523002) (lf 794715) (lf 794715))) (node (node (lf 1155085) (lf 3522871) (lf 891802891542118436) (lf 1155085)) (node (lf 12416589961) (lf 1080963973643681803) (lf 12416589961) (lf 12416589961)) (node (lf 5033746499) (lf 1035930175722176540) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 9150639022727563657306) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161191059) (lf 3539301) (lf 111063023157322) (lf 14161191059)) (node (lf 4228243499) (lf 1008923973604081750) (lf 4228243499) (lf 4228243499)) (node (lf 12101460469257547055112) (lf 8043645201829859950636) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1071986469458690218) (lf 8191237149027105013768) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 8043618172539877081226) (lf 119856969080922) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99517816152213) (lf 126454038577180) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 9150593965840568942644) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 101164465651724) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483134469) (lf 3227927) (lf 7305703371390492999706) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1116987274916986924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 1053968766843306086) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 8412724209487914467392) (lf 15101321375) (lf 15101321375))) (node (node (lf 385031) (lf 3547567) (lf 127555698212902) (lf 385031)) (node (lf 90068884532267570048622602) (lf 1026922976333217803) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1459205866317692932) (lf 1026930672914726940) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805726957799) (lf 9150666053121420951658) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12147957909) (lf 3441009) (lf 1044943978355015748) (lf 12147957909)) (node (lf 35737416622125) (lf 1035947770391609434) (lf 35737416622125) (lf 35737416622125)) (node (lf 12175328513094792527882) (lf 8412724198492798189612) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929871) (lf 5903624713299868942348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6375612447) (lf 131951597019248) (lf 6375612447) (lf 6375612447)) (node (lf 11437512784544503578646) (lf 819754098428919860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1605780) (lf 7896107283534492270646) (lf 1605780) (lf 1605780)) (node (lf 2023639) (lf 7010483405318030360596) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1105927) (lf 3178789) (lf 747685504979615776) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1026919677798285323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309487) (lf 1053936877918584860) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287299617) (lf 8855446071655795523656) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433759) (lf 3244363) (lf 855785095679164458) (lf 1433759)) (node (lf 1417261) (lf 981890280943468608) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1080983764853276700) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 7453178234893030866952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026202252887867526) (lf 3506553) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 1080987064931844192) (lf 132504104607917) (lf 132504104607917)) (node (lf 15839346828) (lf 8043618184630142189620) (lf 15839346828) (lf 15839346828)) (node (lf 16175194319) (lf 6051225687487578062860) (lf 16175194319) (lf 16175194319))) (node (node (lf 14966841503) (lf 102258473926667) (lf 14966841503) (lf 14966841503)) (node (lf 7010591510958326464662) (lf 1035927980054724662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 8486511180285328752694) (lf 135804653068487) (lf 135804653068487)) (node (lf 1933500) (lf 720658409657204758) (lf 1933500) (lf 1933500))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 82469278318614) (lf 155655)) (node (lf 1008911880453079192) (lf 128649974218763) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 136902151184537) (lf 981894680130830408) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107521051) (lf 9150548933142830039098) (lf 6107521051) (lf 6107521051))) (node (node (lf 13490069641) (lf 3178801) (lf 828753601907441700) (lf 13490069641)) (node (lf 12416589991) (lf 1008906378532012039) (lf 12416589991) (lf 12416589991)) (node (lf 106115557171361) (lf 1008906378532012060) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 8486511200076538052698) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 3178845) (lf 891817192172601406) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1008916276754251848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 8412526040109193527340) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 792708307113869320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 50031738740763) (lf 100065759780918) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 1117024658043895920) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 8634040095779488186420) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124957360) (lf 828753600296828940) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 1204363) (lf 3211535) (lf 6272640667264605274138) (lf 1204363)) (node (lf 12013887651) (lf 981879282806915083) (lf 12013887651) (lf 12013887651)) (node (lf 105015911211163) (lf 1053962169773539418) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7896107289032050409536) (lf 1826911) (lf 1826911))) (node (node (lf 9887652997286160605194) (lf 3473723) (lf 127554355396644) (lf 9887652997286160605194)) (node (lf 828759099600830600) (lf 864793392096739386) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13624713411) (lf 900825483422728220) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040484) (lf 8855464099248444571744) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12013756563) (lf 3457383) (lf 130854232637520) (lf 12013756563)) (node (lf 7449600047) (lf 1035945568885194763) (lf 7449600047) (lf 7449600047)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 891787498916200456) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944730714125) (lf 123155503964256) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996881045) (lf 810742501127651372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 8634112153373526245428) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 891789697402585100) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 101165405241370) (lf 4630814725)) (node (lf 125905692565667) (lf 837768490630152203) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356211759) (lf 1117021360649863274) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967038159) (lf 8855464081656258527296) (lf 14967038159) (lf 14967038159))) (node (node (lf 81605370723245044590002182) (lf 3227973) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 1053944576446644282) (lf 129204361732267) (lf 129204361732267)) (node (lf 1614019) (lf 1117002666804314140) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 630578720528236552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447049751) (lf 3359091) (lf 108857557385286) (lf 47832447049751)) (node (lf 62126769446929) (lf 1117012563415990362) (lf 62126769446929) (lf 62126769446929)) (node (lf 15772278987) (lf 8486529189186280128556) (lf 15772278987) (lf 15772278987)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 4228112407) (lf 94560953008139) (lf 4228112407) (lf 4228112407)) (node (lf 101717107957911) (lf 963869286505037876) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 8265105215404137693238) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 581639) (lf 3162407) (lf 7305703374689027883040) (lf 581639)) (node (lf 10846928735012479320070) (lf 1053941277911760948) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819325087) (lf 837768490630152220) (lf 12819325087) (lf 12819325087)) (node (lf 15101313184) (lf 8486484176279750525014) (lf 15101313184) (lf 15101313184))) (node (node (lf 1187857) (lf 3244369) (lf 101166478983210) (lf 1187857)) (node (lf 26941055082509) (lf 1008911878707740736) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 1053965465221333020) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 720650712538939400) (lf 15638257893) (lf 15638257893))) (node (node (lf 84122774184073) (lf 3416479) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 1035953265466703883) (lf 16174686353) (lf 16174686353)) (node (lf 5436465227) (lf 7379562419573154644020) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994799) (lf 828747003226963980) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 35736342732817) (lf 109960491499548) (lf 35736342732817) (lf 35736342732817)) (node (lf 9076653869361651826838) (lf 963872585039921210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 8486529194683838267446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16040845503) (lf 7305658333195195957270) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 1071939182068957206) (lf 286739)) (node (lf 1335331) (lf 136348502523932) (lf 1335331) (lf 1335331)) (node (lf 34638576050203) (lf 1053952274168889416) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8634058113476532584506) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 3309873) (lf 7453250307880231714852) (lf 106507)) (node (lf 15637880999) (lf 1026920779659116598) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118368) (lf 1080963973643681820) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 8486529214475047567450) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3318163) (lf 107764488208452) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 1035937874518523976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 7896026213243641315372) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 101164197281800) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 85232590957989897410068490) (lf 102264783069242) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1387137825643986964) (lf 100065759117340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62127843385361) (lf 8486484157588052852788) (lf 62127843385361) (lf 62127843385361)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 3326223) (lf 6494019610548032061466) (lf 1597587)) (node (lf 29140078338083) (lf 1008900880973791243) (lf 29140078338083) (lf 29140078338083)) (node (lf 855787295844155546) (lf 1035951069798908000) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195735) (lf 8265105220901695832128) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774698310208405636) (lf 3309887) (lf 7305703377987562766374) (lf 774698310208405636)) (node (lf 1044936280432230536) (lf 963872580610506763) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14161600707) (lf 1026926274868150300) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8855491120846208843872) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3457387) (lf 127558248497246) (lf 29139004465171)) (node (lf 16040468655) (lf 1008926169741606919) (lf 16040468655) (lf 16040468655)) (node (lf 110514207752328) (lf 8486466138791496826924) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177957) (lf 74772696924168) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214830101) (lf 125354526933003) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 963864888458526764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 8264979114614571089974) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 127552744783884) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221568645) (lf 3293467) (lf 891797393983979546) (lf 13221568645)) (node (lf 15369347237) (lf 963869282075574283) (lf 15369347237) (lf 15369347237)) (node (lf 11732412989545260630046) (lf 837764092583575580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338137) (lf 8634040106774604464200) (lf 6510338137) (lf 6510338137))) (node (node (lf 1433745) (lf 3211591) (lf 1044943976341749798) (lf 1433745)) (node (lf 129204361715875) (lf 1080966172666970123) (lf 129204361715875) (lf 129204361715875)) (node (lf 15369576645) (lf 1035945568885194780) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941383) (lf 828744803935240200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044239291965446) (lf 3506547) (lf 127556637098054) (lf 10256777044239291965446)) (node (lf 132503030849709) (lf 1026943869403299936) (lf 132503030849709) (lf 132503030849709)) (node (lf 129207314800843) (lf 7896026217641687826484) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143398363182) (lf 7305577262904345001996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805829783) (lf 98959536390155) (lf 10805829783) (lf 10805829783)) (node (lf 101717107859607) (lf 1035926880543096884) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9150548930943806783542) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161176) (lf 891794095449096212) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1630343) (lf 3309863) (lf 101165807894560) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1116991671687872523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 981883680853491740) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 8412724221582542372950) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3277139) (lf 1044946175633473578) (lf 5435957261)) (node (lf 1351106279510409228) (lf 1035933476472012864) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 98531217821735768226848774) (lf 1053967664244621340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 738665111048454152) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462601) (lf 105562176487435) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 1080989262411497483) (lf 3691421747) (lf 3691421747)) (node (lf 5302214727) (lf 8412580087702768582708) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 693631314334793740) (lf 16040911023) (lf 16040911023))) (node (node (lf 10625756950164884652048) (lf 119852807454731) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 101717107974297) (lf 1035930179077980218) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 9150639002936354357302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 15973728446) (lf 855785094336987158) (lf 15973728446) (lf 15973728446))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 7010483408616565243930) (lf 1106053)) (node (lf 3422871587) (lf 819749693805658123) (lf 3422871587) (lf 3422871587)) (node (lf 1414162721943142426) (lf 1008923974476496982) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489244826) (lf 8486511182484352008250) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 3473717) (lf 1044931881579446308) (lf 1155211)) (node (lf 15637815461) (lf 1053942377423388726) (lf 15637815461) (lf 15637815461)) (node (lf 1597507) (lf 963872580610506780) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 8634112174264247173210) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 108863999901766) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 981902375571374166) (lf 3288719399) (lf 3288719399)) (node (lf 44535120437257) (lf 8043618180232095678508) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 855758701897170952) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 837756402512576650) (lf 109961364463688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 169328347742228) (lf 117657945423900) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298454544) (lf 8412724202890844700724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 7305703363693911605260) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 7305676349792728727578) (lf 1409359877)) (node (lf 55528357404677) (lf 1053936877918584843) (lf 55528357404677) (lf 55528357404677)) (node (lf 12685107381) (lf 1035953268822163556) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 8486484164185122619456) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647185) (lf 3408193) (lf 909828290939273254) (lf 647185)) (node (lf 58827831894059) (lf 1008908577555300359) (lf 58827831894059) (lf 58827831894059)) (node (lf 8338874188302428700867) (lf 1116998268757737500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 8855491123045232099428) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268876947) (lf 3309935) (lf 104459510874174) (lf 10268876947)) (node (lf 12819226791) (lf 1026940568519524359) (lf 12819226791) (lf 12819226791)) (node (lf 127556839309448) (lf 8486484153190006341676) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676909) (lf 1071931485487562760) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302559) (lf 128653062103146) (lf 1302559) (lf 1302559)) (node (lf 30239992635415) (lf 1035922482496585772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1720516) (lf 7896071254737473241142) (lf 1720516) (lf 1720516)) (node (lf 16712130791) (lf 7010456383720266088468) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074183301) (lf 3211553) (lf 738678305724858400) (lf 11074183301)) (node (lf 99517413499013) (lf 981883684142137396) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691372703) (lf 981879282806915100) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 8855419050058031251528) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 3342663) (lf 828759099868315690) (lf 1695883)) (node (lf 8633859947400709554314) (lf 1116994971498381370) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1876165) (lf 1008926169741606940) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266394310) (lf 8191029983444245594120) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118209782161559) (lf 3408249) (lf 122052099637328) (lf 118209782161559)) (node (lf 12953460909) (lf 1035951066443415563) (lf 12953460909) (lf 12953460909)) (node (lf 13624713357) (lf 8486322028001467220020) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090831) (lf 8191020978444014092300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12819095707) (lf 100059182235659) (lf 12819095707) (lf 12819095707)) (node (lf 105015642841239) (lf 963870386016665654) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 8634058111277509328950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712122552) (lf 6272586621870053474326) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 9740205138888510980100) (lf 3244331) (lf 891800692518862880) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 864791193073483830) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047604256) (lf 1053941275965161500) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459523) (lf 8486529212276024311894) (lf 7181459523) (lf 7181459523))) (node (node (lf 3288604689) (lf 3227993) (lf 127555698294832) (lf 3288604689)) (node (lf 103915460059301) (lf 1080969472745799744) (lf 103915460059301) (lf 103915460059301)) (node (lf 127008023060679) (lf 1117019159478976540) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 747672310303211528) (lf 15638241481) (lf 15638241481))) (node (node (lf 720660063086346376) (lf 131950455947275) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 1053968763756265483) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 8043681235024925491252) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713616) (lf 7305631306099873546252) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 123705863954585) (lf 123154631229468) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711622839) (lf 981890282084319296) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 8486367067296275890234) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 891795194960723990) (lf 155653)) (node (lf 123708011454609) (lf 126450682527755) (lf 123708011454609) (lf 123708011454609)) (node (lf 16711622837) (lf 1080969473886650432) (lf 16711622837) (lf 16711622837)) (node (lf 6376087627) (lf 8265105217603160948794) (lf 6376087627) (lf 6376087627))) (node (node (lf 13490004101) (lf 3440941) (lf 127554086895648) (lf 13490004101)) (node (lf 12416508069) (lf 981884783385329718) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389089) (lf 900819985864507420) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 8855491115348650704982) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3473755) (lf 96762929479728) (lf 11879456909)) (node (lf 103915728511117) (lf 963880280748900424) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 7084360466799689891884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 765686709349597192) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1269787) (lf 94568201674796) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 1080992562758418538) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 8265105214304626065460) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990184) (lf 738667310608580620) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1204359) (lf 3293453) (lf 828752501724708890) (lf 1204359)) (node (lf 11476983971) (lf 900814488306286603) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 1008926173499752538) (lf 103916399583387) (lf 103916399583387)) (node (lf 745501) (lf 8855464078357723643962) (lf 745501) (lf 745501))) (node (node (lf 80999653353768227677749252) (lf 3359035) (lf 891802892078989348) (lf 80999653353768227677749252)) (node (lf 15637881009) (lf 1080963975456096310) (lf 15637881009) (lf 15637881009)) (node (lf 6644359235) (lf 1053944574500093980) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132901) (lf 9150666044325327929434) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403111059) (lf 3359079) (lf 12348751952) (lf 10403111059)) (node (lf 7449468971) (lf 1026938371845161046) (lf 7449468971) (lf 7449468971)) (node (lf 12101460473106039095304) (lf 8486367059599694495788) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1071986469458493610) (lf 1044942874816839688) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143888236565) (lf 119856968712203) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447589) (lf 128653061865500) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470404365078690807826) (lf 8486529193584326639668) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1859763) (lf 101164465717260) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 7453277323980437848090) (lf 4630618117)) (node (lf 11611185315) (lf 819754097288069172) (lf 11611185315) (lf 11611185315)) (node (lf 864795044787683500) (lf 1080990364607578214) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14967070935) (lf 8486511185782886891584) (lf 14967070935) (lf 14967070935))) (node (node (lf 385055) (lf 3457347) (lf 1071957877524906022) (lf 385055)) (node (lf 90068884532267569981440010) (lf 1026922978950807610) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 11953940559313576148996) (lf 1035937872303685660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 5460866824533992112136) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12147925125) (lf 3457393) (lf 107758045757508) (lf 12147925125)) (node (lf 62126769446959) (lf 1053962166686400523) (lf 62126769446959) (lf 62126769446959)) (node (lf 12175328519692063694858) (lf 8486511174787770613804) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080595991) (lf 136349643497592) (lf 2080595991) (lf 2080595991)) (node (lf 11437512780695877238806) (lf 837768496938434612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 8043681236124437119030) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 720657310145576980) (lf 2023607) (lf 2023607)))) (node (node (node (lf 73735) (lf 3195173) (lf 1044926383752790048) (lf 73735)) (node (lf 1368103) (lf 1026919680415924276) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 1080958476085461020) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738332016672) (lf 9150593976835685220424) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695903) (lf 3342667) (lf 882806693443436586) (lf 1695903)) (node (lf 26941055131685) (lf 981890277923356683) (lf 26941055131685) (lf 26941055131685)) (node (lf 47833655337027) (lf 1117012562409111580) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 693629114774667272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026205551489900678) (lf 3539321) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 1117015860944044039) (lf 132503030833297) (lf 132503030833297)) (node (lf 129755929673868) (lf 8264979113515059462196) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194287) (lf 6125012663782550487052) (lf 16175194287) (lf 16175194287))) (node (node (lf 1318945) (lf 102263909990428) (lf 1318945) (lf 1318945)) (node (lf 9076653869361651925158) (lf 1053942378564239414) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8634085132875273601078) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577847519) (lf 1044923084546768918) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 999881586957221910) (lf 155659)) (node (lf 1008911880453079184) (lf 128652189450268) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16711622809) (lf 1008916277895102536) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 8265123232001670463546) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13490135177) (lf 3211569) (lf 7305658340891777351716) (lf 13490135177)) (node (lf 11879637129) (lf 1008906381149601846) (lf 11879637129) (lf 11879637129)) (node (lf 106115557105825) (lf 1026920777309929500) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442819) (lf 8634085152666482901082) (lf 15772442819) (lf 15772442819))) (node (node (lf 792721505079361672) (lf 3162463) (lf 104465953390654) (lf 792721505079361672)) (node (lf 8707709976289488486564) (lf 1008916274136809483) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 8486313016404165951532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 882806691161735176) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 50031738707987) (lf 100065759117323) (lf 50031738707987) (lf 50031738707987)) (node (lf 6863008549520194945170) (lf 1117024658312331376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 9150548929844295155764) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506990739632) (lf 7305658327697637818380) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1335435) (lf 3244303) (lf 828753601236353050) (lf 1335435)) (node (lf 15235113123) (lf 981879286095626284) (lf 15235113123) (lf 15235113123)) (node (lf 102816351084699) (lf 1080983767537811546) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 8043681241621995257920) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9731940485) (lf 3506491) (lf 828755801064947750) (lf 9731940485)) (node (lf 1044936280432230564) (lf 900822189115768890) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14161584323) (lf 963875879145439260) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 9150612004428334268512) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14161240211) (lf 3359083) (lf 122058139484248) (lf 14161240211)) (node (lf 11879702699) (lf 1035945571368353878) (lf 11879702699) (lf 11879702699)) (node (lf 128106595147913) (lf 8043744281021662281772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726117) (lf 8191246156226359771144) (lf 15906726117) (lf 15906726117))) (node (node (lf 1946378261) (lf 123155503644683) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 819749700382408748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728659) (lf 8855473082258443518004) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 891789697939456012) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9463472261) (lf 3195163) (lf 127555698114586) (lf 9463472261)) (node (lf 125906229436579) (lf 864790093561856052) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356211743) (lf 1117024659184746608) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038111) (lf 8634112159970596012096) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187979) (lf 3260741) (lf 7453376409769309945894) (lf 1187979)) (node (lf 102815948431523) (lf 1053944574500093963) (lf 102815948431523) (lf 102815948431523)) (node (lf 15369543875) (lf 981902372551442460) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 7305577260705321746440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256632915856606773254) (lf 3391859) (lf 999907975236288582) (lf 10256632915856606773254)) (node (lf 11215908654132681342992) (lf 1117012562409111563) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698504387) (lf 8855464070661142249516) (lf 14698504387) (lf 14698504387)) (node (lf 13503521126143666995246) (lf 828743704692031500) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6375596055) (lf 94567328481308) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091751) (lf 981883685014552628) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8412679167994082541622) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1044931880505704468) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122439) (lf 3211559) (lf 792721501253402656) (lf 1122439)) (node (lf 10847144907794593103878) (lf 1080962875676033076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 864790088797028380) (lf 12819292335) (lf 12819292335)) (node (lf 15101313184) (lf 8634058128869695373398) (lf 15101313184) (lf 15101313184))) (node (node (lf 1140957193) (lf 3260753) (lf 127555698245674) (lf 1140957193)) (node (lf 1351106279510458404) (lf 1008911876090232843) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 56630687948871) (lf 1080987063388209180) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 720650713075810312) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607889) (lf 1035953267949748324) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436465223) (lf 7896071253637961613364) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 7010456379322219577356) (lf 16040943823) (lf 16040943823))) (node (node (lf 53330676293661) (lf 117656804573212) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076653868811560468630) (lf 981886983549435962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 8634103147273783115830) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16510730462) (lf 8191102048734865047574) (lf 16510730462) (lf 16510730462))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 6051252716781923729434) (lf 548883)) (node (lf 2617548835) (lf 136347495137291) (lf 2617548835) (lf 2617548835)) (node (lf 1414164371814629418) (lf 1080973871933161544) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 8855419042361449857082) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 221195) (lf 3375413) (lf 765702102512386084) (lf 221195)) (node (lf 15637733513) (lf 1026920777309929483) (lf 15637733513) (lf 15637733513)) (node (lf 869299194305052832) (lf 1116992771199516700) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 55531981545509) (lf 8634103167064992415834) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5570207763) (lf 3342687) (lf 107764488273988) (lf 5570207763)) (node (lf 8707709976289488437388) (lf 1053952273028038728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 8043600165833586163756) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245323) (lf 127555697967112) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 120407194820755) (lf 105563317338119) (lf 120407194820755) (lf 120407194820755)) (node (lf 169328347856932) (lf 102264782405660) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502259728) (lf 8634058110177997701172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 765688908372852748) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 3358995) (lf 828755800259641370) (lf 1597603)) (node (lf 55528357404707) (lf 1008900883859898412) (lf 55528357404707) (lf 55528357404707)) (node (lf 846779546229620890) (lf 1053965468308422752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 8412679173491640680512) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 139275) (lf 3326271) (lf 855785095410728998) (lf 139275)) (node (lf 1044936280432214152) (lf 981886979388424199) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15235342531) (lf 1035933474257109020) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 9150639026026098540640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1243008891726479364) (lf 3539307) (lf 130857454469230) (lf 1243008891726479364)) (node (lf 11745452199) (lf 1008926172358901850) (lf 11745452199) (lf 11745452199)) (node (lf 1044945627757707400) (lf 9150548925446248644652) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974509) (lf 127552476282888) (lf 1974509) (lf 1974509))) (node (node (lf 2214830093) (lf 125354527252580) (lf 2214830093) (lf 2214830093)) (node (lf 846777897163456660) (lf 981879286968041516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698569923) (lf 8412553067204515938358) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000375941) (lf 3326235) (lf 1044943975536443418) (lf 10000375941)) (node (lf 12148056197) (lf 981883680853491719) (lf 12148056197) (lf 12148056197)) (node (lf 106115691405495) (lf 864785690750451740) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338081) (lf 8265123239698251857992) (lf 6510338081) (lf 6510338081))) (node (node (lf 1695889) (lf 3227975) (lf 91265371340838) (lf 1695889)) (node (lf 129205167055019) (lf 1080966174479351866) (lf 129205167055019) (lf 129205167055019)) (node (lf 15369576645) (lf 1053959967663112220) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941351) (lf 7305586267904576503816) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279781031942) (lf 3539315) (lf 1071965570348023878) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 1026943867054456843) (lf 12953460911) (lf 12953460911)) (node (lf 129207314768067) (lf 8043600170231632674868) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 7453151215494289850380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12819112095) (lf 98965375057948) (lf 12819112095) (lf 12819112095)) (node (lf 135802102669479) (lf 1080962876816883764) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 8265123229802647207990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924184) (lf 891794095985967124) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1122313) (lf 3326247) (lf 127555698163744) (lf 1122313)) (node (lf 12282290339) (lf 1116991672963498036) (lf 12282290339) (lf 12282290339)) (node (lf 35738356162593) (lf 1008905279020367900) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8486511197877514797142) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731785) (lf 3359063) (lf 127554758049834) (lf 2214731785)) (node (lf 97318390292645) (lf 1035933474257109003) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 1080989262411497500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388489) (lf 738665111585325064) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520954912905) (lf 109960223064075) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 1080989264223535204) (lf 3959857203) (lf 3959857203)) (node (lf 6375989323) (lf 8486367063997741006900) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 8781343810401557757964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87046201075363972919820304) (lf 119856096296988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953526455) (lf 1053944577587494970) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7896071256936496496698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255903944894) (lf 891813891356016662) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 7305631313796454940698) (lf 1138821)) (node (lf 11208532131) (lf 837764097751072812) (lf 11208532131) (lf 11208532131)) (node (lf 11584834533905444192282) (lf 1026938372986011734) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060489179290) (lf 8634085135074296856634) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 3522869) (lf 101166076330020) (lf 1269899)) (node (lf 12416491657) (lf 1053942375476805643) (lf 12416491657) (lf 12416491657)) (node (lf 4765294659) (lf 981886979388424220) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 8855473103149164445786) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10134659219) (lf 3391845) (lf 999907981276201030) (lf 10134659219)) (node (lf 4228259887) (lf 981902375839809622) (lf 4228259887) (lf 4228259887)) (node (lf 48933166948361) (lf 8264979109117012951084) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 7305793433487435923464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 981871590588432522) (lf 117657945825366) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916265447603) (lf 119856968712220) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 8486511179185817124916) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 792710506137124876) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 7453250302382673575962) (lf 2483101701)) (node (lf 55528894275589) (lf 1080958476085461003) (lf 55528894275589) (lf 55528894275589)) (node (lf 12685107373) (lf 1053967667331678308) (lf 12685107373) (lf 12685107373)) (node (lf 15101321431) (lf 8634058116775067467840) (lf 15101321431) (lf 15101321431))) (node (node (lf 253963) (lf 3440961) (lf 101166210482214) (lf 253963)) (node (lf 58827831861283) (lf 1008908580172857402) (lf 58827831861283) (lf 58827831861283)) (node (lf 1613893) (lf 963880277192015900) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 9150639028225121796196) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 12147925139) (lf 3342703) (lf 127556100227134) (lf 12147925139)) (node (lf 16040452263) (lf 1026940568519524363) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 8634058105779951190060) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 1071984263790706696) (lf 1941677) (lf 1941677))) (node (node (lf 2214846491) (lf 128653061865483) (lf 2214846491) (lf 2214846491)) (node (lf 34638307581975) (lf 1053936881006100524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1720468) (lf 8043645207327418089526) (lf 1720468) (lf 1720468)) (node (lf 16712130775) (lf 7453178241490100633620) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221666949) (lf 3244321) (lf 828753601639006240) (lf 13221666949)) (node (lf 125906229502117) (lf 1008905281637974068) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 1008900880973791260) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 9150566955237920948296) (lf 6510288977) (lf 6510288977))) (node (node (lf 1302663) (lf 3457353) (lf 7305703380186586021930) (lf 1302663)) (node (lf 8633913991695816810634) (lf 900825483422728199) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1613957) (lf 1026940568519524380) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266394278) (lf 6125012661583527231496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118209782145171) (lf 3424633) (lf 15569977424) (lf 118209782145171)) (node (lf 11879686289) (lf 1053965467167572064) (lf 11879686289) (lf 11879686289)) (node (lf 15906414733) (lf 9150404814656219037748) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 1044916486805815308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579355) (lf 100064886702108) (lf 14966579355) (lf 14966579355)) (node (lf 105015642742935) (lf 981884784526180406) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 8855419040162426601526) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339384) (lf 7305604289999667413014) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1188989885118226438) (lf 3260715) (lf 891800693055733792) (lf 1188989885118226438)) (node (lf 127005875298467) (lf 900819990092513334) (lf 127005875298467) (lf 127005875298467)) (node (lf 175926222913568) (lf 1080962874132037660) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459491) (lf 8855464093750886432854) (lf 7181459491) (lf 7181459491))) (node (node (lf 5436088337) (lf 3277145) (lf 7305766433879904206896) (lf 5436088337)) (node (lf 95119232770189) (lf 1080969473014235200) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211393151171) (lf 1080992560946429980) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803273) (lf 747672310840082440) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 828750302635278484) (lf 10201653276) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 1080990361923141643) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 8265042163909842763828) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713584) (lf 720652912099065868) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 123708011454623) (lf 125351036682247) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614297241) (lf 1008911879848591424) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769417) (lf 8855301948771138011194) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 127555698081814) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 891795195497594902) (lf 286725)) (node (lf 864779649745617040) (lf 126453166161948) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953526425) (lf 1116998270905679936) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 8412679170193105797178) (lf 6376087579) (lf 6376087579))) (node (node (lf 10268844169) (lf 3457325) (lf 127554086961184) (lf 10268844169)) (node (lf 11208532105) (lf 981884780365135883) (lf 11208532105) (lf 11208532105)) (node (lf 106115691323553) (lf 963870381587218460) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 9150666042126304673878) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715081) (lf 3490139) (lf 127555160637488) (lf 10805715081)) (node (lf 130304007577741) (lf 981894679258415176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489772093574) (lf 8043591158634331406380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227))) (node (node (lf 50029725442067) (lf 98966248153140) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282388627) (lf 1117021358502264843) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 8412679166894570913844) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587504) (lf 1044925282898968588) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1335431) (lf 3326221) (lf 7305649328194964455450) (lf 1335431)) (node (lf 12013854883) (lf 963864887317676076) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 1026940572009267290) (lf 105015911276715) (lf 105015911276715)) (node (lf 794653) (lf 9150611983537613340730) (lf 794653) (lf 794653))) (node (node (lf 9887580933094851559428) (lf 3391803) (lf 90165859713060) (lf 9887580933094851559428)) (node (lf 15637815433) (lf 1116992772206690358) (lf 15637815433) (lf 15637815433)) (node (lf 97322144410151951708749891) (lf 1080966172666970140) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013723795) (lf 3408231) (lf 122058139484240) (lf 12013723795)) (node (lf 4228243495) (lf 1026938369496236043) (lf 4228243495) (lf 4228243495)) (node (lf 12101460473106039078920) (lf 8633941012189639344172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1062978719843958954) (lf 7453376393276635529224) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143888236557) (lf 119856969113690) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916265447573) (lf 131951596797980) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761491) (lf 8634103146174271488052) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 127555697999884) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 1044931880908357658) (lf 2483200005)) (node (lf 12148056227) (lf 819754091852234763) (lf 12148056227) (lf 12148056227)) (node (lf 1564735) (lf 1117019161626607718) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 9150593972437638709312) (lf 14967070927) (lf 14967070927))) (node (node (lf 647199) (lf 3178821) (lf 7305766428382346068006) (lf 647199)) (node (lf 96218878664867) (lf 1035930177937129530) (lf 96218878664867) (lf 96218878664867)) (node (lf 13490495683) (lf 1053952271081603100) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 7305541231908302716936) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 3482023) (lf 127556502814788) (lf 810731505810817156)) (node (lf 35737416605713) (lf 1080983764853276683) (lf 35737416605713) (lf 35737416605713)) (node (lf 99740291233317385788735498) (lf 8634085127377715462188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 4228112411) (lf 94560953008135) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091763) (lf 864790094702706740) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587207) (lf 8265042165009354391606) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 188423) (lf 3227941) (lf 7305676353091263610912) (lf 188423)) (node (lf 56628540137507) (lf 1035926879402246196) (lf 56628540137507) (lf 56628540137507)) (node (lf 12819325111) (lf 1116987273641295900) (lf 12819325111) (lf 12819325111)) (node (lf 1843422) (lf 8265123247394833252438) (lf 1843422) (lf 1843422))) (node (node (lf 1695919) (lf 3178833) (lf 891813892698193962) (lf 1695919)) (node (lf 26941055131661) (lf 981890281211904064) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834058006599) (lf 1026943867054456860) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404901) (lf 693629115311538184) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460881) (lf 1117015861950873696) (lf 12953460881) (lf 12953460881)) (node (lf 15839297676) (lf 8412553066105004310580) (lf 15839297676) (lf 15839297676)) (node (lf 16040943847) (lf 6272586616372495335436) (lf 16040943847) (lf 16040943847))) (node (node (lf 35736342749213) (lf 105557411463179) (lf 35736342749213) (lf 35736342749213)) (node (lf 9076653869361651925142) (lf 1080963976328511542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 8855446061760190873654) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577847487) (lf 7305649325995941199894) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 999881586957287446) (lf 286731)) (node (lf 8265006124671624741008) (lf 131950724382748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405433594008) (lf 1026930676404617288) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12765570287405265141786) (lf 8412697184591615311930) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 828755800930730020) (lf 7379382255801213173892)) (node (lf 15637815463) (lf 1008906378532012043) (lf 15637815463) (lf 15637815463)) (node (lf 106115288670369) (lf 1035927976698888220) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 8855446081551400173658) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 3211615) (lf 127556101013566) (lf 1204243)) (node (lf 8707655931444491223180) (lf 1008916277022687304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 9150395803058917769260) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 891813890416492552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 85231410240267290920763402) (lf 100065759813686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 94568200896540) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8265123228703135580212) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3260687) (lf 7305658335394219212826) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1008900880973791239) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295844221098) (lf 1117012564556841050) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393488019486) (lf 8265042170506912530496) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 11611021453) (lf 3522875) (lf 7453250308979743342630) (lf 11611021453)) (node (lf 1044931881714614408) (lf 963872580610506759) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15235326147) (lf 981890277923356700) (lf 15235326147) (lf 15235326147)) (node (lf 1062975421309026468) (lf 8634112177562782056544) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 15570763864) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 1053959967663112203) (lf 11879702695) (lf 11879702695)) (node (lf 128106595131529) (lf 8265105209906579554348) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941739) (lf 1044943974328483848) (lf 1941739) (lf 1941739))) (node (node (lf 1946378253) (lf 123155503997024) (lf 1946378253) (lf 1946378253)) (node (lf 846777897163571348) (lf 864785696656195628) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698602707) (lf 9150639001836842729524) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1044943974596919308) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000343173) (lf 3244315) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 12148121765) (lf 900818890580885556) (lf 12148121765) (lf 12148121765)) (node (lf 34638576148527) (lf 810742494416699420) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 8265105225299742343240) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187975) (lf 3342661) (lf 891803991053746214) (lf 1187975)) (node (lf 129204227498147) (lf 1053944576715079738) (lf 129204227498147) (lf 129204227498147)) (node (lf 15369543875) (lf 1008923970718318620) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 666607517010395144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777031044682629126) (lf 3424627) (lf 127556637032518) (lf 10256777031044682629126)) (node (lf 11216124826914795126800) (lf 1117012563684425818) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15772246211) (lf 9150638997438796218412) (lf 15772246211) (lf 15772246211)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6375858207) (lf 98959536390151) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091735) (lf 1008905282778824756) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 8486466144289054965814) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 101165002588180) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1237127) (lf 3227943) (lf 1044931881311010848) (lf 1237127)) (node (lf 10847144912192639614982) (lf 1080962874132037643) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292319) (lf 900818886352863260) (lf 12819292319) (lf 12819292319)) (node (lf 1843360) (lf 8855419057754612645974) (lf 1843360) (lf 1843360))) (node (node (lf 2214731789) (lf 3293521) (lf 891806190077001770) (lf 2214731789)) (node (lf 1351106279510458380) (lf 1026926277217255488) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 98530627489893313900199942) (lf 1117015860944044060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 8191075019440519381000) (lf 16175145191) (lf 16175145191))) (node (node (lf 88520954929289) (lf 10201653259) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 1053967664244621323) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376005711) (lf 8043645206227906461748) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 7305604284502109274124) (lf 16040943791) (lf 16040943791))) (node (node (lf 53330676293649) (lf 117657073008668) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288719541) (lf 1008908581313708090) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 8855464076158700388406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510730430) (lf 7453250300183650320406) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 6272613645666841002010) (lf 548899)) (node (lf 2885984291) (lf 136348770959388) (lf 2885984291) (lf 2885984291)) (node (lf 1414164371814629402) (lf 1117002668952191048) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 9150566947541339553850) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3391797) (lf 1044928583044513828) (lf 352267)) (node (lf 12416589989) (lf 1026920779927552054) (lf 12416589989) (lf 12416589989)) (node (lf 869299194036617376) (lf 864793387331960860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848542276) (lf 8855464095949909688410) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1812127763) (lf 3490145) (lf 127556503666756) (lf 1812127763)) (node (lf 1433647) (lf 1080973870792310856) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 8264961094718503436332) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245291) (lf 1071957875511640072) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 120409073901723) (lf 105563317919808) (lf 120409073901723) (lf 120409073901723)) (node (lf 169328347856916) (lf 105563317338140) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396716465226540187664) (lf 8855419039062914973748) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 1044928581433901068) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7010528444612839030810) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 1026915279751708683) (lf 55528894275619) (lf 55528894275619)) (node (lf 855786745484361882) (lf 1080987066072694880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 8265123235300205346880) (lf 15101321435) (lf 15101321435))) (node (node (lf 253969) (lf 3350935) (lf 882806693175001126) (lf 253969)) (node (lf 1400875) (lf 981886979388424203) (lf 1400875) (lf 1400875)) (node (lf 14161633475) (lf 1053947873035026460) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 9150666047623862812768) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1243022085866012676) (lf 3260783) (lf 891817185193279550) (lf 1243022085866012676)) (node (lf 12819226795) (lf 1008926169741606923) (lf 12819226795) (lf 12819226795)) (node (lf 1044945627757707400) (lf 8265123224305089069100) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177901) (lf 999873890375893000) (lf 16175177901) (lf 16175177901))) (node (node (lf 1946329101) (lf 126454038847590) (lf 1946329101) (lf 1946329101)) (node (lf 1499191) (lf 1008900884732313644) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 8633913996089433210934) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6272586620770541846548) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 127553684307994) (lf 11074117765)) (node (lf 15369412773) (lf 981883683873701940) (lf 15369412773) (lf 15369412773)) (node (lf 12953575611) (lf 900814488306286620) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018385) (lf 8412697192288196706376) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1302667) (lf 3260743) (lf 999890383050309670) (lf 1302667)) (node (lf 129205167022243) (lf 1116994971229945914) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490495621) (lf 1080981565829988380) (lf 13490495621) (lf 13490495621)) (node (lf 131407143297191) (lf 675614716265152520) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615582834835) (lf 3252619) (lf 1071984267951456326) (lf 100615582834835)) (node (lf 16174686383) (lf 1026943869671735392) (lf 16174686383) (lf 16174686383)) (node (lf 8634058124478159274122) (lf 8264961099116549947444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090855) (lf 666609716033650700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14966595743) (lf 100059182235655) (lf 14966595743) (lf 14966595743)) (node (lf 135802102669463) (lf 837769596450062390) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 8412697182392592056374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712122600) (lf 81369766690836) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 1188959098322862084) (lf 3162411) (lf 7305766425083811184672) (lf 1188959098322862084)) (node (lf 15503515811) (lf 837769595309211702) (lf 15503515811) (lf 15503515811)) (node (lf 175926223028272) (lf 1026919677798285340) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806339) (lf 8634085150467459645526) (lf 6778806339) (lf 6778806339))) (node (node (lf 3288473609) (lf 3490135) (lf 101166881570864) (lf 3288473609)) (node (lf 103915728511147) (lf 1053947874981527616) (lf 103915728511147) (lf 103915728511147)) (node (lf 127007083520195) (lf 1117018059967332380) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145189) (lf 828753600028393480) (lf 16175145189) (lf 16175145189))) (node (node (lf 101715631349909) (lf 117656804573195) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 1117018059967332363) (lf 3557187603) (lf 3557187603)) (node (lf 7449731147) (lf 8855301945472603127860) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 10625756967207516225552) (lf 123154362794012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115288719513) (lf 1116994972370796602) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 8043645209526441345082) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 101165136740374) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 720660608680460314) (lf 1204357)) (node (lf 11476967587) (lf 837764092583575563) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 1053959970750283862) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410617757850) (lf 8855446063959214129210) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 3359031) (lf 127555698196516) (lf 1400971)) (node (lf 15637880997) (lf 1053942377691824182) (lf 15637880997) (lf 15637880997)) (node (lf 5033730115) (lf 1008908577555300380) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 9150621008329054142554) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10403094675) (lf 3424613) (lf 127556637884486) (lf 10403094675)) (node (lf 7449485359) (lf 1008923973335646294) (lf 7449485359) (lf 7449485359)) (node (lf 48933703852041) (lf 8633913990591875072044) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 882780299124572168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 981886983952621706) (lf 117657945858134) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 101716973740197) (lf 123155503644700) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 8634085131775761973300) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1044931879968833548) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 765696604417376282) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1080958477897957420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 1080989265095950436) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 8855419045659984740416) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 385035) (lf 3473729) (lf 101166210547750) (lf 385035)) (node (lf 90067113590792198824411146) (lf 1008908580441292858) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55530236715075) (lf 981894675969933340) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777123) (lf 9150639029324633423974) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516071190661) (lf 3375473) (lf 891820483728162884) (lf 99516071190661)) (node (lf 16040583343) (lf 1026940571136852058) (lf 16040583343) (lf 16040583343)) (node (lf 58829174300739) (lf 8855419034664868462636) (lf 58829174300739) (lf 58829174300739)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 2214846487) (lf 128653062135914) (lf 2214846487) (lf 2214846487)) (node (lf 65424633159703) (lf 1080958478770372652) (lf 65424633159703) (lf 65424633159703)) (node (lf 14094467220) (lf 8412580088802280210486) (lf 14094467220) (lf 14094467220)) (node (lf 16712130743) (lf 693635712381304852) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221798021) (lf 3277089) (lf 7305658338692754096160) (lf 13221798021)) (node (lf 125905692565637) (lf 1008905281906409524) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 1026915279751708700) (lf 12953575599) (lf 12953575599)) (node (lf 6510288929) (lf 8412724213885960978504) (lf 6510288929) (lf 6510288929))) (node (node (lf 1433735) (lf 3162443) (lf 792726998811541546) (lf 1433735)) (node (lf 8633913990596238000266) (lf 900825487650652224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15369543813) (lf 1035947767908483100) (lf 15369543813) (lf 15369543813)) (node (lf 8781695141208057757862) (lf 6272586614173472079880) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 130849266401360) (lf 6715326495144419672198)) (node (lf 16174686381) (lf 1053965465221333003) (lf 16174686381) (lf 16174686381)) (node (lf 15839346884) (lf 7084387492795500675124) (lf 15839346884) (lf 15839346884)) (node (lf 16175194343) (lf 8781316788803793485836) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095703) (lf 102258473926663) (lf 12819095703) (lf 12819095703)) (node (lf 135802505322647) (lf 1008906382290452534) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 9150566945342316298294) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712007864) (lf 7453178242589612261398) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 9731907717) (lf 3309867) (lf 1044943975939096608) (lf 9731907717)) (node (lf 127005875364007) (lf 900819985864507403) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691421881) (lf 1116991671687872540) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 9150611998930776129622) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3342681) (lf 891809488611885104) (lf 5436219409)) (node (lf 103915460059277) (lf 1116998268757737479) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023044291) (lf 1117021358502264860) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081641) (lf 1044926382142177288) (lf 16712081641) (lf 16712081641))) (node (node (lf 828746454143238280) (lf 10201686044) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 1117019159478976523) (lf 12148170915) (lf 12148170915)) (node (lf 13893198023) (lf 8412616116499787612212) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 6272631652368769122316) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 106113677861009) (lf 125351036682251) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953526453) (lf 1026926278358106176) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346977352) (lf 8043681238323460374586) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260675) (lf 7305766419586253045782) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p41603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a203dc065019620a44b3881100f6001c90e436586ca03a296ac96911c21502926c6510b292356065924d029d20b60658829105a259c4ab881111aa4b5427745578142155a96fc8e70b294b76038832f01d14b6e28d859480fb01f496cd28303ed4b460e3809525a14b5e3bc8596a5ab002403d52d3877a48aa968c117077a4a02967c1050acd4b3601c80a8a597205443d52c78ad6019425192c6a5930194963c51509e1488691080ca906720cc06552c5819620a44b3881100f54b0e032814ea55b196c95652c192ce239c2cb52bf902a23aa95ec8290195487690e826c929b25ac4a6879aa56b019495a44518826114295dc815111d4ae607a92b780ca01f295ac03d00ed4ace07a831b2455495632d859aa457019492a891310e609ac0098007245549560328819108e4952925d24b04e148be065922f03ed4ac6421884ea467006406592330ff521fe489887ea46f027c91b48cb92ae232a46dc8b711b54abe45988539226214a923d247019545f6065917d0b294ab6065859b22fb45f441452ab86661e12954d1e708f94a9e94181f0a54b205441052a3822e053215fc413057d4a8604b82be914f25ac453529f9086217294ec93910f94a6e47888b7104d499e04d81050606499a94cc2030cdd479e4ae88bc9007200c478480192262002480c96b120122968f388a492bb257c4ae48319062032a94bc375072d22e623b88b911494a5614183e4a52747ec1ca529186ea0e52947c10324894a361ba8417251722944b689590fa121ae080886aa423034406b9210a51301bc0ef83cf02bd49f61ba927ca50f032c919887890ef259c43b528592ae21ba941c85d102b255c40a526f80d249ba940c067019649340aa527f91160d4293ec3950452105a93dc96d114949e62558566a4ef024c17580a8a4eb0e54939d1fb0fa149c643c9251069d4676027919ca4df00ec03b526d86ea47f68fe87d0903f25a440f5215a42a0d3a935c69924471e6c911891aa4d312f42dd526780ae02ca92cc09700d2086492c82c124cb21b4931c96910f1492e925886ea4c301a492c52479052259c40e486b81360134059480798c231e411c8cf09007032c40388328ff321ac43987f91006204446c9246a4bf20b40655247a48e01ea92ec95711a9496e439891311b1496610c826ca4af128c2e884f4a4ab01dc002814ca4a702941a6881f24a325a4446524fa49a032a924d2490195210e4ab8842a49b210c925c9571059492641791990299224e4018892a48f002427852458136484241fc967107d490e033803d01ea490603b92138196484c408523f92722142913d22710d548f60e2814ca4770cec1f4523992ce21aa426c969109948de10f82e091a3259c468523581962134919c969105548c642c81f2a4434884418522fa42621620cfc09d033d48b608e815e908b211449c8870a457053403b9229907e489e4b38810a44b25a441c522392da252a90dc09f2435463e050918ea44309ac90fc80310e524be4b5892ea43b21cc06588031061486e19b82dc834702740d15219843209aa0d1c1250345485e37d86a8a42b032c445921392ce20a2908c055016525161fd87d89017202c4a2520f89b61aa2906c09d0345482e2c28666a3c71d7c3f748a38f960fdc0ad838507cd203640688a28453478c4524227844e08a43d44393826208c41c95209810e0602903c15b07d1481625e8566a4071eb43e751d5a3aa2292900c37523ff1f4c8fec39723f7256c44bc96b112d23d62d491f09013257440488bd08ed203e47a880f12b21f4a8fcc34108ed47de3d984eb0ba947d61bd83aea3e716a42de51f189a216ea8f7c131072d47b609885bca3d71bfc3ec47dd8e061f728f4c223006d22e640788b8a3cf203c45c8478a3cb11e41e188b9113f25b444f51e18876478244cc89908f2202445e51e392da22528f0c40323b9477e1b98396a3bb0df40a183aea3b7189c62f494f929e1e6a8ecc7b90fdd475e09587a8a3ab25b44ac51d392da23d28e8c43108660e2416d51cfa3961ea242bc857239b257c44c435986da0d6407447818f021f8a8e5c03100661a428e4c22d06720b6a8e3c33705b1471619a82daa3871ce48e0c4db0abd46fe39785510abd46f62188435013e087c19b82daa377087c17d82d8a373115c21851b78bca177409751b5874604840a351b3814215fc2588556a3630ffc8d7c43f075946b608e8146a35721ac4b3888aa35310f421a51a78f8617c28d2c58503c2179432751a388821f8a8d0c5131e5d467e03985030f8e14028cec06d020e05d4047519b91ae466649c8844a32f140c8cac6c10d921ea28c9c43b06fa0eb206dc0db01c200da111c22104461ea22f6c7c70bda01cc2bf8502a32301cc2bf8500a31f16042ab518d8b1203a28c5c1d70c9d46263e18e78a30f15ac2cc5185820e074c0b78208921b259c4864211819e0374106420b8422034410551838f721f6a8c0c10b06dd45fe2ca88d122fb259c47345f38be61e7c2f6517b84c2093401b517986720b728bbc22505b145d63e8869922e7256c48ec96b123945c639e87e2a2df0ff43ed516d825a06728b5c7b10fa545a62d585ad006d459e1a4877ea2cb0de422484149c67089419a82809c5738ac2fc85fb1c5d38ae71585fd1c65370e8b28dc30bfa372a8b2c5f90bf6371a8b1c34905d9) (q (ReplayFast.packedGroup 6 0x12043f1539d8ec61fb29cdc62d03e54e6610a92b5244e09aa9cbc37b07594e562c28508a72714a428153918ade237a9c7c10524894e3603781df01d1122624487e2a7171f0c31e87f0a49700e428d924b00f14e2602d811d07524e1e0b68146a70b07840af53838e5e1c9a9c0c1ab014d48c641f9230a6ff1a04354537d8e564dee3ac8724a5eb01bc97a53798c06064a9bbc1e308e14dd620981c7031d4dce39a87e2a6e3078c8c6536f8d0e1c9a9b6c5a723e14dae3318594a6d31274277475b8eb603a29b3c11d02cd4d963598502a6c705840198500a6c3207c42d44a7894e20d28c6c33f23194d7e3408726a6bb1cac393535ba57e16529acd28303e54d5e2c28500a6ab492c03b535386ea10529a8c1ab02694d3e1ca8897117611da9a6c66303e54d2e0b88206a69307940bd53478a3e4ada9a2c14f107e20da9a1c5d102a94d0646f9230a63f4c7c238533f826a4cf641e87fea6771c9c340868f04c54ce62548508a66f104423853358b8a1acc28453338822063a998c22304c54cbe40a8078a65b239c4ab532b8b0e4ca62548502a4af03dc28f9256a64f0b8c05953258d4e0aca95ec0f706320b9495e5323900a2252990c7b90fad4c7e19f87eca60f127427852fb81ce11c297bc7c30fd90c3e0ef811d02bd0c2e18787e1061549c618c927105810c2602b8103061202ca96dc72f0fc54b460188127075e098a462c8f711894b36208847308e14b2640a92b6a58706f40d2803b254d4af610b803d05824b2c03b4839807620e403b52b38e620c42946c83b026912b625784ad0f51496e0e488dea4b301dc914923ca4af1de42b88596a4ab1f0c31e87eca4a7227c44a51a181e2010c17591a0a497204c40f80a6a48f21ec94292e2a487015498343eba50a09aa1f1c3e30f420faa90ed25b09e101f6032807ca343024c92951978126491a4b6c069243925ae034924a92d31ec4946496780e6465a3fcc06b0ff1257e0df92428bdb17b42f748b180d222c215fc097057d255e07c92da92ab15bc92a4953864e4b424a8c57524ad253e0df92fa929706fc9614947837e4aca49ec56d259124ee04992cc92730c8492c49338a3e468203bc06500ed01e60328078831f02540c7426b80d209aa054c09301510b0604b82c0832302540c84193812a064a278c06b09e1029604980a48a8702642a144ef80d613ba27ac06b09e913ce03584f284df01a4137427380d209ca138c06904e105560338154829f019c0a7415180ce05420a9c06702a50536033814c8a8302642a0454581321512053c093014d02ae04980aa858b025c16245478132151a161c097058524b60b892f69253257c4a7491f92be24a248cc95f123d220e4b588828ffb255c3fe48fb92ae23ea433c95710cd20ee4ab883a91bf259c95e47f792ce1fda461c96711bd230646188c0915f230c457489d91862272444c8c31111245e48c8916920f246448348f7923223da253c947094d24ae4a38932924b251c49548dd928e2372490c947124120164b68804823725b408d491592da24b2489c96d124922de45b893c922322dc48a48ff916e23fa478c8b711e1233e45b88ce9217244c49d45a59272169247ec939122123ce49c88fc90bf24e442f47fb92d21fea464c969119121964b488648f3725543cd48c592a61e6a41ac9510f3520164a5879a8c53242c31445a591e61692253c8c5094d046e41a811a8033201400c47ff8ffe00623fec7fd00311fee3fd80188fef1fdc00c52a781ea019495352e380d24b8a91ec11700ce48f298ec3a900b605dc0a3531b8f7a1f6a8eec43b23b9472604f91c8a38b027c8e251c7813e471a8dac05b236946ee04f91ba850301c414042e1813e0b8216cc09f05b10b6e04f82da85bb027c16e5177813e45da16fc09f05bd140e039850282bf01bc0af416580de05920b3c06f02cd023e036808e8167026c059416380de058a0b0c06f02c145b604e916c833b02740ce419b813a066a0d0c09d0341141603985048a0f01cc283450180e614028c8c4b1232138ce0388e32a6331ce43f1531780de074c0b8815ea54f4a9c03b522d83a601bc0b4922c80fb198c28f807ca62b1a3401b5313807649be07b926f1073204c4b4883902694c46178930f9136221e4a38886a61b03dc937530b8fc61ce41ff8262a60f040c04d80b3040e4c1c39e844106194c269518206a60f040c04d80b3260b1cf418487e2a60701bc0e9816f02bd4c0639e830ca5ff1ef43eb5251863a03ec23a834c90f3494443c52a3888245c294ec73d0abd48660e38069077a4a8a284c0730a1122ce21e843290e71d643f94851a53a2142437c913116511461938069038e1144437921890a7214c43948b1864e071c209921908a621be43789571161239645b88e49097259c42552fd812603c417580430149200600c880110e54bee088814ca5f3047c01b52f780e2074c1e9815ea5eb074c074528782ae04ba8bcd287058920be04f917884db01a413640cb905e032a979c069077a492a923d24701514bc61aa80e8a5df0d5c074483d927220f2976c47503e14b0604b92809053032c9608828a5d7234440849499292230c460847ca5d3213446952e787f20f9296ac94d124d20ae25180cb25aa20aa972c09b0142158a94fd29f03ed492e92580caa5c70c8490c48e192d22382970c09f065a) (ReplayFast.packedGroup 6 0x102e205931a95cf2d3c54484492636102c5734fb78136027c04e8f67202e06c47db54c78786531c3e8537b8142027c9bd54bb86b60c427bcc24f06253db604d809d1ef23db2929c0d70056059c9299404a0371ec4a644fc3840653027bcd4bb1f8606ac7bc4f6d9eda406aa64c3c30fa6531e4068964a4a7035c0158167298a3eec0af8149245a532422394c124a61894a63525382622a24929814314b5532601580d702ce5314a6489f52716189c59c54c98056035c0b386252716531e31189faa98b028404e85af0c3d530e01c9451a8a201e2929c7b106f20e5c92983c29f773eec4f2542d888250b2a60c63d0cd552fe04d809d20963e940d39072a97b1d643c44fbb81ae00ac0b380a1013a169c30f862515713db67dd81b11ed952ee0d281a71e9d52e60d58f7ca96f08ac11687a8a96b1ea41168434a967025c18c8830a96301a410a87f6a72712a49c954af8d6e13caa56c11711a952aea148556a95302642ba88dea94f0c9c0e7925ea94b04fc1da54a38cae18baa50c1db0856066aa4fc10b03aa03a2a4ec5590fc5526e085949983ae03a2a4bc5870a0d525619682f5043e0b62a49c1d50662121c238549180a2023aa47c69f291b45cc3e8547980de51e2a45c6750d395226a3080e9013a10d2a43d3df0e1952163be948390162582a40d3ff22d551fe2d385f0a8fb4ef4277547b91ca0062a3cc0730be551de2c387eca8eb040c7ab54738e1249c2a38c60d0a8151be31e820aa8db1b5c140546b8206081aa34c4a90ac1519e0e28117031d4a369468820a8cb1ce43545463809204d2a30c09f066e03a2a2fc72f0e455176095842928b7191490654598222045c7a0545782564832a2ac7a70b79514e3fd8812a8a3204c40f893a91ab019c46a52b1822206ac0e2818f2562053a965d2cb2541513e173944d84324a82a25c1ab038a4a34427818ea893017c01b5447842e0ba495054458d12510e3e487a8a8830d84220873d015e0c4243cc319069a21e4950543f8ef20d42a1ec1d9024a059aa1dc5850a0d50862bf9420a49f06fc9278152a873076c215833708e150de21591c6a86b473445e543388aa0e0c21754318ce61a62a17c913123549ae339926aa85b0d6c24c542b849e0eb2200c14308020ebaa14c5af0c35509e08f819aa84b1cac3f1542388161f6aa10c4b10a05507e34b891912615076399878ca83722741ca541989a2170aa0bc37d086950562d485c0a82710041da54118b52503e26d85c0a81b095c1d8540b8f9617d2a04c7cb07cd501e2d385bea80b169c2de53f389b6170a9f5c4d30b854f8621f87e2a7b30dec1d853d5887e0eba440c91511012dfe2a8861e96fb136c3574b7b9152473494b4b6b8f96056c1f34b5b8aa218625a0c7cb02b617ba595c7e10f092bd6046853a94d323244744a058b5216ea484c4bd0d2d22be3428683006d1c3e2d4861888f74f845ad8a05168218dc534847b0e1e4f845ad8a05168218dc5958909115e025404b940527aa186c3f984470fc610649f94a69a7c22d6c5028b41147318dc5bf470f9656242445789051256221c04980970fc24f645be870f16f61cb43988b6b14720bc4177823906820d245348af507fe4fac248470f9656241449593d927c22d6c5028b410c6e1c1c23d43658132025c387435386a60d929eacb2b120a24ac9ea540596562414495879f27aa1fb2a01c76501d14ffe8f3847896574f845ad8b2b0ccd4fde1a482ee96ff154430e93f70c312cae04a80990c5618dc31e8b4116562b262cf860e88f72dfc23d879f0c324ffa23dcb7b16fa4f845ad80950132025c3f887ed088e1cfc3878935118222bc33693eb0832079457a8ac908f60d2451c94018e7a4ff621e87e296ff2dec5bf87f10fda160c9edc33f0ee92dfe3dc8b7f0f561e7c9fe87d112b624bc9ed861b27ff2d04502c62514094ff6455892b27c64fd45b553fb91120bc29fcc4210fc54fde3cf87f103b61cbc3f1842127594fd626d85baa7b7026404b870f0e224f8c39f879716d61fcc39c87e327b64fce2108ac8a7e3111c23c53ef85a21c8a9f6c6810d554fae04a8097088e106422b8ac8a7d30b4421753e786ea106a9f2c21f05b54f8e04c809727ad4f863138a04a7bf257449853dd86b612429edc095012e106a9eac099012e1cfc3ac93d4a7b3026404b87330e562dac5bd93d78cea1c429eac70f16f54f4e3e187f4a7a301a446c925d243e497c007826ca79f02642bb88dea79b026c08180e8a7971f842af52d5a5aa1aea9e4c41308a549e693c8556a78f207c46953c583a24af240ec83f10394f0e3438720a78300fc28893bf89e24ef69758078a607049498153bb813a190431b80e9277300940ce53b78b5e18629b0c1d9024a066a95ec61322d90296052936103e54a9e23a81c1254d49f60e583bd029904de95e8321043200ec98681111022204c91c8877244a4b8c16283bd24fa04da9dac5af0c6618629d9c18302bd4ec608f81d103354d5e25485e526ad4ebe079804501514d7e396935ea75b066c0cf812d0c314eae40f80a8a4e30b9410b9270860f042c1838206a44302540348327038e488298ac68f26291b4e36686d30f5112362d4861e860f4a3c183848ca753038c10353a78f8a1fb29d2c4b509661ea28bcc0970646104c8bc53a3a44e09b2246c48d0fc54e862d385baa73f))) (q (ReplayFast.packedGroup 6 0x163c07080df01ba01c4037806d004e558476c8efd1e2655b432791f30fc6555c927953b284e3b9c04a81c51ed21d643af87eb05c23c6c7828953082613ac5634f6980e201b477e80631e76457c1948f68a49f0e9c038806d1dfa01bc76c80250036051c0bb8eed249e3c6c3f5956f854a1e22927c447077a493c81284eb1531555e038806d1dfa01bc76c87c50fca1f043f4915f2aae3c6aab6c7c32a99493e03183bd064e25c4927556b912e0e52ab4c6730d2d405680a87d4aacf08e434f528da51a029aab2d1111e1d558e575858f15f54efe00b8007277d557e3dc87d8898b00fc03c84c51192204a888c5150a3644429e3d3c7014d555e1de8a9889d3556c274955f2aad5586039806d1e6e14548a8555f8f721f5c37f955d9356163c4e05557aaae2664aadc40d2305556695a881104d2237aaabc07300da1c0c29c534f86e64d3a9e0c49d278155563de954caaa701cc038806d0a26147c77c44e9a30610342745551a79e50c28afc07300da3cec35b8f2aa27701cc037900b22960ef435b913b0fd6457a274c7b90fae45348c180dd019e01cc038806f00da083c38182a5053e1bc4aa88f33201643548a590a7210244144cc831b12de26dc274895eaaa35534aa7c9ab133217dc4ce554d80e601bca3f554b89a214da8a6c4092305403603780730be6456c806914d0a2e1734581484584e621140aa554981ba033c104511d80e64472aa3c6231345551644b8396a0f30ef483c554380e601c43af86e2aa8310ec3f1553f88ae10e424a553d8c9e1fc2a9dc07100de119c1c183ecaa7301c4037837b07d154de03980712a6b19fc37048c58f6623148fb553380e201bc22e83e2aa63205c46b85152a5f13bc0048078aa5b0c6c4b647f98ff209b28f2c1c5038e4792a95c7a30f4e08baa94c2e105b60e0ca93c43d0861549666885f919cd548e10a9521865209b2a8fc595265f4cbc475551d809a0404047551b804600a401780350b7f45a42df55198ad6545e2a084c31196238aa8ac0db0a05544e2c38502aa231a1c394550f8f8a1fbaa86c6132419516e22b945a9e070b8c17382db1e05542e3068192aa13073c1958452aa0f071408b8154aa0b019c0e68830aa07040c05955018b6253fe25c87a8a9fb05a40b054fb864209ca2f0c1290bc2059aa7cc603082206240cf8ee4937f26fc3a74e8589c2016c3574e81a7fe1f5266bccd71c1318f43334cd78f5a1ebc3d887ab1ba23a0466b8e6f0c6e1fc43f6844708ce1cfc3b38e091d0a16a43c9878f0c3618640c2853d082e27a43854cd78f5e189466b54f7a4f2158aa19c439286553d6102866ca9e714f438554f180de01b4101817aa9df01bc0b0802b01d153b64ad94eb923a1a5aa74c4390fc5539e3af94e58f821fb2a71c5a70f961ea2a70c7bf07f61f6aa6fc6750d2d53763e2845d0fe1536e2d78619284217d2a6cd4d912421a643c787970fa247ec1cc54d9913625841cc94d78f261f42a6ac1d528c1534e20487d8a9a315442b250e98cfe43a2a67c7cb0bd5507e33a941f0e1553361c0813d076513663a086790e15132626484d9006d5326201808d02fd4dbe050809f26dd531685690bb0e124312a5fc9191285506e33a8699279f506c49153a3939a026c04f835b049e0c2a93fc67122e92ae612783b493cb135429b49cd939a27943128ab8a4a74e8c03c4ab9a0462ae287dd0ed1f4e0b9c87d49cd9312460c4e691e3a4a6189450b50e98dd21aa2812c7c123c52a7e22387ee95130bac7c749f58142027430e49cd931227344fa89dd20462a240c480a10136007404f809d206a3dac15c82e9153e409439793e1267527d64e689f50c4a273493f89f520462ce48748203134d43a68118989081652fca608b1d0bf6269c9e78b0693eb408c4fa94c51312028404f809d0e5e283415c90350c1643a2a62c7b10142026c3f1843f13aa159425e84db140208e4a4754bb840612629e7c08d03014dee395937aa6171ccc3f1527f8c4e408c81bc62313e940861b4878ca033095c35549cda04628b431289cca02b256c44b929693132624a5d840713093ee639a92e49f6b1a647bcc92111350c46220809b013e0d8c1884993880e0ffc0a349899312101c4c94f698ea626fe4858830931f4f3c93f4989880e0b8c205801d005a2624247848b12fe263c80a8f6926163de24c7c485091e263c04d809f013a40547b38fdb206640dc1de82eb20560a1481049b5a39a4a424c4c40712fe00ac203801d07fe051c17180a10136027c016809d1eee0ae480c8fb51f7226fc4c4935f04c626d411c8f62a033101c80ad0230312269a7dcc2e705d206c480c829720293ed604d809d1e820b9c1748fb9052e3ed27e0c95b112e4a427b4c09b013a0ba41728f689f6f19d434c4f77813e3edc7bb81a703563f027bbcfb70136027c7a481a51eed494e5a79023814202742464f798136027c04e8f6320420b9c811440b81ae00ac0af840b080e035c929802b1ef2059a573ca170c4a2d3a205c40b24a600ac06b815f02ce03642388f7915ce103450b4fbb8d7e1ea27bcd31b142e1894a628b4e9edb110c7bc4ae782e205b47b6440b9f76035c015816702be494ca648ae70c4a102aa5dc73d0882026c04f94ba86231cdc18854cb8572106c38689e9925622aa205c9dd142e112420589e8a99300ac06b94c502cd) (q (ReplayFast.packedGroup 6 0x3b848af819b0c2a10f405985629e0301b4039806f1daa04440388ef924fa21049129263064e033c00d8ad71d8e0c2405982ff1de20b8c7808215057d2b5e02093508917122c036807301be03747918ee11e4e11c431b80dd019e081c1fe8b4b1426062456b4f2780da01cc0378ed50222033c00d8411087a02cc763804128953c8e06e80250842066a783c07100e601b477c806f1daa037c06e80cf054a3c1c18d8f23038a4eec7704f2380da01cc79480df00c6009c3f182a51e0e03fc8b8872f293a157416d8f271d8e3c042b580411e4554de3e09536aa9f1e7c2de430780da01cc1838f2aaa0b136c35492438f461702183c5f70bf613a45b34301860e4a3c1809242a6b34d6403b540f92c21f529d5c3b712d5403640982eb27553cde40185989d9b08541354b1f857245924bbc7af0fa5174e2e9862b28f201c4037806d1e0655dc766940f2b1a15e44c08b1f1e163ccc76c8efd01fe0c6c2e88977053e541477a921f042a09ac1de8f1b0cce0374067900d02ee55ca58fd58d0c5651e4285806d0a26172479b954f163e05dcac44f37a8f23cdaac6c07300da18aca3c806f1e523cac76a86570b962c7c79bcf370cd1503eabb862b28f201cc037958d281e147c80285cb133a10340bb8b310cd217f458f540f80e63b3c7ea862b00de452c88090070ade0c6c14f8fd30cce503c83e865b12f2257aac6c62b28f201c403785170a2a435480591050af2018c0e685d112ee562e07b831b11be2354408800500ed562632c8eea9e073c0cabbc0732aee5616ac285172b0f14548925585a236560e28f9118930301b435189810a263cd28a1d1430a3a454aabdc5110a2e4522351c5170d454036315947900de01b47768f331db2196c2e88b1e9e070d04039806d054a3c0c499957b201a3ca2abdc5171e693c0e4c086a3201926060368f388d4714548ae45d38d46260428a85170ba6457415291248ba71a8c4c085170a2a3b342e98f03224a55ec3375145843225b2781c5170a2214548ae9145224a441433787e3053e05dc853873d0aba3c0c7d849819d9a174c35180731d9e560c28e851f227e446414f866f214605dcabd87e3054a43fc39e855d13020bac7d5558380e63b3c88d914b0a36450414f866f214a05dcabd87e3054a440439e855d1e063eb2930c32124c156063b393c2aaff0adc8b2557d81ea00e492c500d80e63b3c1528f09a1fe147c88046a38ba63b34039806d2aee1a8c7958f291e5e146478e806d00e60a7c778866f02ee55ec3f182a51e0e157439e8f031d8d1a8eabb806d0d463ccc79c850d1e420a7c77a866f02ee55ec3f182a51e16157439e8ecb1e070bac4c046a3aaee01b4285806f0a26143c76b8f351e3e173403680df004e19bcabd87e30e6a1a8c152900d1e12157439e872f144e3c0c764557b82ee009400d83a7028d55de039806d1e1e3c4c2898f10aae310f40cd555785d64852aa9d5531e5d5556942826caaa7143c79251978f62455693991dea2731d9c3f7500daa9a55543824f3782ee2672791c2e7232d1a863e2953a8ba744e480684e916ce01cc03885d30a2a145c8aa957716b255c4aa68b1f0f5e1f3c4ad8961123a202c35087c10dca1cfc3af877b16c5174e03685d32aa63ce22e9d139201a13a45b38ecd00de01b4aa98f371db23c8c2dc957716b2553458f85cf0ba6555c3e7807300e2256c48e86a10dca1ea43b3837116ba253433a84db16a555de2758fd6a2ab14448a8c515228944e680689791d9a01cc037806d2aee3f54aa991531e56446c8a89007053e03e47e982a522020c6ca07907d037e257c969857122721fac8aa5577a01a13a4abb5553a01a13a4aa98b66aaf3256c44b91deaaef2d9c039914b2aa717ec7ebd56d163d3f56039807121a2554c8674fd3a14a147c8514ecfa29e147c8a94ecd9d9e01cc0368ecd1fa6147c7ea4ecf9d9e145c28a8fd6aac71f3c768c80512b13b3e0368ed10a263b3a350c4bd0ce21a8434b8b52a227235c92e919924be00340a7500d8ca24034889555d8f461e742f84f2381c2037403685bb0b4e16a43278f370a1e3c8a889c58b09d201b48898f32aa930c9c969500daac6145caae95490b16142c038900d21aa0a7c853803d042a0a9488280f7063601dc9cc8811227648e4136556389d2444cab155758c4e284aab1c58b2ac555363e3954caae3145c8ae556380e6452aaaed55d09d2444c0399152aabb145c2c5915c8dc7225c1cd46df8dc61e7436f55498b16449427491138bfa17dcab68b30a03b44bc28b911e8b231444889458b80e601b42c585911e1e147c88d4f059e0a40740d58f7a9e0b06c40d28f6e8b233c14ab685910a3e038406e956123e6193a782cf05281f05dcaa44f058b22147c2c580730cc241f25c5c7990f2617525b8c5a7281d25ee2a887208b23162c274807300da16442fe86630bee2cc44e28ee902ee50122c8c58b00da01cc795458b8a2a144c0368f130b1e3c14ab884e91716144c3ea89651182143428a858b0b2255744bd807100de01b40318ed91dfa3c8426d8b71080e100c152829f07f2558c5368f0b1dea2a8411c831b077a48540df8478aabb3c14aae5573890a083aa96c2152a593c16782957180da14542898f38aa871cd43c254ad8f82550a9dcc4a30a81493e0e294aca2bf03749dc4f058e6a1454289858b0b22) (ReplayFast.packedGroup 6 0x208443382409dcb186c2ab4ec990da09aa558c86d04d927b60d981f29303180c32749718c2a06724b7c41f237525a6950887f2965174e1db9438894f29442758a6687a3174c0889577026e01c41e885170a2a260486a82a5220a03dc986831b102220fc91c829f214e4e6410a826d0a7e44ec8ad448f836206947b943d1826e0f4428985d30b9a04c48f9940501ba033c036802500362c6c4f6819d29f23b9455892b11d92500405943d187a201b42e9813100de05ec7768f33094e19bc4d543d1aaee04dc2e9806d13023ccc286856d1e4225a4782896f091e072c1e88f1a891f044403680632492024c04c8ecb0ab63cc21e8d57712e20f44247806d1e66037401281cd038a5584773953b0c6e48324b8cf0500da04dc799848f0ada037c06e80cf12e23c0c33393bb1e161fac77381c51e013c1603681371e66123c2b680711dfa037c06e80cf077a3c6c33387eb27763b9c04a8f03038a3c2c780c06d1e7603fc3bc8f6893ef1e8c2de448faaee04dc2e9811100da3ccc2b6848f042125a6038806d1dfa0c6c4b4496f80da03fc4b4c2a51e15123e038806d1dfa018c24784851e163c6c18d80ff077a072c924896f07ee25c241cc0dd019e081a29fc1cd077f17440a74307a3ce1f5209bc30700e6561418380730a7e3c242858839026e174c183807301ee25a41df8fd506364c3440888192472224c14f8fd3042a09b435980dd019e006c26d80b305c60d341a784730eee081c206870492d301cc76780f7007601cc7ea930d1022204c41f881f053e25a47d5851f1f5925a60398027014e02a40d5927705c60b9c4b49027286e42424b4c07300de3f9c850811124f920e624585d2901f18944d1458b869211f229fc2a5077f01cc767417981da0efa09bc073026e41c40bc906b00e60a9483f43bf839655220bcc5d300e601bc09b8fe1022201c482f830701ba0094986831b102221dc41f927d20ee05e41df8f7b1e0a52840cd90670822513a1dfc5d3060e04dc039907100de3f84088807120be4c34408883f24fa41dc40c8893063603dc067801b01660b8c39e834d08e641fc038807320be0efc14f9058877f037c06e9399076e4ff4238417980e601bc7f0811100e24c4c82f4137860e01cc037813702f20efc0df90050a3e401a1dfc3070ba600ec039807100de0efc867900521fe044493743bf860e174c07a803b094e4d620bcc137060e03d42e9803b00e601bc0bc84a7077e203c7fa43bf82f2129c18381370ba603d401d880f077d129e328858a877f01cc03782a5201105e609b83070ba601bc0399005022203d441c4137860e174c07a80dd019e01cc038806f004a006c0d881a5026e433c8028fab20a606fc059819b05c610440bc926705f2428c87792b5042a0c849654179804a03740cd841100de01cc8028071219e43fc4fb930d25a6204489b88772942513487741378ba606c418380f500e6033c038806f00c6006c28d8969026e3fd47f58f6120024024059855b05c60a948018ff113ee02642b5930d1022206446f889303ce0d3209bc02501ba174c183851b12d2066c0d8817900e6033c038801b026e42e47c690cb21a602cc152855b0aba42cc86680990ad60efc780842b211a431c18e895e877f0a9414f830c826f06fc2e98111004a0c1c28d8969034a06c407a803b00e6018c7838fa11f5e0a947cd89f7261a251c969881110260efc1dd8fa9107e52844a58f91012e04dc77088df0b4214fc33d84a69e0f05e4067801b22e202ca4fbc073004a0c6c193832121fa528486e4969834a03d4039807100de018c782902f20923f748279055037e156c82882a5013215ac821930d0636484a407c1bf26b105e633781788bab1ebc0c7c80f0ba905e618385d301ea00ec06f80dd00e601c40bc8f07031e028c0d889f71e3225f42c590cf20a6101c1fc807724b220441de884b226e4cdca33418f82f23c1c18385d301ea00ec06f80dd00e601c4037806300ee204440b883f1096217c791818f219e4014829894f034a519c9619219076e10442398471226d063e18385d301ea00ec03b8811109601cc037851f0b1626ac203840307f210345758a5d151a2d9c1b989691fba406c0de8113034a11240c7496981ea00ec03b8811107e033c0398071003604440df9359034a02cc817843d24fa25a455e4f2382f23c1c18385d301ea01cc4fb8f051f5606fc2c581f29e0f0c1c07a807300e23c1c4fb81bf1e463eac7c6858b1f5e26ac1528f9b128e0edc2038f2706364b4c7d44f2781be0374210847082f3174c098807300de01b488c81790b1626aa791c5d303623c1c4fb81bf060e03d401d80dd00e601c40128f190b16433c0cd8425084243bc89b832125a53c660df80f526b127de2e9807300de40147b0858b13ed3c1e06e80cf004a006cab880b293ef06c44fb448b8262170a183c5d3060e122a2c5c65b0b153b560d88ed49e03033c00d82fd01653b8604b82190ff53b5607780a69d8f1cd43554ad78f960fb2245c06d00e604c406e802523e6122c0ce8ee0891701b4039813123e6122c76380cf003602cc39e8ad7280a2c6c0c493fd15612b5ea0289ec891701b4039806f1daa04448af8ee1038a4d1456b43078ba601b4039806f1daa3c3c06e80cf004a006c1838f291e5624cc2e585fb0a323cb478e866f1e0e1f842458f191e02)))) (q (q (ReplayFast.packedGroup 6 0x57ceaf9948aac4f247444b9625a91658741cd561f84f60fb2afec5a90e6a47c4b0f8c7718de19d4a7395f70fc631e439f95fd0f5a57fc638561f8c4e587c39a85a90b7612f433a853d29be246c48a96238e16588639f95f6ac3f199c6cd561d897a04c42e0561b9b46189c63f5619a3e256b2b0bc73727f9585609891f2ac271f247b456118b52017c02d85c0ab871cccae1560fa39a5742b06c7352bcd00a639a87f30052111cade8341101320243e855cf870610daa46d48d29bd4b3e39995ce8053155c2558735005202843f9846908d603a49678788ac17188c67056098aae49e40119502aac70dccab155c984f65722ae7d5c32b9e155ab03c03105b5581622b907eabff13ac2fd95feac07065c235861b0f3e1fc2affd5ff0fa558064898958abff258449286b8abfb1f0c7d084210fe14fc60f293f0abf719cc3d69174abf30dcc3da8804abef1fcc3f6879f27f2186a8fcc44723f157d61b48490abe73de41cd52aba5561e32af8c6f70f1957be3e483e8abdb08e4ad5d5ab22d54a4e1b992930fa557ae1b580e8abd316bc5a055e786d21e22977c36b25dd57960f68bceabc71bb43c255e18f7e1bfc4a255df84f64b9aaeec7b90fd9576e11c87b522e957663d687d0abaf1cfc3c455d5840619aaae9c2392ba30dcc1ca54ff896e53faae7c5830dee1e12ae6c58301d1572e21c838308aa10c2ae4c7c920cd571e2c186ff0f0957161a0830c897312e434855c3897212acae0c6f70d5156fe33f86e70d5556f62c18788ab7716dc0cc861aab731e8487e55b788ce56d63e287f0ab670d7c3c655b18f8e1b6aad7c383288941fe83f87f0ab5b04dc58555ab86e64a4aad4c4b7025a036c2ab55a78bf6303aad2c5fb0f9d416682c85f2ab471f0c3d455a181aa155aacfd297072e0dcc6da559d83da30c2acdc7c70dc936de3ea895b112e4a5c1cb83731b6d56663cb8710a3f747ec3ea559782764a1aacacc312b2717f4607559183da2e9297cc0a10b7616f425592f8ab1f0fd41f1558d92622464a6f5589823e051aac2d3b10cd539de2fe85fb1ced52062249480aaf704dc58c4adf826e2b7a58ac137162955e60989296aac3111c1e0402980525582abbc5b1006d55ce1a0847ca5534aa43e9493f922a24faab8c7b10fa155860708556aa7712e42ab552188ce5482a98c3530f113b4633c87ad1da154863e287f4aa3f47549a950078b060ce480355198f821b92824c73f2091401e17080350aad13663d6900709b154363d1879d0bd543a626990e8aa170f9ca7ec1d9024a0672a7dc2310d5d53e694987d4913322648ef534588ae4d12a76d5010aad533e23283e6a9730d7c3c44307860e11f2a57c5b30f5120a607f8828a94f13ec7d454a39faa0602a4fd3e704524a42a36c4eb0d71519e37586aaa8b722741cb544f8cea2532a26d57922d5512e26f825f0d5d50fe0e880e8a7f71bdc35553df914e45929e4c137149d4efe12986b0a777094c355485790ae0e6a9d9c3390f154e9e37986dea6b31bdc358535186721e1a112c225066a0b829a2c7f30fe21f047d7533781a60344170803103354c4e3dc87f0a61b1c048af52d186ba0c52965c0f92a3d029607780a4a58707849d95179838e45e203ec0f900f94ac608e92d0a54f03e4a985277893e5462937c0ff287d496603494a6a49703d40f952198ade528a8f3c1e328b9472619193c8a0131e948044f9181363e42784c7311e11471602192769dc301a47705143aaf6450a8ddc1c92a1546e62bd94aea31b03cc05351778662527a8afc7350f19456e079924a857f0c8c15f495581fa25524a8c06b12a13cee2b58f3aa27707744b84f07820a3c1a76ac0411da944de0e994fc880310fc20050ff867a51b24a7c067129d24ee076893aa1fb10e48dc504386fa410a7cdc1dd1f3525be19b896ea1df077495e50dd8e364722865c33522ed22068658093012e28cc5aa888116bd434e04980971416272c83589fea19b1bbc3808502a19728cc11c8b54a18f424456150b385460aa43c550a18d6e1fe2848c095012e4f9a846c589067203a283fc7a1085d41de11c82f0a0e341c451b872d147541c639d873116dd41ae9f1823927f624d2440c2f111024f8a833c38307c9417e378955ea0b3533c916505388ae1fba827c45d2a1d4126223950ea08710ec217502f905a000c008947ca04f1f0c3f75009886210dc21e91c8a00f4f7c3e950058f4a1b82801c6810e5a1aaa800c77f29061f527f8c7a707d13f9e91480789fc300ec9534fdd86fa10ec2184fd582ca4d9c0c14fd385ca49427d7c58306721c743ba47f9a77e1fe27d5c21929f53ea63e185af0c8a17aa7d0c6452851123e24794b9203d3b3e28a9142926710d417a91bc8d471a8c79a89331e711a8e3518ece9f3704b4a864f9180da04048c64f8d842a0c9c1354f7b8b52186a7b9c1dd284d3da63d484ad1ec31a2c01b4f3b893e1502798c6c52a253cb611291c49e4f076c2158337079e04940b38471241a16bca2d87c30bd53c8e9d384709e371cbc346854f0e413c6625585ba843b08741404f0985a20c32432c86510d93c1e17c8f0580b202ca534c4c314d21652781c0530a5e023a780d1a3040d3b9e3d6867329da1f4276bc6731da33b443e843d18d6e548209bc06f026e0f4476b85170a2a402a76bc06f00da3b642898ed690cf) (q (ReplayFast.packedGroup 6 0x1bfc3eb52798b0249e2b77d22328615bb623487650fdd5bae32087f2add317e460e56e7897a14dab72c4cb0b75367e6cf8698adc71f1c3d48f618d123d82b70c73509a2157ab42c68b2d095b7e2d596d0adbb58d401b563f897a58fa7b4c7c71ed1503ea078698a9170fd4afa50218e6a40829fcd3f90b814f3e9e7948aadb70d248b3866108f95b6623387c52c514c461b99310adaf17e460c56d58b3a57cab69d1692da3132c2e056cf848e095401b44f78f9209ec34484f70dc15a0e3e59682ad9b1cd42b356cb910622eab64c5b128895b1e94d8594ad8b1a2401b56c38ebe1e12a07c921281d5b0617296b0ab1b5634b584969863225a2ab1c7b12ac55afe15b873f0e195af63af95e2ad771f3c8b98fb6ad7314f49eb5629870658a4833532384720dcc2cf87b726465742b07c2392c1d5ade1b987b71251534e37f94d2ad6b14f42b056b38ce62532988c23926215ac633a870ca96b52d4b1256af9112248ab56c239283525264a4877e920b241423b4d4b8cf2352aa1ad435072d5aae381955ead53160ca7f8556ad4f1bfc99056a5881a557ab51c70326415a869d28508920b202c45f4903920624144ae892b0fa21e3c386569f81ce0ce4b4d569d8b12193ab4dd0270c9e1fcab4cc7c10fdd5a5e39f844723b15a562d895a2ad2714f42af56918b621ea2b47c53d097a157ab46c40d0fb15a2e1a4877cad131be4a69564988ae5922b43c7630f0959ee3e3967aad0b09dc370568387f2481ab40c2170ffa21ec95046ad8cfe1ab2b3fc7c92cf556fe39995beacfb1ccc358567b89f61b82b3cc7c32c852b5e0ad8ad6acef014c15754438cfe510ab3ac6f704b21ac2b39c3491011521ea4387d0a6234c441ca567184ca59be1b987b1078159b609b8998acd7596421756698d0a09243574d798bf235e2b33c6790e821c32b32c7b10f5e354ab31c4310866027cb2c5661813a027c219565f8b12462a604c5f90bfa3022b2ecc0d0bf6306ab2dc0d50c9d59661c4838b006d595e3e98dbb8f621ebc6dd5649886610c404f87a12c9156e6adc9642acab115c24956538b1e459ab28c34908ed593e19682daac9b167c6e5564b8df24c82b24c45723a210cc19c87eeac8f1ebc3d88dcaac8b10bc86e87a8ac87115c3f856418f9209ec33f86eb0db947be2ce879923dd577e3e495deac7f16742dd563d8dc21b74b1dc5870a0143a639c90e8ac7304c48ff51efa3de1702b05c6f10fb158161c18467086157de15b95c18706119c21755678692163c800453590d614d2a47c7c11ed14d1601b83891ed147ee21c93452c093afe8fd839a9d5f45d44ad87972ad537ce11c94d90262369c6d5c4bd0b85369e11c948f2ace367e3c993ce9b171ce4a7441778f4616ea014c667005205dc675cceb1b03189cb054ceb9d1a189467541778cce05da329cc7b0c4e367a0bbc1770b52186c014873523e2539cadb95f70ca64ff439f87ab0f8657046f98da71b5e36046d58d8b0ce657fa6f9c5a90b7612f47578ebd1a9e3afc6f98f79847257447bc94309d5f3abc3138cf91dce33caae3c62719213abe75a8ea91dce3abaae0c79d0e6a136cae04e538bf217f47294f198c4e33fa014d63900521cd4ae38557096e3c62b1cc02902ef16a430d87b90e6a194a014c66702ee00a4b1856378ab6170ab1ac7c92c671a2c3d45631ac5e3a443128ceeac5f188cb16c62719c900a601481770cce576ab14cf2d085d589e26e8566ac4b10d4218833705b5576eaed962398ea18946c755db8c464b3e3138c728053586401450d39bc2188c6eb4029805205dc39a8667259e19d4a7393fd2bb6188c62d90d319bd576e62e90d319d14b3e0bb866700524b3caed4cb1995e188c65856218706538aaa2c7d30b82256c0989544abb733743118ce68053199c39a80290cea05dca7395b727fa18943138d371baa576c745402982ee1cd49fe8028ac1317ec73940298c4a189c39a94e7259e3a4c71c8e890f5a00a433685832c11586639a94e8abfb473448c83992c3a1a72af9c4bd0b814fe625e948ca5f345cc3e750d38f5a434a893c13123bd434e11c917482ef05dc841c5a927e9271e31389d091031a1412486aa8ca74fe43f84177ac2e05dc32989c7210614f42d48c67047219d4869870b110224c2869c7352c41420eb0b81770ca6271c31386671a9208e439a86750b5214f444089312c45271e67b86270cce3ab2440d1cd12325892329c6672c3505deb0b95fd25f2434c2d491f1082214f4af989c712b622043ea865d0cbe194c2fe91f32106449c0bb8b98938f19d42d4891d112e24bcb1393d70e1608dc11c823d064a271c62b92a110f6537c25e84bf0b821ff40988377072d57ceaf9866719cd57ce2d491f1198617f4b0c92032be5586639a853d12b624bcb1186792be7539c67852f98c4e58a4440c6672c2e57f42d4853d0822186c8f885bb097a47cc09895f304723b9c26e9619110234ac6a292f90bf61a2c1c48d2f145f1f1c3d44881910228bc11c962712b61f52b13c5a92c4d28be33a85a9145e34ac3ea895b123a225c49786990d2e4f5c3858237047a12f425f83250b824a84098887b072e0ddc3fe56298cce56ecafe85a923e247cc2dd84dd028e04c43138e5f2c5217ec7398b41232e3782b14c7352c521e3c3cb91feac570fe4ae456298a7a1f544ad892f2c45) (ReplayFast.packedGroup 6 0x47c2546c0dd004a53a40cd4a5d94ba1ef49b6957a94bb1f1c09b8a5d26da2c4a52ec79f0b764db425e813709b63b9c5884a3189aa3b9c53049ab880e06023a3c7471fad25e63e1807300de16bc32285f492bf520c3e8474780e21d1c5ac80732b5a2d9c09b8b0b0de61b7c4af8b530f5e01b43b38b5d2dce52324afc74716b21baca9b4747ab5a2d9c55e9293151a26ac52e8373026e2c2c3a38b53166a3b445ae880d8d021cb426986a88e8f56b45b387af25262a344d58a5d0fa22594460896110160dcc55e880d12f201c40369275046208e415882af14623b641a0835f15d611f45b1880908960ef43be8eff0e8e257a4d5c80d13562af4ad68b6700e601c40368403056208c412b90c3223e2d4c2e686b5281d2cd62cf94ad16694a4e94983f913554a4e55e95ad16ce1ebc038806f00da0acc1f18341088e54cc4048aea9fd71e943ce83e8957b3fac54695ad16ce1ebc09b8b0b0df62d4c8ff8abd14b949de1ba8804a3ff01c403783f106f61f141f44abdab5a2d9c3e8895b123a19cc34b84bd12b21a8455e9173912e0dd48f788049fd756b45b387af00de01b44d58feb080e100c3e88a5d12b60dcc44b8397026208440bd4feb9fd656b45b387af00e201b415583412b5a2d9c039807100da04dc3e88b0b12b6258438086fb123a202c5b18b5328621df4773877f0e8e012c9658fed9dee1adc7874febab5a2d9c3d78231026e1f44585895b0df62474a188b529db3101c4d546098c1249da450d43122e6480a406d5ad16ce01cc037880d13561ebc7fa83f908062a3452e8373114204c48f98ed90b3e2cd2450c9ab00de01cc7fa840314ba0fe454683732b5a47f45b3480dab5a2d9c3d788a113560fe42018a8d14ba0dcc40685c71db204c48fe4ed9ab5a04dc5858b6700e601c42de93eb0f3e1e8c5a98ed716b21bcc370480d914226ac2018a5d07f22a341b9840715d656b409b8b0b101a2d9c3d7897900de01b476c9293203647fc226813102f640440f286f325522d6407b84ed2ab122864d5806f00da05fc0988181101a56b45b387af00e601c40a18a5d042254cc546837323be04dc7fc88951616171c40286710d6a2d6437987c10dc12036038806f1fd226ac037807300e23facad68b670f5e171407080dd07f2100c5468a5d06e60f14450880d112e25941cb87d3026217248f9864f1fd956b699087032b595e662e8894a87830de422483c0a7d310f49f453ef8e624fbaa56c4d514091bb637694acaf2f0ce4a5b9528900308544008f8ca54f15b4953526f863e49ba86fc72b21bd0d5e377835689ef1bcc27b57958e024082a25c73d2895401e38e900696fb1ce45be4f9183c63e42784c43d1e11471607891c4a9a31cbca68574788765d1a89bc11d226d45be3df916eaab301a4aac524980ce49228f2c1bd23c9444e0339112a55f1f2cb9983e92d224aba90ec6b7243a0f42bc9c1bf2e7d51f628d803f00f121c6438881700ee001c136494ba54e14548cc894b002a0014a3e579180a247a2bc7c6890a015e3641988b70ea950ae221942aaf171f043b987eeaf13110c8b8578788861f8abc2c6430cd95e0e12791929bb7376c333549d840a5df26edcddb19214fee39993faa7ff4ffc3e84ddb8c6e376a9d8d49d27621702a01c76328055e062a486189bb718946ed577f8666526abbec46108be03a2bbdc20509295de631b866cacab10e4b2a50198cfe4062bbbc72321961b92bbac09b01421592bb9c09d0142187abb8c15d0be25ce42f7576f87ce0a141f6576dae4e5cb2bb5c15707d11d86224847686af0d5c3b0878aaed31f2413d963caecf3e7430f56758e661384b3a5765935e17f44cd57638f4a1e741f3576184ea08babafc84d10251b5636a87a8aebb1f24370575b870e4832bacc5b109755a463e59690aeaf0deca22575587ae1ea2176c2b905d950a63199428aea7427c7d382e921d93da62d38f68ae830b9423b54af899e546a86fc7570e4542563e394aea11f027404f84349513436c544908e9f3b0284ba04f9583c610c27c2cf8521be3e7417490989f0b3e1417282eb1f293e167c282e721295d4633c974f85721c42ba6c2b908295d2e0ec8160a31b01148c65749843e0b7aba3c37d075d5d160ec812502bd5d0e0ed920cae8312ac01b48b58ea222dc45a573f8222053ab26d64d1ba95cf619b82e09b5f36bc687573b87d20f940ef8160a55f01bc01b51c982264dd495791c8ae7316142815737a10e3ce48849011128e4362927c5d1249d5cd615c82f0acbb1f24b9387a898133024b2e573387d25cc609487a8ae5f5c9c1f24daf9ad20ae46d7572d8f9652bab95c37f070200dab93c3852e4d5ca60f08180ae4f0e1c01b5725a1ea44f42099056ab1701a4ac55723a99a0ecc1bf8036ae431f2c2d983870f51481e3e59206ae3f056c1f1571d8f4e0f92817c06b205d5c6e09081230f515c661c383e4ae2f0dd41b98db2ae2b049c2f85179843245e2b89c73123455c4633a823922ea1e4ca0d570f83ca19ba93cd2790ac55c362ce91ecae171e9c2dd45eb8be24e142f55709a31e1582b83c7791e6d5c162548504ae0719d438557018566524415656ff92c61f52af5c6ef29ce1d7c81286410f1611a4af556fd88ce543ab7dd6cf07595be625e8ee6adef18f4a7356f58b3e2012a36c74128d95bce22b938aade3))) (q (ReplayFast.packedGroup 6 0x5b1413d939706f64abc1f483e504aa077c9588160ad8b5f9461c97dd18621cbc61a86750fc22f7c3d897df2e160eb2957c27b0fc25ed41bd91f5048e09541f4811d2d8a4ababf4c9450b7556c634384fb0ece1bccad857e7859a46a2851c7670db53bce779851721455f963789320afc71bcc15857e18e6a5b0e37796c2afbf08c48ba57dd8dd619fc907c739241d5f6e3b3904eafb355c45ef57d7820e08223b0c37b06fa2f7c3b08beeafab04c4a02576daeda00da373c75f0dce1ccc3c2577f8b125dfa4a2c50b0b4e30223dfc7bf12895f4e3e1864d0fe15f462c4858127853e560ee8f94af9f199c2dd85ab231d5f363e087670db937eeb9396129a4b349472682b91bf507d632d81f4af97019407b83190195468623a831d23414aee95d92b4ab2f16a41c181992b2d3f5e7eb845d2a1e125c0ff9402af93169cbe3c7cb02b617c2be2c5a7280a16ec02e93869683169c5a057c3a80a5f0602e85baaf7f1cc41688433085e1e94095913b0e4d437e34390deaf7b1e0c7d757bb8ae22baabdcc86d103e4712358c7390d615ede08f81230c355ed61f89396a42f1cb490b57b3864e09c2b8ec79f2e39410604b8095208144763e39685223a00da850c57b21415ec60768078af5f070407e8832af5b1dd42c487f0af570ce417057a98dee400a45cd165089222e2bd3c27b05593f16bbe87f09f7f3d647df81a71f89487610c857b2439257e4af877e90cf010c17588672389126621f83a909315e9601e80789123217c44857a3822e053abd0d71b028d5e7ea5b82d8af3b076c21593acaf372184ba8c8f10b295d2e301819cadff52dc8e352bba5760d32b73c31d245d58e62e685fea70f04749c355eda80a060c335817b0b7a0fdc0f095ad8252059aabac379082d55660ee819aaa8f07840b25545812e02547b34879842e0b9443c553786422ac21c6c03500660e34256529f837e4a7c0a6510ba1720ef488554bf919e209a3eec7bf07f61f729a6c0fd269952b693382f9045d520e092974aa35b013c8d654678afe12c428453efa7a213c49f6c0112777005c4b653b797f207b45cd536b8a264daa4e4c72d13914d0e33f94669dc315f43aa43c580ce01a41e24ab19dc22ac2993c30b2a3a0aaa96bc6370c3505b60b6811d02c54b160ef81649d5f3abc6cfc78f1b3d3abe75787d0a52715ac2cb528380be098a1abc35708e149d621d83b28d57095c33f83ad0fc21aaa88ec68909fe1b8286bc7a70f4217ba809c77b297e1a5a807d1690b753f5e0fc845b092d3b6e21f8eda9dff16cc2f84eef87de47d276dc3ef272d3b6602f8f9c96cf19149db4b638c1a40b25aec6b7223d2d660e8819b004a4f3215fd327057d2bae07f92d695a301949624acb839a172cb9f4ac78ae6128c2774ac185ba0b641168720954307349a1494f893a143c261481d9daa20744a74a9b8e5a1bec9f64a318ece28c2546c7310df61a049dd49c98d021c8a4c3c3f72a65129e25388ba8baf1d6439144e9933a13a43a38a9b0bae261c1b987b7138a27245464a9b8bf22712546d5470e8d264639b91a2906f03dc03c45d78e8e038406e85d70c9e13a44c586a1130e271441b899093471ebc90045d78e8e175c3168137130e262c4cc89a30d42264441b96a3138920de2fc87af2c2a4802332c1312829175e09b874701ba033c037806d09d227144c3898b0bf21ebc4bb94dd0d42256c4ac820f132e264444b91d30cca480494886270bae011c09a8837107a20fc40b80791dde253c76d4a6d8e7e28c252ec81700f128c60398071274d287634393ee9413188c3a34a038c4e1d1a1ddc7b90e8e0eec4f085f90f8628c24f0d5750e8d0eee3cf83bb09d247c4abd49638f722c0248bc4490e290eee3e283ba8ccb25944608963122e07bc33280ff08f9175e08885a30bad0eee3a3862713a21d1c3d5862713c20eec037806d042227640bd89f186e658e24f0c7470c4e25f24e4d63923e5129e453871487772bac52e874701c203745ac84a70c9e0eec54687a121fa1eac3e087d312b624bc3cf861f0a7a15448d1862713c2280c504975113910eee25387e915d60eec3e087c514ba2d6406e80e10c9e1f843d587a10f3e037c06e8025004e1cd4397873d05b610bc0cd861f0a7a15644f883732a8927c654c8aa109b22a6a253c7ab15d61d1c1dd87c10f8a29745ac87d312b6229c3cf8a6d13e2186430d8a8d0a7a1cd40c284a70fe6111c38a8ac714ee2b4426c8acb0e621cb450e95ed158127c6311862713e12d663a385f9146129b606e80252b720674535c79f0c3253a439a91fa946304dc55e8b0291ef3b9c4d8471586ea105a2edd1d5082d173e3838774894f038406f87150ee90eee3a38aeb14ba1e7c52885f90f82299c1dd862b0c5a295c30c861b151a14f439a8a6d09b2154453543bb95d61d1c52e8a510bf201cc03883bb21a229743e084a7149e29745288aeb0e8e17e43e08a670776038406e807121ae193c50284bd14610eee3e28a450f82299c52885f90f5601bc2ed86b50f9e25642e783bb201d173e3e08a670d6a1f1452287ab11ee0eee2e783bb100923de3f287c114ce1adc03790128bb71f1452287ab16b21fa45ae85db11ee5bfa5aec073077a261c203910a96b34474203898696a703d40f8928300f12cd625e8532961714448a34aeb8f7204dc58c8abd8f3e) (q (ReplayFast.packedGroup 6 0x2cfc3128a00a567026c04f92b2b08312f49d0583f8f461c9ac1ec24f06dd60ee58e862513dd60e621c908ea7474ba49d155118142027ca8858378f4647c2c1ac44108722732c19c59f2bf160c604f809d070646a2c16d82d282d60be39994e8a82f2624a0b582d88ae0d6c4e6582b81b2035c4e68470a00b1e848025037a06e27eac14c09f013a119cae75827834e07ca370c7c90dc1505ea0b93dd1399505e04f809d282d4f7622093dc8dc309ec37087a507c922ce04f809d1165262604f809d07ea2624a0bc43908654ba604f809d0876505a4a8c95125d246ea51fca3f170a0ae456a50a38f821a1c85158258e6a158a921c4db24862df2b19c7c12c65516ea6f948d12461e4ca2d58238f5e607ac10c0330b6a556630f95590c31607e97c94deb0336064c0ece0d3037189c64e58198c4a188c64f4cb19962189c3128e36b02f10f4c0b82cd2cd5605e01b81992cc518d62a486350c31605604f80a126bd604e342824b16f96046221824f0619603e32292f6b01b0ddc0998396b0171bcc8c856af85e65abc34e58098a7a5c0ac03c107292160162a5872086230c444e658038b061862c00d22902a155ae48e956b0f2e1a6a10dc21504360e52bffc7b124e65742bfec79707295fee46888f8afef046461952eba5d62b1abf9c7012fdb0d7c8af57e985a250ca911d2230d2d5f662b68594a2ff15b48bf8ac6af1b19ccafc53c781e64f1c563573f83965cfabc1c0f928f95c463d893fead8b192c9ce561daefe1e12ae2c2010cdd253e024894eab731f241f6551f86ea521e15c841aa7bf1cc4945c6870e453da68618ffd077a443a4d6c6790e82521a4d4c1d703a256e24a2c42d21de591248ac91311291d8620493dc896f1a1c3b3872282335f9461c81191ed25f8461b97dd18621f043598915186a1a1c3b393c313522edc4a28bfd0ec2110c3f787ed081e0f1c1e697d10f525f3437284b70bba1bcc2804945986a1d9c35997dd18625f8461b81192fca30e47b486870e460adc4d48bb7143a2fbc3e083f507fe1fbc5e784472a3e5f623b0c915186a1d9c35997dd18625f8461b81192fca30e47b486870e460adc4d48bb7143a2fbc239876107e226b45ef93df11751d8648a8c350ece1accbee8c312fc230dc08c97e518721a1c4d48bb7143a2fbc5e7840f04f65f343798c0d2516256c3ea87d1128a1e3c3b0528b922a30d43b386b32fba30c4bf08c3702325f9461c8f690d0e1c8c15b89a9176e28745f78375112e229c94b841b035a2e7a4d6c3f1049e2f7c9b187b1251526a64d489ad1be62f3c1f883ff17be2ff43d883490fa225844b2880b1182162c8b3877d08ee070407e857108965e329b1c44922ca11dc15b95c4a0bf226cbea8396922b5f7461897e51872046448a83f507fe5fec5e74915afba30c4bf28c3902323da43e0891507e22f3cb888bb7179e19d49fe8bef135e1ebc60d8bcf2f8a169c2f884fb0ec126be33a97f70fa124565fe8c3917be103c3d887d10fc6256c221843b114e2edc58f8bee8233046482f8c388c4318849b085f48c2312dc30885568233046461a8915179e26bc5ef86870f820dec3d48f690ece4f0c3f787ed08de5f4430894e30c9d26be48a8bcf1ed2046461a87670d0e1c8cbf08c372fda1ec415b87d112b6220c453916517de0b448c98bb70462458a48ac119186a1d9c3438f690e460adcbee8c310f8224545ef97d906e637cc4ad8bb7114e0b44b628bee922b046461a87670d0e3da439182b72fba30c46f98bb705a22fbc48a844726a622a48e697f2922b09ec3b3868726c60f8a3b0cc0d122a256c3ea89af124622743b049af8d2e12f4bf44915923a225c34b961d252d046608c89af179d046648a8bb72f0604624d7c1192fba30c44d797fb8cea2f7cbec87b106e65fe64ad8959291a201444b8177897a47ba08cd7dd186219d45f78119179e05dc5ef97d90f625fde4ad89592e175234558c4bd22e505debee8c310f822ac413d970b29be12f40bb97f587ca0fa40ef973329c60582b85d4df097a5c2abf9c95d0ec14d8e3e086dd0dca1fd437985e50b0a07849b157f1888211749ee4ab182322f3c5f78923124222744b08761a52e1f4409887af280a306a08cc915176e04645ef837b2855046648a8bb708862fbcbee8c310cea3da435997f11242537c34c823100960eb408c91a317f904661bc87b108921f444ad895912ca229c4a6889f11824594aba84a107821d8418c821902322ac2bf8c7b12fdf25843e857eb88ae124248ac915097a5faabf6d3e117f95fae5cf97df8c4a281461249af88ce572248ad7dd1862537c48d89150cea26bc5f782b90e2214f45cf8625184a4abe2d485bd1b4f187c7b98618935f5f7461889af0e8e2e7c3128c250b5228142de84cb09ba5964a47813d1b4e2f3a7b4c73d176e5f74618872f2fbe2fbc5cf92af097a30d44d787472fca30e46d3948d0c4a2f3c3d78c2506fa306c2d785bd028a04f47b457dfa55e12f439e8bb70e5e30d4bee8c310f820ae4bef97e518715f7ea4694df2b1a1e4c48d873f24f65b163f7844708294abe39e8bb72fc230dcbee8c310f825f9461c92af1be62f3c1f883ff17be2ff43d8939786921f444b08965101623043be92b188ee2a7e39f8a9ea55f5f7461897e518721cf45db92af1be62f3a957c73d0fc25f743e089af0e8e) (ReplayFast.packedGroup 6 0x48840e881d51d8a3d047a78095064e01ea91ec0f931a90efe35983bf1ea648f476298c3077e3d4c0728503284251a291ed85f30f23d1c19382691e9e638491e585f8d660efc7a980e530be636e7a898d9a7263d72c2fc03f31b54da603c800909e1254e2869368877f3d5c2b683bf1e7e07647a08095037661e47a3806903a63d0c07e81df1e9e0c9c06588fd03c23d6c7ac85c924310efe7ac8f570ada61e47a385cd077e3d0c91081d103aa3b147a08f4f01f2254a1dfcf570a2615b407e8663077e5d4442443bfb0f23d1cc2f83bf31b1638691492b6b1b761e47a380690376490404a8f4103b2076cc6d58dfa96e0b82c6ed8791e8e06ec0f081e31e7e5526aa48f4eb1b74b4c7a758d9877a3d3a9bcc2e10aae10449bc58d781ee63521dfc1bb03be076c0f18f3f28b20efc7ad523d83be076c91e8f3eb12b62547a758d5a4423b12c69d8d11e9561e6c3c8f5ca47b48f47a058d185163d32c67c5cb1eb1633607c8ad0b197517c30858c98b0e1422c63c1df02cd4bd608592f4b18b15ac24f8542b18714b47ae58c1851a125ac5fc2911e9962f61528f4cb177104c0c949379ebe1de42b880ff0d660c5c07385c509f624dc79f80670396004c7a383351e9252cc48587528027072c03383bd108a497c9409285002609ca422c00d001e21128d5c77901fe0c5c19d83371e8e3d24c418f4524c246acc4f493789fe24da414c779105162e6343945eae631fac7ad5227824e5cc22f0c1091d8a00f47ab80eb01a203242b5856d0ade15c47aa8f531eb63d7c25885e52c76519c28585e10dae0edc7a3826b244e01e2c5bc56b0ada15bc7aa8f531eb661aca3352cd8b8a3d0c7ac817b0cc617947ad856f038618ba95dc31905ca4aec96692a0b15362a476258b58d8e3d72c59c5e51eb54ab62b792acb1633d341428f44b15f1c1c1705881b1023d12c56c06d021203a292ccf5b31363d6ca3788d1010603ac277801100123d3403c83d3079e20547a392591e9d61d60e0831d11bd5ece04b832324bd020e04197b32e5f05c47a640839eae05cc0ad806f0ada15ac2b88f531eaa3d7c05084b128ce4644c3a87c90dae020cb9757b383060f4c7a38ec502b60edc05d85691eb2060c1eb83cb079e3d3c7ab856d0a3e3d4c95b96a110221acc91c97b2b15709ac91392b6b0eb15a4050856d0ade15c47a98f5b1ebe12c4280808926e15f667a683d31e8d51262569448a60707840b05221b0ea3d7246cc215063615b403580ff0b12160c7ad8f55013223647a181c30cb6237c47398a12fb1236604c856d00d6628491088d924ba487c92f826b039a07241db8f3f26063d02910d2211eb962a6c508f4b01fe00f403c881111a261ec7af85890b063d6c7aa989b158d48862518573158e13c49108f5f0d6e0a547a352218b8a62a4a778f3f03a64882a77c5cd1eb14886083816f29060594a778f41076e0ccc19f8339067a3d2c7a78f491e8e3d5c07f8219244162a62c4989b1eb5629e07c8078b14b0c747a758a39e960a8c7a658a18a263d62c4fc2e5069d62761e98f4cb13717247ac5899ad423d4ac4bc5810c2162561e68f4cb12701a4419896d11ca005c2a3474d884e03544b7833705ea24cc1b787070eda1ddc3a68f5ea28b025c8a258919e92623ea1c8f40b1076224c41588d8d6e15ec92e928509e2622e00b83d0b11303fc19485152141621e1728938b10b15b47ab54378c2a46ca90ac31b00d225b4418952d242a084c10c890b1e8a0b8c7a4874f12de50dc8e38707084e5892c41cec531030a747a6587f921623ba45bc8b70ea5494e001800f24a517860b385e1024e1b4a969d2d31e7d61f643d8f4cb0f73d2c18f80ff0a2a42847a3987b050a3d32c3dcf4b0a2a15b407f8f45007a01e440d88f115d561e61498f4caa5f3d642898f56a8df3d3490ec1731d8a3c9e28b8f5890f706ec43d8f43262e05c409281651e8207240e38f5b1e9e1214a37487b837606f40e181c11e823d6c7a79745287a05cc2e285e51d8a3d647a9851710f6497440a952e90f750f42f28f271e925d1443d921d1e8e0cec142828b080e3d147a58471042e0b9420892a0a43b50f42f28f271e923d4cba281731d8a3d6428b85c5243a4ef63f58f5ea43b48748dc8009277961de1e88f52b0eb0aa47a64937865615c428085030b8a17943598f5b1eb2073c3a9921911fa24da7ddc0ff0ae21de42cc46c38d863eeac39c5291e6145463e2846708761fbc3ac96289e4361cc8a88f20b0e714342888f32b0e3021429d586f8e6e0d7cc08586dabb25804c33586b8bba178c1135869843a0ad2c33c6730d7907c607a81f0a0cb10f483258658bd21ea2a04d7272811618e2d78b5aa65f03e49979292b0c303ec938585f837e17340a9585d8c824e72a61c0ed2985616e949870911d223842a1539b838a466491f885f029e4e6c0c8585981f2147c997859aa35323548899079802a13ba832d1a903b610ba335c1fb0cd53f967f2907920c9615e095819ab0ab5b3c1d858538a2a14347924a2f8b4e28bac28d5bf05020abac1ec0d9019a0ac4c1e82b2b09f0fcc9ec584d8142027c9ae584b8142027c04e84370f4e187ac24c2b9069222e280cc73920313dde39c9848941f283c51f8f769f7f45ac8ea91649edb026c04f8f6c891f123c7df584989b65dd2c23c2312685611626a93a0b087))))) (q (q (q (ReplayFast.packedGroup 6 0x17a47af925f24ba043c0188f550d9e0b8420891bb1eb616147a986b7094654bc27846cf9eaa15a404a80b900d220cc47287070a8a18347ad85851ea6128c2a145458ad215122f4c569021e00c42c385890b063d4c7ad8f550c1a46ec25186ce82e71b647a38069024a3d0404a81270172043c0188447038e05cc79693bb247e17a42b485870b12160c4198f531eb63d54472860d2376128c2098ee10a8d17a69dd923f02e63cb40928f41038e111c36c8f47012a04a409380b9006217a435986d31ea645e47a48aa10e361c1c38e8f5b1eaa15e43069892a2f3071c05c810f00660864209914524c2064c2b9886d0c063d5493185570e0e0b1238dcaa10e364da22f4d3bb247e05cc79681251e82071c22386d91e8e04a4093810f006600c4b9685e922f23d54baf8aa1231e3d2430198baa2f300cc0b985e91e5a04947a081c70db23d1c09381292e5a4eec91f8447021e00c48bc8aa11e92104c3058192a2f301a438387e50f521c6c8bc45e982e63cb40928f41012a02e40e386d91e8e01a4019812702525cb441988e5277648fc223810f00623d6cbcb8f550c1a46ec2098f4915421c6c38387a90a8e128c7a985e931915e5e7a08ee52ebf01a4383871d22f345e47a4572dae5a3d6c2bc85751ea63d54a55d8c929566192b96d469310a3d4aa34c5e531914eee0b98f2d024a3d040e386d91e8e01a404a8129024e02e4065919b1eb63d5c2b6856b1ea63d542f286d328cd4eae38c93698fca1ea28cdc56f1ead05ce0b98f2da47a3d5a770c70715423d220b9cf5f024a3d040e386d91e8e01a404a80b9233651a4065925f11fa49740b985c51dc23d4c35b93bb09e93b862e281251e82071c2f28f5b1eb248647ab4173824a3d0404a80b9038e1b647a3806928d220cc4728831121600cc0b98f5b1dc21adc7a98f5d28ce14147aa85291eae183479d8f509dc302e477087071e5905cea348033272a3d4c7a686d91e8e1adc03481251e82025405c81c724be205492e93ab2a8e05cc90e93691d894eae36c8f470d6e04947a080950172071c9d55469824e04942be857b0aee3d6c7a98f55236e519a8cdc7c123353cb60928f41038e111c36c8f47024e02e40188f2ca3371acc7af81251e82071c22386d91e8e04a409380b900621ea43438f2d95423d24a8d914495430b84a9382da8db36274094812700620a045508f530da31b4436c87a8954304a4093803105020bd47af98bf1d8a3d5c4a8d8d130f51b3e2a38411315d030e920803d316102e618b80c30d9e3d7c01880b912a21d9c1404951817263447a5831d312924ce019803121fe1b5c38c838712651b3e36780b892675cb4c64485588563d0236ac72f2785030e05c80c31ebe1b3e18f98d2818702e418b810f0062030c2c385890b063d5c7a98f5b1eaa1b3c14083b731421b5479f85d11542466c56346d5806202e418b86cf0502049409483e107ba3d3cbcb94688d9f1dc4061c0b9062e00940158031037603a406182e11e920c647a598b506c30dac3ba40c380560c5c01281bb01d202e4019801f0062596406182f505021dd41b58467314a3d2a17ac6cf0da9030e019802b004a007cb2c841101720c5c0878031025216dc0968f3f0aae3d047aa80c30d661b5c7a980c912a25cc2064d5271e5a10da061c28108ce54a4ae740b981720c5c0878033003e0094015803103763d1c194832706360c847af8f4f1e963d247ab80c322ee62b47a18ec505ea1044b2c842b083e3d041b082db12660d4c7a287eb0eea00f47ad865b019216dc2ab8f55256a5d7c8dd40c981921b4c7a9851525950d867a383271e9e0ca47af97311e8e0c847a483291ebe1c747aa8707064e3d3c17a842b1e821044064810f0c1a46ec42a88e50a890bd67a3831b1e9606ec0158317018662b476283271e9e00948bb8f4301d23d5c1908f4906523d7c06480b9006600c417091c70e360d8423883872e5a1facc7187671eb604a4c648f3f2f323d4a061cf4706523d7c2c18f550b0e3d4c25185891eb60c847a4831b1e960c9c7a780c3017e0c5c08780310eda0b6c17082f5082210ac7a28f41042a46ec42787fd007a6352c71c7e70e361ea2c6ec8fd0c6152ae2c187192955628e06281cf10f60f3c7a757518a16195c2b7923d2ea1617e40d88f112ad4cb603286570ade48f446f932ca55b070c9565755807e4b2aa8dc5711ead51a61918f48a73715c4195925ea6d715b49b552f3870e04a4baa529f81ea01e2889d11309dd49f6254951a8d973d1c3658f5c9fcf1fac7a741bbb1aa06ec7ab83bf8a3e3d620ddcf57247a06ec2b78f5b077e637476243bf9eb261e47a38f57037615bc7ad81e31e9e078479f83bd03ae3d0c0ee9459247a198c9cd929e83773d5c0dd94691e860efc7a781df03b6078c79f94591eb6196c7ac85cb029e23fe42488ff0bfd0efe7ab923d077e3f9c762927d28d23d0cc3c8f4700d206ec19380cb10be4bcc79f81e11eb6196c0fb939b88ea628a979d8791e8e3d5c91e927d03760c9c979527d9eae48f4c3c8f47012a02fc7a081d903b6077479f8f4f1eb6633c0094fe79eae48f4c3c8f4727360254001800d1e8207640ed8f3f1e9e3f9c93e539ba8d23d0c7ab923d077e61e47a381bb31ba01ec7ad83271e9e077c0ed8f3f1e82516495b881703524e6aa34cf57247a0efcc3c8f470376) (q (ReplayFast.packedGroup 6 0x54428481730c223b1491e85030a16171479f810f0c6363840a74611806605444454155a47a00cc0a8850302e63cfc0e6856f02aa630c762415580660544281850b0a1217140b98f3f0172043c0a788d52332000c52e415182e63cfc05c810f0ad216142bf8f5b1eaa3d5c0e68099247a23540b98f3f0b0a633c7ad40bb82e63cfc05c810f017615a42c2857f1eb63d547ab81cd013248f4c679280817700cc05d94050a0102ee28581512332205c9108ec501763d1c0aa8f4b0a8b635c95b420f82e600c42b8856f1ebe3d6c87f8933070e50dc308812e82ab00ac0dd8155065e4b74a8d820f1ead02ee9108ec502a2466440b8847243e142c05c86310a8a3d2c05d81548a8b142c05c854500f118c641b8545800e09aa0a8c1731e7e18c406381c51e8204ac09685451e8e054438d8f5682a305cc79f810f0b8a054238dc1551e9602e401985090d661b4c1388f5f10ea1de445b4545816e1512318c1731e7e043c0a64547a4a625aa0aac1731e7e019c05c810f0066151c1978331065a3d1c7a78f490396025c0aa8f2d24bd151e0b98f3f0172043c0198025005606ec07498ad01d6042c7628f43037e05349249199012a000c40b8f4100f204ac09686ce8a8b05cc79f810f006607340df81c51eb63d0c7a09221278a04ac76286d10a12140c2e2850b30024ada1b0d8d11e8d083e2b58f5f1eaa1b5c499836082ab210c9428155266a3eaa0c9c2810a120edc2e2950682e702e40878033024a049c0948f41012a05cc2a285471ebe0ccc19f8339067a3d2c7a78f491e8e635c20980690e36064c7a994691eb652ac7aa91bb0aea48d20c9c1730a8e3d7c1998f4b024a3d0419f8f4f06723d2420998d70a8a043c7a68f5d05523b14107921d02e24adc7a18811102e11d4425885f03ee188c0c9420f82e6151c7af833d1e8e18c419c8f4901a60ccc7a58f5d067e3d3c9718f4d076e04947a0841331ae06ec0b2829f1e8a21e423984752716083c7a1463182e6151c7af833d1e8e01a40928f41067e3d3c19c8f49082608641998f4b31ae151407380950172043c019886d250a498c426925f058a064c2b987070c611c6e0b985471ebe0cf47a383391e9208641998f4b31ae0cfc7a780e7024a3d04094812701721acc3698f5322f2214c136454782e6151c7a5832d065e3d247a3871b10da2394359926091cb1c6c43681730a8e3d2c1978f47065a3d2410c987702e6151c7a581250662049c39f80e7006614248db93d28e3704947a081730a8e3d2c1988f4f065a3d24209832f1e8e08642a280e70172043c0199263109a0b140c987070e1218c630185571ea9151e2a38f47024a3d040b9833b1e9e0cd47a4841301a606ec318847308ea3d0c9a58f4c8c63635c43c98b08a8f635c2a2817301ce04947a080950066151c7ad857d0c623b143aa8f530e361acc445d8c30a051c6ec6b871a8eab635c35b871baa5a6202318c54500d204947a08095017220c490f86311ea60f4436cc007248118c62a281251e82025405c817301ce04a409380330c621b3e28589671eb918c603d8ad10d6600fcc6d4547aa36635cc6a854500d204947a080950172497c0b980e70066151c7a98f273119151e2f285090a021acc285807a8a8b05cc07380d3024a3d040948127017200cc012802b016e07240e38f5b1e9e4dc4910833b1ebe3b147a385471ea63c9c8504173824a3d040948127006615143188f5302e607247ad85478bca1c6a0b9c02b004a06ec2a280e90d9e3d0ca3a85471ebe4bd47a587790ae203ac0b98f4f0db23d1c0928f41012a222c90a46cf8a8e3d7ca8d81251e8206f444586cf1eaa151c7af802b004a06ec2a280e901d61b647a38069012a02e408780330062032c418923f121645143aa8f490e0e4de2445c6311ea61b3c7aa8545024a3d0404a8127017200cc35994670a063d748db93930a5a3d647ad8f511eae4cb476246318a8e3d7c01580250376151407480eb0db23d1c0928f4101721adc2bd86308d9f151c7af802b004a06ec2a280e901d61b647a381251e8202e42bb86cf1ea61adc318c88b1e8606f4318488b81d64884a3a882bb142428476246cf8a8a04a409380330d9e1c6e28487c10f521b047ae46cf8a8e3d7c2bb802b004a06ec2a280e901d61b647a38069024a3d0404a8127017217148db8f5b03921834c6e80ca8c6354bc9f74547805600940dd854501d203ac0b98f4f0db23d1c03481251e82025409481270172043c01980310fce1fac3d48f5b03921b3c7aa85752952183406588311066222c91f88fd243e23948dd8631082217142a382e11e92451497186b3076e1dd4238877708e60d641a88f4a8a8f1c1c34385473192128c7a946cf8e323b922f4c3cf1e99151636c8f471e5a17a47a4856900d204947a0809501721b3c7a985850afe161c7ad8f551ebe07243068709106623942a246cf9eae1b647a38f2d0bd23d242b48069024a3d0404a80b90d9e3d7c2c485831eb63d540e4860d10551b3e10c8569024a3d0405c83d10d6e21d48a288db03921c6c7ad84a30b023d522f4c56902e63d3c05c85e91e9a0f3c43d45e98ad21b647a38069024a3d0404a80b9019620c492f8833247e487c92e88e50bd23d7c367857f1ea63d5c35b988b0e3715a4c5084f08d9f04947a08095017215a436c8f4700d2032c91f883311ca) (ReplayFast.packedGroup 6 0x3d542bf98d88db31c247a4809f1eae064c7a9807302e606ec49986d90a06518407485011e9e0ce449b46d99266064c7a9857f1eaa02643a885050d661b623a8c5c502e661e47a3831b31ae4884762806511b2064c7a9857f1eaa026441989111eae16147ad92191eb11c267ab88d903263d4c0b998791e8e0c6c9108ec531ae019404b91452966497c359890b102a5e0c7a884a912665084a898f551ebe1c243bc87509267488476281730a161b2a472c1bf1e851b6646c817330f23d1c18d92211d8a635c03286d912d923667ab919b1eb605ccc3c8f470636635c9108ec511b2173c7a781931ea601cc2b8856b1ebe3d54050937091b3064c7a980130376239446c816091cb064c7a980130376020c0b388d98bca466c7ad41939eae138c0b998791e8e0c6c9108ec531ae06ecc4481930a2a15b47af87f90d663d7446c8f49013e0ce4074806f1e7e24cc472809912ea3d543808fae9267072c4a88f4e91b361e47a392211d8a05ccc448f5f09c6064c46c8f4f067e24cc4a88f3f271a02747a081c92e6125460e69730926761e47a380970ada4884762851502e60c6cc6b88e580ca239246cd8791e8e086404b856d24423b1428a81730636635c03288d911cb237c47248d98ada4884762851502e661e47a3831b31ae2364c5548e590224ada46cc1cb1e7e05ccc3c8f470636635c1db987c9117222c7a648b78632627a445d8a3039a3cfa0b9c1731e9521c628a98a69057146c997849f314e1d0440888c30a851d5603980e9005e140a3a6d8b31e7d15162b681bf0a2617342a280112351151628985448b2f066c7a04545837e173488943358ada143498341939ea63d1c19a8f4503263d7cc4498d4866b48f4c418f5f0b0616247aa8f5b31424884c4d8ec5158e236c40d92b683270d0446c98a882ab63447ac851f0b0a01c403281bb1e96165c28485e530d63cfc2a28811102a20fc19a81931e8202740aa80e8866b48f419d8335067a3d3c7a48f5f0396025c9cd459789523d4401f84b11eaa3d6428f8585247a01e499787791eba3d7c19e85968e370fe424b46cfa5863d6a0aac6cf1e963d341428f451032224c408887700261c6c7a7874d1e7e0f4c496815503823d0a3a6c81110ee1c6c7a782851e8a2064449883f01aa072c0aa83b707aa0f240a985c50b9a62620aac0eb01a605541408e33316e3d24a3a8fd31e851c6e06982851e8a03ac0dd83cd050238cc10992bb1e911b3ec58803d01d601e2365d8d7259118467a8803f0a3e214c9978f55103623c4408883f0a3e0c6cc6b80132842519c2e297511eb6179479f85cf1e9e214c308814f22765162308c0c7106d173e79f81cb25a5165e40d88f11022230c2b593931ea200fc997849f15d6150c3bb85cf1ebd0d4634086ae843b070403d420f895261ca0b9d8bd1eb905560328e33043a3d247a28097064600f492040b9a9423d0205bc1c3295101ee23a81f6802700cc03d8f53016e3d04095812d002615a42bd85790ae63d7c7ad8f550c2a4eac2ab40139eae01ec7a998a102aa3d7c1078f5b24423b140b98f3f0172019c2cb80131e5a0d44365882c82ab3d5c03d8f5302aa3d1c79680b9244220aa009c59702aa3d1c03d8f5302e63cfc05c8f2d0c223d7c35b80131e9e0cc47a591ab1ead18462cb81551e8e05cc79f80b9021e0cfc19c8f4f1e92072c1de92c082ab05cc79f807b1ea653bc308832f1e96635c0b98f3f06763d3c0e583351e92025c05c81548c23083c7ad80b71e8204b409581731e7e02e408780311e5a165c3088f5f05ea0d4414083b725021b2e0e58fe68c233d5cc5f8ec500f625447a9459780f63d4c0b994ef1e7d083e1078587b0f23d1a107cf2d041d0d4605b8f41006600c404b80991e920d447aa44f58e3a5eaa107c1731e7e073403d8f530ba202dc7a080b9006600c40a886b71ebe083c04b80991e923d5419c83518b061c7417081990aad083e0b98f3f0172073403d8f530ba2055608788d482a34f449f684f4816f02dc7af98791e8e05cc79f81c5012a01ec7a980b9021e3cb47ab856d249e49240aa8f5a817711fc3f140b79e5a01ec7a9857b30f23d1c0b98f3f038a025403380b91062487c05b8f4b0eaa0f4436c8ec4816f05cc79f98791e8e3d3403d8f530af6071405c809500ce20c490f86b7052e548c7a2407b82a21b2c9108ec502a21acc05d83b702e63cfc01983bd00f63d3c7a680b7039a06fc0e28f5b1e863d042c28485025604b4a1c8f4924c248e440886cf256d01ee019802b004a007c0b98f3f01760ef47a780b902a21acc10792211d8a165c1db81bb1e9a0d447a5848308e259647ab923d00ce45147a494391e8204bc04a85b312da01ec41882150a16242c7a2874d0a010d460b98f3f24423b1410781510d6602e4087803331ae0d442c388712332053c2e285010a16494c03d43518172635c10781510d6645147a481731e7e02ec1de8f4f076e3d7c308921506a20254239988e8c233d7c3bc8f5686a3635c90a8351001e5554447459786620cdc7a58f4931ae4512107c569017605cc79f8f570ad615c42b78f551ebe3d6c1078f4702ab0ef47f341519eae00cc0a885030a1605cc79f8025005648f40aa8f5b0c223b1438d80c7037e072c7a18f4f22ee3d2c7ae85291ea251f440d88f10b2e214e3bc93bc906f48f42cb471b8066))) (q (ReplayFast.packedGroup 6 0x1d467458e091cd51d3666b8e8e8db300cc01181468daf0284038833d2b991b3e0508581293105360a68f9f1f0e0b947cb46cb8fc21242357c1dd241918461c1975a8bd313442b345e1a8be155a2e9c79f0f4e0f9a2e7c4eb21cd165e790851b1e55161e33990128aff6174ae280e88a8f12f4c0f44f386ea08e4a8f82b920ee06ac1cc44c98b4e4fd2241d30f07290f663a0877a87271e5c33884db16fa0e4c2e043d78e761aba1e5c73f13910efe39682d709924dfa1b0c85103210ba601b868f05ae09b2138c1452c2202e2136c5512705096e12d8145076509ae05980d3237e0b6a10bd6d3006d07c63d2879d07c906ee1f190672b9e1f2ca4141938e76094c9a141738ade073c46f4171823e06720aac1b1234105360a690e105d2426a0a6c2eb05ce425a061c0fd2721005e21f8eee8027161c7a6801306363d2c1528f5c8027004c06380171e7e05cc07592211d8a546c7ab8f5f0ade030c7ad8f470fd65522061d8851ea64884762856f0ae23d6c7af86d702a902e61be92748027005c79f80c311ca030c00b8f3f039a3d6c0a681f11e8e02e40c9801307b205c47a9817328ea4884762987b277905c60b99475002e3cfc0e68f5b038a3d049108ec502aa4f14368401382e6030c0b8881110ee005c79f81c51e8205340f88f470172064c7a580eb01a648847628013037652847a498b1042e4aea061c14d03e23d1c05c817301d648847628065018502e60098097012a02e47a441f1829a005c79f817301d64884762826b08e609b440b827110be3d0c0df81f10c4e07da136c17301d64884762807702e2000c1364271890a3d32135c26b1e960534138826d02e2206c4788173002e3cfc0df8f4328ea07347ad814d06c2214c41b436182e6005c79f81bf1e8651d491083bf1d8905c60b980171e7e06fc7a1817128e909b61358f4b002e3cfc0b980eb01aa4884762806511be497c920958b10224a1400385c5256e09b428584eb0d66141c7a94271802e3cfc0b980eb24423b1404b8095017a3d247a085d3245509ae0a680171e7e05cc07592211d8a042c7a181bf24563d341db84830326025c04a98908327005c79f817302163d0c0df8f5701d64884762806511be1d420a6c0171e9e05cc07592211d8a61e42e78f468107053491492b4802f09c41b08f470796005c19384671e9d005e1b08f47032648e413883b725c63d240b980170796020c3e583d702163d0c07592211d8a01949cc826b1e8a003c14b88df20ce06f442a43d79eae020c2b6856f31663d4a1e5c3611e8e064c91c8271076e4b8c7a4890d02e6005c0858f431eae020c2e280eb24423b14a4a8f45042a4e647c685e1018a0ca47a78f5f0fd63d6c32d862e86c36274138c01706c2064c4868173002e042c7a18f57010617141388f530bca3d647ad81c3243109c60c988d102e6005c0858f431eae020c2e280eb24423b1400985150ada46e456384f31ebe3d543598f5d2f7a3d24190902f038621ec3674193902205cc7ab817181d648843a68ec4802f3d649108ec5002e147c7ab40178106005c7a985e51eb63d649108ec51e9605cc07586cb11d63d5c2b786570b29005e04185c503262044468952f1e9605c47a3831b244205cc91c80131eae04342b684ef002e09ac1db93171e99064e9108ec502e603ac7ac8517256d05c60b9922100263d34496810c8107004c0dd81672fb209c47a581931ea6004c0dd816702c2020c1db817301d64884762806504ca0c6c1e586b71ebe3d5c086851502e24adc365881124724964135800f0fd61f1492f8f4f20ce071c2cb43cb84e23d2c18d92211d8a064c7a980130376059c0b0808302e603aca3787f884e3004c0dd816704e217a47a7427182e6004c0dd8167076e03ac9108ec504e23d1c19393991e8a0a6c7ae4271802606ecc4e816683273d5c7ac80130376059c0b08083076e05cc07580d524423b1428f81931e96042c7a1818305160f3c1eb83cb1e8e3d3cb50832703821acc2a34193a442004c0dd816102e60d04b97810c82e705ccc6b81931ea623642bf82710b0a222c7ad427183263d4c0b998791e8e15fc1388f3f03963d3c0dd81c51e82027403981cd1eb64dc47af8f5d1eae1de4a308f490636635c36c88191126627c7a6829f1e8909c63088f5711b2064c7a9807302e661e47a3831b24423b1400981bb02ce0edc36c881124724b8c13582711e92001c359809f28ce4ce40748f551ea20ce44158f5e8db318447ab81931ea64884762817331ae5e0c95b8f510a1612a428046119eae064c7a9807324423b140b998791e8e635c0dd86d91e9e51847a486110d66498491c875190221d369a38f588c231b647a7857f1eae064c7a992211d8a05ccc3c8f4731ae1d3479f81cd1eb63d6428f92b71eba4e4c308474d9eae23640c98f5302e6635c9108ec50bca3d647ad851f0cae1b2c384c8eb0b291b662bf81931ea6072c0e7874c8aff3d5c46c81931ea601cc0b998791e8e0c6c9108ec531ae004c0dd87091e921b647a8803f0a365e0c56892531022026400786b3247224347aa946704d615fc1db94611e9e0ef47a68f3f02be4c5c96646d98e123d2404f8f5711b2064c7a9807302e661e47a3831b24423b14c6b8065037612a436c925f01323d542bf946101d23d3c19c87510d6624dc929850b23211d460c98f530132) (q (ReplayFast.packedGroup 6 0x58a1e8c0ef304d0cd60a3805d14090ca60e297a283f307e424b4215842a0f4443a88db0d6e15ec19a91151e523e94194850b09e2128c4474f29842a0f4491c8811008621c4789912f2f720a9c87c4329842a0f4443a88db0d6e0cd488a8329111f156c8914329842a0f4443a88db0d6e44fc942888f11e221b4194857b00d6128c9638f291e2643e4a8e80ff24de3eec7f8896d03d241ca89fc21507a221d446d86b7012602647d29123224a0cd42ad91149fe346740b78fcf1ff2011c08887fa9e531adca91887511b624f478982a7225d3c8607895569e3f0ce438e93e49e3b1e7c7f845978b2e3c8428b85130a1e3c7a2cbc5971e3a147428c8f289e3b44fc28f8f1c8b2f165c8a05119aaca4462996c73909a6157a98fd59118054c5e0a194048e930d143a4877ca61f1cfcb2053078dfe5a9287ec7a70f3e590c30990fca5f30fd48bc52f592b6229caba45f58b4e17d296ec7b929a54b4e323939ca59b1bcc29d52c38a764ce429c52c1830a187a63dc8db0669194e63d8652a57709f411752b58ce21a5a94ac4c70b754a0613c827b0ee949d61f283e729fa03226cac7c52c0a0e0c233950a98f7199c31b8d950c4a31ea930d70f0b154966a4287d0a4a719fc5be524f8a1a48a2924c4d30df64efa91fc6fb1eb148f613d958ea46b0f0449c9164a45b16ac36c96d0a457041493c52298ce61ae2910c0af24f1165e2cb914aa43b1e9c1c1838503365d9a90cc7ad1dce12f4aec895b22e6256290ac6490c3a18640ed879f0fe9483607486470eda187430c93ad0f3e1e8cb2195210fea50e439452098f8a5cea8ddc6870d160b8282cd61d0f1917b62d49023280a18cca1493b52f86047ca3c84ab0bda19a4916936120b20e0cb099420a37312f426d94df19ed46de2f8811d0bd546ae16b822e87330dd41cc51a986760a028d0c2192a6d466e202918290f7117443d51799eae1fc25b5c45507062daa8a2c4571eae590a889c6452bd10d463968350a1ff111c48250e788725faa870c379129942863229862a137011426194bf014d425e11c891d112e5ff434c505f84da1e8c5bf502f8a7a1c3a1fec3fd263525de2fc8976a02712f4c114fe7a62a4d724a5c56d12953f4e0df81f29f571b6434891cb0042051a3cdc6730f661e6a7c3c5a90aa2369c2e04f5f8aa2369a135c68104da1ce41a894d1043e015c17e826a9ebb5df4be994029eb71f0432087710fd93d6626986b09eaf124c248977f0fdd21462c088509513028c1738a889eab4e942804f5386764dda7a8c0d327513d3e37887be9e9b1d648274f4b820e535232cc5790cb2172427797fb0bfd3d263e087f09e8f4c7c3f84f4583be0cec2384f438aea51c27a0c0650636490279fc1d5041a034c2384f2d819a035c1064f2b84ea481a793c2b92ccd3bbe09195769dcb6304ac74ee183fe4822762c3f904f21164b8f49e98806050c2de87a70b5616b4c2a44158e1a27a420a4cd786f65d5cb6e41d1823e07440ce4b1da74a141258dc7270ab60c4a4bdc72f12f52bae97c869e94bb00d416c82df06723c6a4bac55126f925ae347826c92a310ac7cd493783c64092499c73105a210f4189492d8eb21fba488c3f507cd1d760ac8383299d0d8e39b83630f191d6e3ae875a921b110cb91482b89ba17023a8c43f28250fce21f8edb00b63bba09fc37b07e604fc1d8474d8b4e5014be485bb028204ec27f8dfa882f105c3d688e51d161ec46ea87af1cce09ec08c83f92e3d105e47284171a6e1eb4745874d0f623754b208e890f5e399c13d8df31b1e20ac612441791ca1ec46ea87af1cce119c70688551b1e105c45d88970ea1105e472874d0f6237548278e3708ce38343c98447121a105c23c81a919b52436472874d0f6237548278e3710aa363c2338e0d088e22a445391cd11764a5c23c81b319b5241615b841491cb1ebc3a6925511ca360c3d88dc90f561fbc3f6864307e2306458e8b1b0c8211b407480870402050c0c148e58e9a49543d78c190e9a49543d787b11b921eac3f787ed0c862c7458d864108da03a4100808707f22394098818291cb1ec43d7874d24aa37241fc87ab0fda190c58e8b1b0c821fbc23680e9010e117471887ad1cd65904734827b088e1e4c1cb8897117611dc1a082ab04625362445c4fb10a709ec9d3482b86f60fcc9034819a21e43b4209904c8ea35f5494b474d8e7e20643a887730ee21d7c3a6882b1d1a214c59c87b11baa1ebc73387470f261e3c237845d01d238dc4458341069234dc0c98e89015e21546c7941b04620c2c15b870d1256417a445c7b11baa117471b8447120a1df2429c8190ea21d7c3a6882b1d1a1ec46ea873f0f1e214c445877d128224bc38682b72086383415c97891a6d222e3d588551a6e21ec1a48e3690ab110c12797b490a71d443b988190ebe1d344158b390e8e1dc43d78e672fa603a4746873f0f26363c42a8e3711161df41a083491a6e02bc0c98e8910a6236639e830b062a10f4803856291171ebc73387931016417a42acd8f0f5e399cbe987b11baa1e4c42a905e90f710fc1bd8edb07de4a54248485596721d1c074878f12561c3415b94331c1a0ae4a208d3690a708c4a0d48518956155a41bc45d271520ce3f094f690571dc43b987af0cce18f43218b1b163a03a4337820118311d463d787ad0ea120663d787ad0ece) (ReplayFast.packedGroup 6 0x284c3f085670abe0bfc0578a050b76199c33797cf0f461b3c3b78722922b1ecc48988050d7a167c2d085a3296218a245ec077122a22f448d8923124249ec4608441197624d47a493f10cd924d67ad844318fe10f465483751426285c4fd8cd90c8618dc672859f106a1edc64a90ff106602bc074891f88da5e2a48ac7c1094e33dc03b89fb087a11043f086710cea33fc3b394e50fde1c8c32182ff066e11c42b3827b09a23ca437248c59eaa1b9245ec0771eb6129c67b87e10d2e12f42b3855f05fe16ec3d185a90b564ee42ab479b8b5a051a0f4c4a719ee110c63f843d19520dd494895511136225467d892124f607a434c477f8b5a504a253c4db087a32a42218c7f13f633643f0819304a63d2c9ac8cfb16fa490c1a88ccb1a021ecc338813119fe4a5c48a946c83df4fd43d18b7c80ef01dc841963080ef58c42208cbb087a32a40f78935124633dc2d48077088e112464a87c52a1e1fc439f8649094e33fcb81853d0c3e4d84c2b961f1dbd129e7c38767202d01de21e8077088232ec654844318fe1dfc0c284a68eff16a45bf8cff2372281232ac5f70b3e18b446244e789d61ecc3f0891b12260e4eaeb922883df2274677843d1952110cb1791f32af231fa0f4c44318fe10f46548375088232ec3f086710cea33fc87f87670e4655fc64a407793f633640f48cfb0f6601dc45d88971182110c63f843d19520dd45098a1703de33942cf879b129a33dc33883932896604c8b441ef93f633640f48cfb0f6601dc45e891f1176225c460844318fe10f465483751422285447a9083199633dc27586730f361af42d085a3252e4a4410d8047267d07a603b88bf1176225c677844318fe10f4654819319ee1954680941b252e08f40f4407799de01dc0c98655088631fc2208cbb087a32a467b8d011752506c118823d28a64a5c098862319ca16a49d3882b0b82139c23b81e9115607ba273ca13142e111c2248c9504f65c9c6fd95b883df0d0423a871526a6061415b861f0ab60c2a0f4c441197604c44fd8cd9101623740f781e914222854b17865f0cc216a447a877f0b82332c1a284bd0a42149c2739240a8a7110c63f8cf7087a32a42208cbb1a02506c118889b112a202c93d962f0cc216a43bf834108ea1c549a98185056e187c185855b1409506e1ba8395113658bc33089211016506c34c877b19fe19c439f897a8cab1f84b614525859e1a3c117407799f6548cb18844318fe10f4654929711ea332c67786610caa197c44a91d31136110465d81ef142228542218c7f13f6336427591f70b42168c03b908319ed01de46e89212862149411b823d28a601daa91c13129a747ccb18501799f612f426d956919ed27ee80b8e0913f658c421e844329a60e32a77c35f27514bfe3128d96871b4bfc1c69548a7db189c6ce43fd8c4a36421c6c3fd0f7a169c9d093ed29de0e34a9155498b4e50149d093ed29de1b64a91c5292e71357e6b78c6d0312357aa77c7bd0b4e53baa69c9fb1c12405ca699630aa43477c1148fdaa9df4c6cbe285ee914b11244528fdaa9a71bc497f4b418b4e2d029dac7c309524efc2814b418b765f24a918b4093f75484a7783752faa405c4fd862723fa189420b49fbaa425f54a7793b5026e534c1ba8e092a9227ec64591fd0f5a33a43a68b9eaa935484bea94ef252e22744b293b50bfa1f529dad017276a189c9b68623197d551667395378c4a3a229dad52129de0dd4bea8e09202e169c8fe84170c4a4ed2a97ccc12a5b189472a552389525ce2a90ce09202e110caed551bae4e00dc34794e2a1ff1d9ca8790ff27bd129e2538478aa1704c45b854efa02e10f47049818a9a71ec41bc91fca99f32543128ddea97f35543128c68985f30bc3128ba8a9672e44a55c625179952a60158146a933385c3128ca8a90b0574097547d8fc2041c7805477992e18946fb54759976189472054718c4a320aa37c76b27855026039853915bd48ee06c9727247522461228251006d0d3607d834d112207da91dc7cb24765022a34c1d52fa551660d48478a88304bc7b051cf8f5a61b2819ce210c4e32a280bc43d28513f6e22495749dbf615c8e7819a928f40cc80b902b1fb6251c76f54379b3631dc0f68d72a85316bc3228fa10f864d842f754138162051a9f7c1db1e8d4fb63de931b2f8a17c2193c327064642b299bd33706154c7e98f8c34a7a330dc60281ed174d4d661299358a78b1e843d398dea77f192ca3b53bd824e631a9ddc7a50f421e9ca5b82252f561b729dcc76728bd4ed68f88cc0831f1ebc2cf862d031d4eae09d8141006d37ee0ab8dfaa3a359848e843d1837a0f42770c4071dc14ea639995f08a8b03f42a253a78a9a60829cec43d2f7d1d862208760a7231eb4c33537f812e5f2a9bcc2032bd91aae37586aaa3d3038c8f452498ae64ee27a5c73d24913d160368f4a92a715b44a948e58ca223921eec3dd1e89096e221825aa35b05ac8d6535d8e6a157a9a5c3f52fe14d1e34397cca42f1a0490b534380725ec22ebc72b0bad4ce6396937ea66b1f0cb62532f812655120ecc5a72f85068e0ec81a2a58f01b4bc85285870e5cca937c7af2bfd3b5e3d68ed6a393071c8e451e988be5a7a8a0d6d7185d44fe21c96489fe31924b014fbb870a58d230bc6172b513ca68c8856291b761a4159488f80b647a2278d38527a6)))) (q (q (ReplayFast.packedGroup 6 0x4f22304c1370b8e29f43d88b1711ee2c443e8896110161f34038806d06e63abc8fe8231008e24f41a082af0e0a18243bd873f0fa2256c44b895900e601c4b019519162a19c4a468177100918263d887d112b2256c49781370ef2580c58a8675291a5c0c3048804927b04dc2e38a7d0f620dcc03191fd02621f444b288c100de01b49a4847c91ef171c108813714fa100c9e488f704625ffa47bc211026e171c53e840327920dcc3d891fd113304c4921483980e601b44f246b5897a2812350c73d0629180683183bd1fc5171e039806d09a214ca252c24f0555084641c807300da14cc8c18211138a20e4252899d0f5e12f426a89b11dce26dcb01948d137512969d0954d308a12f447b89b68423084406e80cf00de01b41068180842320e4038806f12c608442e3860100da01bc41c81812b5a04c43508a8109491a86039806f308a4e84a3f954d097a1eac8fe837315263b9c54c4601907256b40a18a51308a4e84aa68a61097a3b9c53345c780da01bc0c095ad0422037403885c70286274435a8899148a3c74350942725ae180244cc1e500c61f6422397108d6b274435a86370c03189452b45c784221ebc036806f107206040f295ad026201c42e383e30c011ad6039806f1fea3fe42e48ffa8c031ebc039806d0a6612f426a91fd0fa21e5c1b9895b29d62a4a2e3c063088e4ffa252c06303ca01c403784a507c61f1422383e908f20dc4a1a44a5a2aa276433386370c4a2a12108c8390a16460c039807100de01b4ad681810262050c0f28a71042219444cb8b3114122a9c1b987b723be225444c84470fb23fd47698fe91ff2171c300880511f21ad425288d1127a3fda44cc13100c6460c44c8aa69413284c06e807100de3c74350942725ae18945a5499780da01bc0c08e09042125ce07a80f72551258e78e91f09073018c8c1957b026e01cc038806f12c60f8c223897310725f2458187af03ca4ffa4bcc95d0fa120e641c897380de01b44b9496380de01b44b18973830259b24b1c0dd019e081c09b8a7d00de01b40bf8131230655ec3d8814322aa4f223ecc7d900e601c488583bd105b173485f47d980de1f647f985cd22191f66039807100de442c7ff406395be25e403196ab1601018e29c86fb15de018c57b8af28a7301cc036853880c7018c57d897900e601c4037806d0de61b7c802873f05660d04aaf8b010dda57bc53d46ed8f624962031cadf00c61bb457946fd8e6e5e1a031cadf0e02018c4bc807300e22d72031c6fd0f5a25e4039807100de01b40318a7b07c63c743ec8a4d0d421fac555940b15c220b433384e9240204c40bf482d8dfa17e4af847d992f201bc03883e30fce54e2031cadf0a1625e44b9807300de01b403187d90fd61c044b18269226644a488f8ffd1e2a07342e8857901f220b24b1c07121851f6656f89790e0201c40378f688dfb2b7c58089790dfa258c3ec4979ac26265c4bc863d14122b8a4cbcadf132e1f045798b3515de01cc03686fb13c9265e56f96a316022b843d7806d132e28c45798b3515de1beca044b3595be5a8c5808af780e601b459a8ee694632b7cb518b0100e601c403696030de654d457b85370a8e2bba4cbcadf2d462c043d787d112b6584c03685f90e8e265c31b83f908062b8c53d8a4d0b3e0dcc4a68a3115ee19d433c8aef15e61ba4a044a3195be28c4579867315de587626a9216ac2757c4b09862315c5584e47a8adeac0701cc03895ff8d0e1d9ca8c55f18cce1d1aaf6c43b26e513ce48d892324f6222444e84f2abd316a48b655cd8f5210b4bcf51458872115cb30914495031ebc3d88a809d9f57cc34f4b0b9d9e3cd4585914eab5b01b4037817e8803050ca2a84009e5f34bc2fd8d2a9d9f3b3cc298f2eab535a5c23b55058e7254122c6c7430b1a1deaac8c46f2fa53d767ae977d204d50fe233892ca53b4a7443550f7813a50fa7ccd0f71f4603fc7cc50f781e203cc87b558b91120bb2abfd5ad0b793dc604980991ee11d4eaaa987f0ae20c7c3bc8752aaf310f421755778f9617c4aae87a72ae94a6e2b58595253602a27c9c097012602647c95575ad225db2ab2c7a90b6b16dc2da8036a26344c43bc90f8a8831e8ca2055578e7a159a9c0c041270155562b887790b35552633781d70ccd548e8f884d10cce16ac9ca85328f7f1be43df54b18fc2119cae096bf0fdd514e3e8895b125e4964172870c90f31eb43a095d9135a57ec92c896110f2202c07f877a935b1eb44d643d78d020f5aa0dc087021b08040864ec18bf63082743ce8709d63b02160c2750555086610c832105814fc6398868f059e1c8a55cc44315714d660ce8436a67f432c90d83e4a4bf06642db812ea11b027c846525b812a496a920c5cb065148a60ed842930ad46e607b8065063e15ec9204fc19f821f3a89ac0290e1d43fe382912e96bb44d45ae90c2905315c441450178fde5dfc3f84f57812e0c6492f4f059812305a10ad131213a449488d8215217d3b7ea6e845d07de3d5a6fdc78d0ac6041450bc5631e0a157a508d7d10c9d0f5e12983d6926b0b3c3479760922b3d6c3e4827b07f24b9c1f4846f08da055c074889106ba22f604382aa894f0b3c11741e98aa21b5203bc4a719ee22f467d8673088631fc0f4823d00ee194421e8ca906ea28544fd8cd9126a134480b8ccb123613ac48a493580ee) (q (ReplayFast.packedGroup 6 0x1b3a777c01b1ddd3d8600d8f609f33006cb714cd78036335a2bfc01b0afd1d6e00d875a9ebb006c7ae4edf8036512276cc01b1db1085e00d82169da7006cc0b4ed180365972457c01b115d2d7600d92f09697006c7eb4b358036403a598c01b22392c9600d966a9633006cbbe4b178036527258ac01b28052c4e00d977e9623006c7ce4b03803657aa580c01b2e552bee00d972695ef006cb674af380365962577c01b2cc52b8e00d948e95c3006c9a24adf80365352556c01b25c12aae00d949a954f006ca304a9980365222549c01b22ed0d4e00d8352950b006c9e64a8180364dc21acc01b06b129f600d917a81d3006c0744037803600da53dc01b22d10a6e14d878894ef119c9c54a7183da162a536c68d2d2929aea4183e694cf0df4201942a92eb0794bbc42298452574a252c01b0e6a1d649bd8551094a25d490a953092eb1cd43ac855112ea25ec560879d066e24b2530d1910dc9129600d80e701aa039425247d98eb218dc2db87d910e61e7c3e285d728724b5a52bc62718dd294633987b32ddd293e1e792c48c3b4eb430e49d98f8a2762526c73f2e0529261bc8fdb0892406c8f28479022e06a40c8884b0c51291639f98089463006c3e08f5b1f89289e00d8fb90e6a190c1a987890eb24884a014a238f421e941bf892d238e175a50ec2e12f560cdc3f74a138e6a199c33792790206540c50b8023231d280e343977693cb11249a749e18e5e56024ddc9bb1f6d276600d845d25f1271e6f98d2890f71f1443d49c581465ad24e0c27b268d26eeac58922936f006cc2e953093631cac3ac878493571e74496499d80361f1476f47298d0e1d9c39449998f8244e24c9c6732445262e3d287eb0e45261e056856292fb01542e04839907210ac5bf48398e5e15443f587248ff32d6c3d187f8901f2504b4547f98aa209b4bce861c8fb318dc3d1879d0c321c642db42e980362dfc0cc82e88ea31cc49fe474788ce58aa376c01b26291a9631b8666827304e42a945c78ece28722dbc6370fd9154e00d96fa89d3006c12396cf0d1a5592252c5532419124e3b787ee88131cbca7443cb856e0f2a1adca6b2c8505ee3f7879d12f505e62038496826f15445ad861d0b6e066a06ec6f92d49033e32285ee81071d9ca7240738036026c01b91692dc901c607b808280db10ac0cf4063823a0582013d22702c1006e00d80630812460c00d40258cf251b200dc02712fa280c013801b12fa51e4319880e8037006c012802700da051ca0c966c80db47fc013806d138901be24e84c280db009c03183ff00e60da41a0806d09d226742fc874713b226c457b89b714da1bb2036c13700da171c53e406d804e006c03183ff019e01cc1ad80b312fa2674031806f1ff23e943ec8487036a41ca013c17b2ada124c013807300c60a941ad829b00e201b43a880dc80db04c4036407180e6018c1ad817b0e8e55b424980270bfa17e42008a51144e2c0c6f986fb164901b6252895b112e006c06780b30e8e018c038806f00da050c4c38a810ff21a9422b910d217e3c4c7fc81791f491fe690089c68d4b29dc8ef8a48894b018c4c3898a892701cc01382a513762782013c0630802124c039806300e201b400d802706b6101c13182b0892701cc031807100de01b420389ab090e0f8c41c81371ed229f21ddc203092505ee4dd840700c501ce2e3807281bb55b4037806d13ca05fc1dd80dc80e705ec039806d00c64de4b364073aaf605ec031807100da009400d80730cde080c0a3899327c20acc15586a5094a13a64cc85fb13391296aa684998e6a1c12039c17b09d208c4031807300e201b4012801b026e264c4dd81470932129412b928f162243e488d8f13224a42fc7cc95fb063615b43fc499380c6009400d899289d3018c038806d004a006c4c982aa82f705ec03184072cd905eeab6817b00c656b4274843f090b51541d7417baaf655b43a3806300e201b409b8b03055617e4118817b149e54ccad58a7c82f7050c4cc40e184220eca06ec06301c20374037806d02f647cc242953c93172a043e746ed938a262c37689c0941351541d949e5a9e2018a4ecc9bb00c601cc036802500364fac26a814727c216ec29b87a70d4a46ba4e8c2b92b191296031807100da0d6c25249bb80c601bc03682030301265eaa787d692c71d04b45493d8ada13ba47bc039259514e604c80951fbd08463d385c080c7018cb3682110a72018c37989b68a73018c039806d2a9659b2108c5392642084447b4539842214e447bc063138914e638180632cd90846031966d0422018c29c86fb13611826224974122c908460318af72cd9018e10883f900c5037e3d6893c80c7084409b85c700c6103458c40638422171c47b8609026e171c53e80df00da009c4b186f700c6094c1af985080c718242e3813714fa018c9d4896280c708442e3813714fa18244b1806301be0374039806f004a009c1a082972f524fec16d87a50f3a265c45d895b08ee45ac2238449155a55749ac87f1160618dc2fc8746932f171c09b8a7d0c12258c44b889923bd258e1b987770f6204dc038806d16221f44bff8df312b608c4511889706be0abc3778b13132e258c58a49978f62018c3e8895b114e5ffc11881370e0e3c24556844922ca2024c30971092c752340bb8ed0927b1d0492c46098b8e084430488f78806) (ReplayFast.packedGroup 6 0x58408e83aea9e31e8c34494350b7953ae39a8dfaa86b0514a1a54d5895258eaa5dd4b10b7a16ec2658ff8a96316ac53d8ff909ba170aa4ecff90b7929ae1c1906714d6032236fc6df0dba1614bc7522b8e6a48ac8af549b827a3d82a47d7c10b795226b878478a8ff017cb3b4e678c4a399aa3dc625184936562d48d94a8f3390c3138cb2a8db45540745461823e0682a24d4dd0b12413aa20c95b12b213448b95439986e17e461044f989f20ac2885c15d221550d609e8036a83f189474b540b8c4a3a4aa04c20527870fd41b38496a71b4e3466853b18706119cadb83ed0c86520c0b08437006254a29d5c6251c1d4e363128e6899af1f2413d83f925e204fc66b53459966189471c53159742189461352f1870e5daa93fd48307d949b63b9877101d138be22e8e2e9b2b5844998485388aa0fd4ae444e98f8a119c2748d9489f313e427b827b0f9202140458afb07ca0fa4236938c89f313e43b88852882b111c20a5219823a0fa2898c23102620e62892d2852e75403e13d967e827f095409f4f9995f6403a732c4fb2f9116c62d88f989cc744c48924e5f880e52ea72dd127280905e610181789caf06a4b884e4f828647ca136c68704d91dae1a489388ed31da43b580e894c329849e14d2ba96e0b7a663c38303c2077406483ec998b53f41f64cc38c924c4c0ed8f7a990b0db43c44a118c8619aa49bd4e7126e2842583c44526e5289e339921893d7190451347d98fb218dc89a49c7897a507a4cec2b92d61151e2a3914d1986151c4ce89eb160e271c3138e65254634aa4e3c547198626744f58b070c4a271c72e86372baa305a4e3c62524fe575431b89c6960f332c63787b106e61f446f9895b18ae225c8d18731198e19d4a468177129927ae4ce8cc30a8e10049f089eb0e5e2e6431386251cca398472a87b10d6a52324f5c54713d6331431285470802302a4f5c54708022e624ceccc30a8e26744f592a3160e189c6958e6493d727aca6e899d0c6e2c1c3128e5d138f35ec95189c6960f27ac4ce8ccb18de4d2c6f98c5693d7371c6629348933b10fc4f58b070c4e371c587899c960f27ac312843f190a53744ce8637160d321621f934906b616a496b86370e1e4ec4bbc49eb887e27ac4ce8c849c5f1f141fb8fe699935eb43f74cc38a8e330c31386251cbe395c662c35b2569151e48a955b0a8d32ae66486270c4a398c3528e5a8a8f32ac2a38cc51c5e189c7278e65280234aa727c6250d4a39746bd9401138d38be66286270c4a397c3528e56998b32ac2a38ccb198631bc6f9940118ad32ae48a91e10a8d2456a1a8b990d4a50222a3c547195624547174cbd827a32662d38f98922b4ad498a45478a8e460c20689150a8e1ee4bf28b99281216a48f983352e36047c5bf8faa922b466c2a345bf94f616f22a3d40b122a16fc64c940b122a151ca1c93ab0c4e18947278e550f5e47cc098814324da35f22a3ccc10a8e188ca148cbe8a8f330465e85f90a8d3266a0593c9122b4ad432892f1193218949a28e5d160e105c3e8895b112e33146bd8df3252e34a409881b3035a16f42e188a50f4e16ac25e93491dce245472c4cc5960e27a264cd2b51c12326466589eb197a32fc3d7859f0fa2256c44b944118de0dd46f99297129a315c09886750ce616f42e18cc7198a13743b393f114f54bc695a92f0a88327ac4f454398c4e1894a148e54a817502ca1acb990c4e3032a05d2b5173250263128c0aa56b16a48f992d70c6e561293fc625181647cc31b97b7066913a62749628a40351ec2a04a578286613a2a3d3ab199627ac6608cbd0faa1ebc311895b197e24742d493a70a8e1f1452b8c6f202a04c441585c115f612f495a87a894af050cc27837b0f5208c493f4547998232142a381310286480452b45b78e7e16daa01c02707c54c9e23b935306820adc99353cdad16412423b53c99986189c72f53ad8b524b5a2a3c7d512b6229c2248fdb1d0206140d48cc10c4632fc2d48b7f0b82151c6634e2f8c4e38ba6e3cc850c4e371a9d5cc990c4e38029bcc53d26e30ae49eb412f825e4d3e4158036a69332143128dc4a68b32643128dfe8b7f16fc73253159956189471652f9811e0aba978ccc30c4a395a35fc6c70d7e5fd2791c7f303aa3c8a977c1d302c94b8606a80e5040d4b063e294b08c97192c074523b86ea5ab2243c4871ff5475e8e591d6a44f1174c158b18a443190c90ec7750fe548563f8965f0fdd48361188dab0d3d47fe25e91fba3de558a49fc2b90e82599c49f968a93c315444f04d2b9afa37cc69551e584ee54aa8d7c70522f30ac48bc82aca2f70ac4156805322f304240475177855a62b415848c58f461e9c46251698c8645a4bbd8b14a2d702cc2b0516986da45a27aed3351eb945a61ac8b152dd543f687e91fb0c312d761b38b5ca2ab08143375145a1de06741c59644a2730814074435b8c6e0d6a581d4e70c862c0a88ec53d258116fe3138cca8037006c2df508d8036423287bc01b21ed442e00d9576a0b3006cab245b5803616d280dc01b2881405e00d9144a01f006caba4fff8036546a447c01b111d3fee00d9016922b006c48a4891803622427fcc01b27553fde00d923a9fe7006c90e4fe7803645e27ebc01b20b13f1600d92ee9f3b006c7f349e9803627a23a6c01b0e990efe00d83be921b006c48646cf8036))) (q (ReplayFast.packedGroup 6 0x12f4b4895c73046372c4ddc627190d25b60a1840321a632c4ae384f1303227741a489bb04620ec415ec7a72da25efa15dc5470ed61f0435987b10f9e256c48e81430576505425e82bd0b52408c9d397bf2a9e19c434b9478857b050ca0a84bd0f621f3c15e92b10697351c3138c62857b1ec43e7895b114e607cbb589c529023f6c0d48c5e857732c43d887cf12ca23044ac889f12c2202c4ad88a7303233ac7df948108923f6c1e0858d012e0aec15e8477037a0d2c4b6476b9c56370c2fd85fd1cee3cbcc248e0485df0f74bc785470f820bbcbac93ef0ed651c6bd494711b795ea6bd497b18c4a2e4abd4c8e51a2a4ac43e7576d991a18946eb476b8f825e3c1ee82ef0a8e5d64359876aa7df16a431b92d727de1fc23b5c6a52eda1dac65b977b8c4a38f23b5c7b10f9e25944608959113e256c453876b2562347abb6c6a50f621f3c4ad976d268a19d4c0f84bd0b7616748709476aedb1ec43e7895b114e5ddc95893ab98a6189468d52b192ca23044b0880b06924ac4b454ca1a7563282bacc5fb0d4a5bbe5cd862518310bbe1778546938b1ec43e78961101659fc8b3858f1c310bbe08c82ef204616a4bbd91f285df32c4c0c8ceb0faa256c48e8883114e24bcbbb969109e219d4a6f82b9069212f438889c505dd0f7698b83dd0f820ffc9d1843f23620dfc1c094f109fe5bbaa78d43515ee0ed21eec5a707ba4ba41be94f0ada750d4a0243ddaf1e151c70497b11c120464bd48e090232169cb6987a507025efc27f976d07ba132c9d39759303214f43ea895b125e4f5c15c84f198a2189c68b43dd89fe38243e087b10f9e607c4ad8959097a24bc44f97590a7a5c0c39f86e504ca0f742fa864519620f04c0c43dd87ba13c2be1ce190c46383abdfc37f286a20ac58055c7ab8e3792bdec5a7145e58cc1d8868928695e8e70497a32f6350a467557a39c125e8cbd4d02313ba32c4c0c967f13095e8e2d3979f2da504be0cf812eaf3f0dfc1c083a110565b4401b56d38b4e53c6517963329e104662fe8118953310ec35286670cde0794b8884472da63f72234c46b08d22a62a4dc46b1f2a3d229ead2b70ad64d6a3b5c7b12eee3efc22483c10ed611da8d8c7c12f320ffc8d893d50f520954a4d579da74e2c02bccc3ff087e1e9c2d685ab0aa55e5e15b822eaf2358cca1a56bf86fa10ec9748fb70cea08c405c94cd028a3d843d48a7b04ee08bcb5f86dcaf1f1bcc298c4d111ea14c429d91b310d61582bbfc4d7098e50d42df577d97262a463138bde93bb27743138a90aef74e9c0a29435160258cabbbd67f1fb652040d48b8eaee300aca78574184ee5d02b74d6e918615616ac28e72aedb30c43138ba0aed732843138e18ae671f04b99548786f2521a130c36f11b509362e0826104995d9e7b0954eaec316b42de575f8c4a3772badc627186d31966498cfd18ca32e458f8ca68273100c21d81392e8d5d5e5808552aea318dc3875741859a08bab99c7730db95cc622b8f48aa4b5494a9bcc770c4e366aa92d69126da506447a8131289a54943139536ae5f04c4a0c572d8c46189c66e8c772e5a3232676cced0c4a3a3ab96d415026251329edd38b27b64952b95c7af0f6237326e8c7af0f623742a09c4d10e7a47c4a0c85ad2826159a94aca7b252a051c01b84c700354a562de92951ff12cc627d8b30ae4f193497b57239b6a22744b287d324cf1ec43d68dea9b6b4a44ae88db49eb31ccc7ac84d322be499c2b356fb88d65f4a8b4c7eb22d1373e3d68dcea4bf1cd49b684d12dc214d62b394670a690e2e1c5925eadef1f1c27d85a7236e5012b77c7a7070217aa9d9c1fd27651d4e07f8752add7016c01b56e3a04a539c0f18b0306ad58a626896e111ea58a2b6ec4db0d61373e3d787b11b9d59f639984db22be159c933967ca557189c6f14ebba5560a02126c24d14f53896a4081a5122d27c66f78cf50c4a3a5c61f89e923e627c46d44d4d9d7637bc6a68e252cfe392ab6bc4390f82115c89f835b2c865b4e3f7914583ba4512b67c63f0ccd5b16a8e82aead6b169cb7296ab9ff25012b4fc7c10ebe4094a7396f70c861b7c19d8b0308e15a5e3138e42ad2332343138de09d533aa43138cf2acff0ae47df4683823a4c0a266c683099959deb2f87c529e615fab36d4830c2318441f6563da9065dbaa32d8c9272a1fb2266c4cd28c954d633f9535095258f2b35c2b5079a0abab31c7c507da09e466454db8c8a536ab2fc46d0eca543ab09c4cf2c25597612b81eea673136c99c56598b5659262d6962aac6b16d430c562fa8ce157ab15c259049200daa4eca7b293958a68d98530ac3f1a0c34294349f3313347cc56138cfe1384a9e5611a5c219b29d9c6390cd9116e3409720865b0b6c19693b282b30fdc22d815907c5580e3e59770abe32e8c0f68c32abd7189c72255c98d0a3fe2a0ec369283956b68e5971aa9e71f1423786430fe137eeaa187351bf61cfca79558d8e7e543aac5d1cb2e4156163138cd0aaf7189c63b557789a22bd2a45c62719a5115621c845529153eae89b83e29cc33eacbd04ac195821c92729ce531cc155d62d48da6aa37546c1f4556d94f61ea2ab2c72b0eae1e12aa7c5a90f5155363f0878caa97013c2e0553d94f63b42a9cc4d730e154ce23680e8aa63015418a446388c611940745529a9063f72a8dc37b079e) (q (ReplayFast.packedGroup 6 0x344425e87af22e52b8e5d58b1f1789219643282408cef12fc33b869687030aec1c086f30f9a2b56207912e882757945c8438185761f3420784130702082c89790730dde1bac3ea895b123a2b5448b8b75170a5a421c0d7dd070116de6278c7d0f824ac21c0cae3082616dc37783810faa256c4978c6517f22f82632cb01289a1f544b288c1174206cc5ff957322bd0e0615d841315c659943e7895b125e16dc3778bf914ca2c0c1c04bf98cea37ea2dbcae308260aec2db8b7517c22e166f98bac96eb1f544b288c1289a2c045d081b3187e2ffc2c58bb896031f544ad8897123a19d48ff94de8b6f59945e887d512b624747db86750f822c043128b751aee34146b785b728a52dd63ea8bab25622f52580cc4f15fb31b49588c7c95c70aec32984132fba245e5de8df31879104e0c982bb0f9a103ca008917041641cc3ea895b12b2259448e8897114e227c4608ae3026247cc56a931f082636aca6f4ad595aa194a571c7cd0faa256c48e840f041641cc5718ad5289a405464086271b65245e0c987cd28020aec20787d512b6247444b891702621b645718afd289a4054acf8c8129be12f43128a051b612bf63ea89651182256c45386512cca4ad47ad94610aae412c8918d5f0c16358c5248d54922f0aec0c994010faa25944608959113e256c45388970f9a103c5808b750f824fbc57e84139b6a08c4650976d268a245c7df84132ce24c9a57ec7d512b624747db94df046212f439e8afc96eb1f544ad88a70f82376c9f78bf518062e946158189122d2c0615d81930faa256c48e87cd081e194cb328bd10e7a5aeca6f8231097a2bf62e097750f461e9c2b380b12a3a006c13b94ad05552bae1fe8c7695c736dc3294ad5a86e537c552c6b52bb528fe37586ac918b1e7c4624a0f8bf6307a4f8c73d015e4b424e2c6251855270e13b822e8f8f1f1c3d29545160126ee3128ca48ed71e9cbcf46bf957250ac0a287a72dca2c0227bc7c113890aeebc482ba880316e457142bb85761bac80c43e99f7227a21eec7a70b5a16ac57b83b0874b5dfc2dd43a38bf62fe21c0d02530565b8a177c0931e410aeebf082ef08020e041bd87c905de100c13d83e5057611b41d18f5b074a151c201827b06f6481c0a18cd71c9e1dac2e18b8516ea17ec80943a586f61f24201827b07d20f940ef92f10de613dc046983d1cc50e8e3a3814319ae3cb4507438185de100417782bb080647844f4809f15fa2a9456a8a3f3056112487142ef85de0dec3e483f104f60f941f481df0576434c3e4837b07e209ec1f497f50d1205744e183dc85df0bbc1c087c105760e941d18aeb25d210ec1be97472326526c0a2813d237a3d84aa7819c87472bac21d86bf25d23d6c1be87c1293637443e8895b123a5e3c2a389bb1eaa27c41d180b902e25894a5a96850b720aa42cb4aeb9ba21f444ad88a70f824fbc35f8aeb0c4a3192575cea11c7e377470a967f1a7d1afe760978f0a8d0e9615d83811ba21f04a1c87cf12b6229c35f83a525d20df4ba39193028a04f412389c59ec255b235fc2bb070250e46e887cf12b624bc3e08aeb0d7e4ba421d837d197a02e4a6681451ec2553c3d4896d19d616e453d8277138932f61238255075216fa575c2bb287237443e7895b125e247437986bf25d210ec1be84d115d602e4a6681451ec2553c4b696bf19d52bae12382550752006a35fd4391ba21f3c4ad88a7074b30dc3138c64874708c412382551d9e3edc5c28a7a87030e94b7b8547057638242d381190702464c1d187d523aa270c63297bf0c4e18949d38e8e87470eb435f97bc87033824b7b85470232169c1d282bb0462091c12a8cbd1a9a45dc1c083a30b8212f476c8aeb16ce1ec46ee86231bcd45de5178671281d32f6974837d197a5d1a1d2ce092dee151c08c83a506fa5e8a1d2c5a72dee151c08c83a5057658ccb6489c3286a02e4bd143a5adee0aec12a83a5073e38242a381190faa256c48e8231145e19c434c8b751a9a32648bb91bcad931a24b4a554589fe1b92a38c37b0f920fc413d83e902ba5b2457b4ecf84620ea47674553827a154a8d8d7990b76523c2de813d09965d5a4d3c625134d45de0cc896c8d7f026c05087e10ac50aee15d83f104f61afc8bb814323ea1f849728cd787e2050c9ec8247027e29ec66b517786f61f041f2846f07d2434e904802700625dc235fce090d7d398e57b91768d7f0aec1bd83f104f6481cbc7854702320decb6483f104f6481c3e083e902ba0f94236845d07ba03341b797010d7e398a1eecaf72f790aee15d82efa74646c4bcc96e52f7d0aee3e082bb25d210ec1be949b05de100c09c9193006a008c34491bd0f5241648b642efaf1e0f7415d82ef0f82151cbac89bb28e25e3c2a383dd05760bbcbac89bb0f82434c8b5cbfb0c4a2e5a869c7b10f9e3cbe9588e2b971e18945da49bb8f8218dc1be92e904e2553cadd8f6085df0bbc3d787b11376591a177c2ef0f9e0df49748e2b0b5209c48f98a05027a2b8a715c95b125e24741be843b25d21f04675896d1f6e537cb5f8231097a464c05c94cd0b760a4c0a28f6114f6271611782b727ae5ac429e873f118a03548b5496daa8a188c3138cdc85df478460442bb85de0aec7ad84031c9e050c4f485bd01361e9c41983ae8ed760ec4f442bb85de0f74bc782bb0a8e1dac0a1896d282a) (ReplayFast.packedGroup 6 0xa462dd824f25d20a4414986018c0229ea148c5bb0a7629ec1488601859a54aa1c9cdcd1be6344a15fcddb1bc908eeae8818723bd05b626d86f70d61046e0b68bd902360e4c0b687cd081e08ec15f86f7225d0afe5f08bad1be62f0a11dc3811b9e1f3c4b0892502da2f945f18bdb004a2f9a0b6c39302360e046e787cf12c2249415f860102da099c6b582431ada35d40128d7682db18041c08dcf0f9e0e4c08d82bf02da2ec41218961101630444b18c1482db18040b6839302360e046e782bf04861f3c4b288c112c2249444c867904762f540128bca91332f4c6228bbb289a21de0d9858a8c030e4c08d82bf0c022f1c5808bfe8c030e046e787cf12b60e4c08d816d057e1f34207891d10ee082c3008e6320e521de0b6839302360e046e787cf12b60afc45388770cf2226448b8b012ac62ee460e859f163e309c3ec8bf0922f229c57187d9295522663e6840f21fd21de5e98b0118750afe329891704cf56aca268187846222620b6c11b07262e940b68c6d18aa56aca2683732d5a08c40989243196505b60b683811b9e1f3c08d8ba5174619e40c38c6f0477136c11d418782da0e046e787cf02362e941c98ba30cf225840c384db047631f4121c6f72cf908ee4ad889712b247bcafc416d82363b945d2411bacba046a0b1cb7d1eee587c921411b8702046c0b18b932556189cb4886251dce1ad46ea4163823625d41c08dcf0f9e256c0b18b972d2e2474a6f84bd140a32c20b1c11b12ea082c1c783930702373c3e789651182256c48e89b902da1804731908720e611f423c829305520a7c8318eed20b6099c1de803d0486219c7f188631efa058c0b2943d047621dc00f80d1203e0afc8344601a9be189c25e97de82db082caf8908720e60a4c300816302da5d824dcc9b91b9e2e843e7895b123a537c25e8a050f9e256c45397772bda60624dcc7cd0416373c3e78961101624944ad891d0e0a151c725908692eb1f3410583930702373c3e7896511824c7c84390730e0a0a7c152829305521ddc82d906d20c63bb407b927120d208ec7f18c0308f20ef4ae3423b82c6059401880e305b5046e1c983810236376c11d8dcf0f9e376c4ad892f123a2f84a6f84bd175a57b49ae937917ad0ee652287888477373c3e78961124a151c6f68dcf0f9e2584492880b12b62474a6f8be307b22f9a08dc3930702046c11d854712ea0ee45ff8dcf0f9e256c497891d29be12f44de87cf12b62474a6f84bd0cea24bc31295ed137243842ce85c1028a1cd4b66935d016614f40828a4d0f1126e66fa8df70e6a5b349ae84eb282a1f8ca8e9191137126f6af6935d1a4a5ae24bac5471b9e1f3c4ad88a712ea2ee458f95ed17e125d66e787cf12b60ee44ba88a7123a537c25e86252eee57b45f68beb0b5218d4a0a96cd26e613ac283951d13730e9c88c4975914e5ddcaf68bf287732e5c6e787cf12b6229c5c78b1f2bda2e5211dcdcf0f9e2584405892512b624742a3823b0772300471a8c0529bd0ee62a387cd0e0a373c3e78961101618941dc89751772258c61f49758f9e2584405892512b62474a6f84bd07b230b42d48635282a141cbbc919d16150ee66e787cf0c4a25944608c45177630a44ba858a8477373c3e7895b125e08ec62a8cb3196a32e479388788477373c3e7896117462e9c0c3c80b124a1d04012968b18b1046e1c983810236300c6e787cf12ca23044ad88a718862ef461e95fb0c1257b45fa411b87260e046e787cf12ca23044ad88a7123a046c6018c43177a30f4a1886090fc610ec5fa411b9b9e151c5d287cf12ca23044b0880b124a256c48e89590fc2300c56a8c4918862ef44de89b9183e30f41a0874928623b9c8b3823504765a2c2c584eb0cee11dc11884bd01fa15c40f281e727225de40709233077a0ee461581310b46061c08d4ad58f9a1c146248c43177a307c2c5834909d60794881943b0cd90e4e56a94ef1da62b541af873707024ff42a3839317ca2f145eb8be1144e2f8a5e2cd591ab6354c33a95d724dd0e4e3e68ad50e6e4ff42a38ed3081e0d7c1c08dcf07263b945e282312d765c8c5e84bc58e6e4ff43e7895b114e2f14a268b0117e238945ff4bc58f9e256c1af873712c2249448e8bd30cf23c8413282ab2a3a0c2c15b8f411f7e2f127a0cd73240a537a790d5d70d753b965c88b0117410e4e3e78961124a30f460f8c4309d60e4a769c6fd15a9180610595eb2be218047404ad595aa37be12981ee95ab0e043e687052f122b5234ad5ab097a1a548fd4ded9bde37ac6f680251b99392e7258e63974256745ff4e4ba9be392c6008c0587b23012725d5f107b24f4271fc505096616ea71ace4b004a38d21ecc741249e0f625a5c3f71695331e3d397be82730df409c4c858e6a3212232c465198d37ee379900e9bcf115c91349eb8c6e27aa6e8c0f3270136de07f95549b6b4ed4b82418f8bf2063a422c0bf108916062c098ca929703f49b541f581fa07d2335c0f5129501b60ed806c8c7f18fc3354d5f8f864efa6a6c0951ee134461ed93bc928b10ac4a24d058ad6616a400c0691001335e1c38ff298cb03dc7a04829863e20a21dfc09f077d2a261a08a8897f30fd47724845817a21125d5c0fb30e9030e0e180c2970b17ecc1141f5838607d2459c8b31da52c96b308b24804b1ecc0124b75923a37cc33a94df1a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b0c3158ea709da47da5ecc7351f72189c3118c5f19ba5b0cb3f88072ed619e493791351fe21cfc3238bd79f8a1e225eacbd3116f1ec408d948d00322a9208dc11b1ce617f4728488d941e2f4ca9b87770f621f444b288c112b6229c44b97ff23be011cb0b976b08923f6ca408fbf08ee06b408980fb116e04d4912888c97a71ec4c0f8b0115492f46380962897973ddcc0994b127e9283e08a8a0f17931ce47bb84db27ea59a4a584bc782864fca5ccd4670a650ee625e83b894fb46cc2994a0f941e04540a185c31c9e1ec453e43b98e7a0d7c1dc935c95c710f43ff4a998cea1a5cb1f8804952319d49114a0f8f62283c09891f30b8629f625e948d2689283e3d887d112b6225c57191df291a31b425e8625140a35ba4bac14308062ae23ffc389059a10d48328170823717ec2a341158ffe045408d8e09186a17f49b68c128fff045408d8c1f141e17e46098c350603506447a91f109a21d2c3f185ab0cce552433783012e110a463128e6c822b0a442648291022a046c5ed85fb17b21354502864daf622f72148c11505222e4c7048a90852304545f08bdb0f5e2e4ca4684bd0c4a0a42250d1f3140a04c425e945a822b046c08a84c90c9a5974250464d8f621f444ad889709aa16ec9f581230b562f4c7bb8a7c89431284298d7ff046207ba250cbcb0bf62f2208ac7b102361f444ad891d022a169c9b685bb097a537cac98e09186104563d8811b022a2f0c3ff8bd0822b046c08a8bc712ea1ec425087d112b6229c48e91f10f3e14c41188fb715321932298d1f10b561e9c268874b0a620eb415d82a90a664e5433349758f621f444ad889712ea17ec5e98b990ffe303a5e9d41911ea04c48ef94b297a3569c60e4bc797fe1ec45cb948d097a18945028bfa94fb29f40b14bc59cce333a5d8ce310c4a32b2571d1df1ae51ffea4684bd0c4a281460585fb18311286b74948d097a281425085a58c4e51ea250cb9f0bf22e6a08ad7890229097612e8162822b2b8c08d40198f621f444ad889723be5ffc0238959113e0dcc1e2892f0cea4f8ca468237022a2534c06862509421ffc00c85a5119e17ec2614ae38f621f444ad891d1762504c5e485fb17964e842648ae297631ec43e8895b123a0dcc8fe8131280a170c25e94df09b62ec25e1cb9b0bf62e625d8cc1d0bf6504c60749758f621f444ad8897183a523425e85c3140a04c48ef8974822b011c3e8895b125e19d49f1948d046e253408a84a1267a518a5d2ca7b0f4e180416682652ac255e2571c4bd29be2f42522d63f1299226625e94068e8b19fc517474388ee03f43a28743089a4d02325c625149116868c7802889db168427692328237192c5f2811b0992192c44c811b0faa256c48e93a1097a537cbb6936d0bd92716b4884f11be61ac244cd77d0c97046c3d8864b0f9e256c44b8a4515c6226472d8653057627143d887cf12ca230498f8ba50b160d2a56ac6271a8d226608d8e091132093c0b1864b148a2b8c08d8899263e520410582bb15aa1ec43e7896511821f3423c84471fba410cba28e331fca4db43824ba59d66189c67e4ae38c96300a526d1cb2b45291608d8e090c96291498f9481149a2b5665286271c392936af68898948b192c44c82bb0f621f3c4ad811b148a095c0b64a459c9a247472498412ad122663d8864b0f9e256c44b811b1cb6194a325c64b2cba192c08d97dd113127169ed92e12981226670487b10f9e256c44b98451132576ca8591de8d2b1bac907464b8236382408d86950576192c9b6889912d925ce3138c5291331f0ca6d97451f411a5608d864b17a21ec43e7895b112e396a326cbb9163e2fc2325c7b10f9e256c48e853bb082537a1c0c64d0c950cbe3528d90857f0cbc1404291940a2f7208dc11b0a760a441c08c910c4e0afa1c0c29102360e042688a052ed90e0634a829102360e046e787cf12b624747db94df046212f4bbe85bb0f4e16acbc485310e960eb415485330a124b84337474b8b764f2cc4b86668d2b0a445f087cd081e1a54148811b0a160e046e787cf12b624747db94df009612f42dd85c30b5a051c027805517863c4c7d28df312e65142358cc690c4e355a34ac2910702373c3e7895b123a37046df94df097a320c50286251b790a4608d82910a771bec26a853b0d620a74897429182360e046e7874b05221a5447a93448d2b1f3c4ad891d29be12f4502916a85230a441c0811b11321d2c34a8ba10c4a23d461346959b9e1f3c4ad8897123a537c34a84bd12c219e440585bb140a167487089c50c4a2f345da8bed12c657b461649c597222e3c5ca896308764dcc5d349b98e02497a4bacc710c4a360a3a5cc3d11322e9477384bd140a2712148c381023622644ba89b90e962ffc6e787cf0522256a43ccb970c4e2ff2148c91d29be12f433c8dcf0dfa16ec2e1859d0f4e0514870942b10f20a446fe474b849e110c6e787cf12ca23044ad88a70e961cf426880e126c605145f8829123251d2e6e78a4489db19e43a584ed0d7129163e7895b123a537c25e86790b76170c502859d0f4e0514870942b052226f65f68625172925d64ba89b9a826046a4bacc3d113219cc127844302360e046e787cf12b628240a28ee7097a16ec502859d0f4e4384a158291122f26ec70948998702373c6218c3b0f9e256c48e94df097a28145d186251851) (q (ReplayFast.packedGroup 6 0x1894472433b8942045439e8675291a45d425e82312eea16ec3cf87a30f4e52c42b380af0e7a28443f1866705fe190411780e906760cf619e87ee8ef736ec641948d0c4a12f45028dbc8c132bd4299873d0de658ba250c4a1022a2f1c25080190ef6136c3048a050fef322c3128dd48ef7128400c811509b614ec118877b1aae322c75f8625026250546ea477b8c4e188c6348c890cca3afa29dcf7724862df409d8141115d12862508019022a14ec00c81150942050cb6f969113ba19d4a078cc70462100c1d8453ba62e050ca0c8dc28943128400c89c48943006429d86092d22355c645862509423752304c5fd0c46189c64488f51b8d14ee17187d512b6256448e8897125e5a443588675281e537c9f1853b046e08f425e8a8b19164e848f78625301a372cb238dd524ee23d46e386770ffa093447192490a8215d42ea453b8c4e1f544ad891d0c121ebcb48853b190d1d0e1188eae8c13188c31387d512b624bc44b891d12b20b8cb4886b113ae276c6448675281e537c11b88f5047a12f46e393a123de45cc33b8c87100a0ddc12687fd0a7a238c38792490c5617521c9c7d10f5e0e4cb3243138462490a00cc313022a2f1c00c86530f621f444ad88972ba208c41b991fd0262490c189c019022a1dec1898cf30c4a393c74a4313862600643bd87b10e861f444b288c112b6229c48e8115111a1fdc0a185c3097a1a7c3048acf13d122363d887d112b624740a1920d01711fde63186251c9e34f23bdc7b106260064329837323fa04c43bd8cf323e6189474a477b86e61ec48fe81311be6318c8f986251a791d0e00c8e490e86045457c89e88e8700641898d271be6194a2f6c1a91fb50c4e189897502290c4e08a8bcb0032045418987b10fa2256444f895b114e194c1b991fd02625ffc11885ed23e616f42e184dd0e8618940d68fdb1c251d0e3d3843d211e2e922f6c3730f6247f409887d112b2227c4ad88a72ffe08c45068cf30b7a170c2ce87a30f4e52c426e8ed7174a33e465282772f2e4592189c653196e0dcc3d891fd026247ccbbd40cf8b5e1f0c06740e1a486136cc09825f0035006600c84c9022a006498b831301c113b63138c7c86271ec43e8895b112e169c9b685bd274204c425e85ed23be52345754241813e026c18940e18f621f444ad88970b4e16f49d08131097a477ca4695368033045400c8bc701c204541208018877319bc94796cc868f19bc333928f02ea18dc53e856084831ec40a185c3097a5234120432f88065032126d3e32e064f5c192968081c3006450787b1022a050c0708e4f0b8612f4a4684db12ea284c3fb40e1803204540a180e102c63ddc26d824c81c3283c00c8115028603844ba832f23c25daa197d67f23b6350a070c7b10fa2256c33a981f01c212f421d94150b8260642ce90e081c31ec4c0f96bb097a08c407040198032011e5e481148033011c00c832f1b0e31dc2fd86250a8e23d46c8432f8f621f444ad889723be04c4120d1f32832151c2fd938c803304545078347008e090432887b10fa2256c497891d12b252349f18019153212f41b883790b76170c50285ab07721484293832f0c4a360c2fd877b0a8d0cbe3d887d112ca23044b0880b189e273c2c5968b06921d0c8b342418f621f444ad8897116e134450294190262477caed4047868e1ec450787d112b6225c02384ed04820cbc3fbc7b10fa247cc2de85b70f3e192e9588c5f0c4a34e2120c4ed008e283c1208c770c4a500495a8d9084830b8ca0082408b6f507c67a44ed808e04541a387b1141e1f444b0880b124a256c44b891d12b219d4c0f96bb153213b425e83710b76170c502879f0b56192c29085270ef6151c1ec85b70c4a4ac468345b78f621f442db88068ef70234bc795228a4f4bfc63e4521887a423c3ff8ff8808f0d1c3d88a0f0fa22594460852717a656140238da91a1650dc2c54047aa4a151c3d887d112ca23044ac889f12c2202c46e895b112e0dccbff91df0786011c2908ce71d5621dc6a1452797a654dc3d88a0f0fa2256c44b91df02620d1c5e994190a8e1ec43e8895b112e477c09896df2ffe011c1b989651182256444f896110162374453958507861484673862503663a245248e810b525dac223882b11651486313972d19ea27fc25e858f200214843bd91b90a4d0f0e226814b078519f64f586668c971ec43e8895b123a2564c0f8a99160212f41bc8a05077331ac3128d62868f1ec43e8895b112e0d1c1dc867d0c961fdc09891df14ca361c39a866f0cce17ec7eb87011afd192e3d8864b291919f63d887d112b6225c33e87f7065f04c48ef8c770c4a0cba3fbd1f3142519f63d8981f0c9712f45028a1287730d1c3d88a0f0fa2256c45388972c2e5fcc2a383b90bf6192c6688d871c0e477c33dc4491fb60694b88464b8f621f444ad891d12b2006454c83791ac10ee6b0b82e30ca21ec43e889651182256c45383b9048231dc3258d6684831ec43e88959113e256c453889706e65ffc8ef84ed078a04c4023867b0cfa47cc1208ca110c63f6c84881130fed0ee63d887d112b624bc1dc981e89db477cb869562868f283c5e888b7111a2f54ac293c92a6e1cd43d887d112b2474c44f8961124a256c44b83732ffe477c1e2804717b22d546738d430c4a60340d9967f04663a2474092a92ed611342258347226a) (ReplayFast.packedGroup 6 0x3ade51c93ab1d5a3854653c625194d3ab64b288c124c1102e4f481430816532487f4e4d8ece1f040418f530fdd331e7ed8e4d22c90afe1ff80191cce0afc3b39511140628bc2d2cf1b198d0afe1ff80190e5e0e8c15f814325ca36ea15fc3ff0f9a3ab41d1820b0b4a1f0c2d3936d0e0a41d473183ff041641d400c872f196257c4afd8ee7046212f46b082bf044e0ac2756c3ff0032399c7534ddbadfe1fba622c5a9188a408c3e086872f7e553a44cc72b1d6d0e8e1ff83f100320e8c73383f126f61cac3ac83ff26e60e9c2e185bd09ba1e7c2d68a7b178e24b43f682d326ed0e8e1ff83f10032100c3e68c8311320e8c6ed8a49140623d42d2cdcf0b4a1f426edd36d0b4e5014bb2948f074204f437695a287470fc464183ff0806226400c8e0925b64ad450183a71b9e16f4a0c879f0a8e3b041d18f2f0fa1320e1ff8e670031226664183f108060ffc44c8e632ed65a44a4094789133320c1ff83f10032100c44c8a031bb63a9e2a892ae9bb7373c3e985a592ca23044b0880b196216945cf862318b65b6c671489980321cbc2d392e50ed61f5453695a312b619c4347891d286a226434b4c8387fe0fc400c84031c124b6c1d38a391406373c5ee85eda68a1f4c4ad88a719425db45d085ed29012f765ee8dcf28ee2ec4b2b895b17da38ec6de86731dce5b548704bed8c4a167c65a8ea71905280e39787c10ece1b546ed980b14052f766e787d317ba4eac756862517d93ab66538ecb19452f766e78e2b1da618946168ead17b93b4e5d38ead17253b2e9588ee70f3e57ca75fc7012a853ade3ac8eb3aade550a756c4492ce53a9e33990e08db71a343e08767274a546414486da9d035d6c5d34e73976e189c5c74e6d8f621f444b288c108ee0d247154e6788764b6a72dc29f050a4d1a727c4bd1f0d393615b818520bd392e2d396e52da5392621a822d1c6b589470981709c631bb4aa74435886a372c0b84e258e6a17a2709c0e305b6372a6fec4bd2ad137d602e8055197137b634597409bcb189c75b4ddb8d0e517c86586dc9b9710bc0ed843496631bcc5984dc98e626042645c0e705012fd65fa8c8a9b8f50d42658d7e987330e45d44beb97d63b2a6e0cc670c4a35026b5d7751ad536fe76f83b099cf36fc673866e9b7f022c1034dbb87ba16f2103d549040e19ba6d4c2f5055935fe0a28b349aef482c2834d75ae52528a52eca5d006d214625588512c22155a6b6d19d0cdd084610883b09ad70f742e04d6190d6159a6adc7e10acd354e9c7856681b74e9406d96a0992327d42da861a876b0afc8bc8c9107691ae633986b9285e1a6261dc68d14bb297461d4d4786660dba693c6ef2ac912160a184849a4b0954a5242bf856a0afc1584cfd8e5e4e0c5e8872085370a6c3c24ce79ea2460415582b50de60a0265cc72f0acd0e9653d83a4996f0064b184c39987207b46034c8badca50d246dc0e319161c1446d4cad9752189c61c4c9181a60a023efc6ff0fbd2f7e2fb8bde988b00cc6224c8b81c603441b7430fae8a0c3c2184c01abe23002637c5552ae91426284853298a724643cb869898931a3461d4c458aaa5562621cfab092d30fe144912e9877153c9c14c359d5a189c67b4c199a021894752487ba6561a8a2d8d36f0b610ffe43d83fe8b23455c2c88f3c887f1c144ee43ff87fe10fa5f5cbeb1f61305667b86251d3116c634390950b6200da517c687145d304685482eb220d300e6018c110a3a146479a4c119e4a147c8a34c0f82fa5472602cf0b220a14548804c03a292457428d8f3897eb1e9c2d5943507652fce397856497d7147c28a8fac97b3283c5ec499f933e33fa5eacbd51ded2f96286854697c7292487f443fa74610fa524ca491e092bd657a8496949330245244bdbb19a2b440768fa297b3446cac38f1297ab42e428a90bc97a7293ca944bd186720b625e3c7230e4a02843764ba59dea429c28a90a496eb081458a40ef81de48ba580cb011df6144c77c4b018a2e147c8674af99dfa434428a90d48977525c25d4af581a6038c1044aefa5d20df482c4acf86f61f24a8d4a8b81ea07da53ed1432aa5164628a9160876b524404781450769143688c850d0b223c42524cc390bee308a21fc43f2361283e5078f110a263c3a507c5172b05277680e8f1493af50eca4b95dc939f4b14aa387f08a1b44442868f0c938b0ccc3ba499f8c4a3a8a3ddcf191d6910163dd84052c15266e7e293a892eb22bc57d94e291c7267c2fd899a916f58043e8488d911a490a459c9eb0cd922367bb84db0e7252bc2b380570036604c05980d50aae470a3a5d54928d518262fd8c1c868f0234304430189a21d2c180941922e20d1a2bfd4f30f8a3ee4b2f857e8ffb247449794df2d1e5c0a3a5c4d10e951dee81198428c5318a446185408dbf51147b08ed089f34f5cb58849f0aee545a250c27b0de613e2023c7c504f6539c3af86ef0dbd006600c80471bb6006402395c6867719c4a7d411584620bc2023c0470032045419d8e4f262e050c2e184bd2eda50649a48b851b921894643433b8676006425083938d4a5db219dc4a11c12006419d8393094204543bd895b123a537c25e85bb0b561e7c2e183b9028228144b288c112b22844af488050ace1f843fe8b750a4e4ac46814805a51e19ba3fecaef088e522219dc4a100320cec3d78c870d4a))) (q (ReplayFast.packedGroup 6 0x36c20181630a8e301c382877b18322b9c6e0834910e20e9c5fa8805006a14143e383492212440c7cf8513182121c67e68d770f8d1dee20183ff01b6058c2a38c070e0a04c42de8d770f3e31343e381db1b820d243bd47c785461a8a3bdd047035a2ea23b5cf510eea3c8a21fc43f0a8d1ae627586b8876351541d846fd81b658c2108c3ff076208443d0837f19ce0a04382917a876b0dec1bf87050769192e6118c0709d657c22f7c5b314990cf66f28d0085030a048d4833c8b6310d497081d108622a4c7a282ae871702e41c58af68b4b190c23844b5905e486c3f744a783aa1fc2249cbf7189a2f045f48c073092312a1d9d7431f361fd218ac2d9238e124a145c7171bb5096e2d985df25121fc20edc19f03b607743f840db87fe036c42a824f088600643988f6d04b61d9c14585a507590a2e06d83ff10aa006412d876727e21a1c3e087311eda110c1278f1b07664d1c145831501622434b8d80368767036c1ff88550032096c3b393f10d0e1f043988f6d0886093c37982a50526298418a80b10f8e16c212dc0db0886093c12d83ad06fe2ae41ff885500321cc47b68dc684b7096c37e80da84bb00dc777811d0bdd096e12e80db07fe215400c873108863db412794cd0ed60ecc12d86ed096a0a2c2538dc6896b036c1ff885500321cc47b6876b04b6100c221824f062a37241678e33096a5b1212ec0db07fe215400c87310886093c12e8f6d0f9a1c1415283151b9202c416784b589a22cd212ec25d01b5123e2b380550166157c06a953a81b7597406d43a3807a21c215dc3230642432206dc0db0746349c15d43a3896a123c1d1915101b5123e3bd84b506f6036c1d1848f0c9600b4017869129c5192e3e5873506f6597c99a95912852562c9b994ed01d23f142b193cb10d602b4265803715ee0b02247c0db0ef612d41d189b9091e192c60481431b76151c2fd85fd1645123e06d84b507461dec247864b9f7227a439a837b0f8a1f8ca79985d12fe3f1413a915f0c960a249ec448f81b612d41d1877b091e1cd41bd87c512fe1f8c13a864b187e4f62325c145027a192a247c1430ef612d41d193d9048e04fc1bd83ff0f8a36fc5f6809d01363cb42479036934f53cc58a49098ce224224bfc7c52412472c89245378a6e2c2c2a348e38eb61c8a45ec789051e2caa450c6ed14b91216242984c8aab00dc2aa8f9c8ef7036c39587590536036c9bd83a3096a0dec9ec877b028a04f45d8477b82864f6225ac3ff0032036c3ac872b053612d406d83ff00324dec39587590746464c51183b1028a04f45e386ed21961c8475f854b0f123f141b582072e4e1f34a338a490429154e4d585d6896b036c1ff80190e561d641d191dd0286288c14d83b0895f4dec3958759266a5c9c5eb42bf917a03a206dc3a3057e0dec3bd8b430aa6036c25a82471c96382425744b5857e036c3e68e0907462d0c2a98ba7095f4db4bb240db87460afc1bd87c51686154c4bf89a7048e095425797f50f5216b453d80db11c6134445044af8f8a472c34884af096a2284b9d49a792fe2d0c15f83a306f61f149ec97b5028a04f4b9d82750c9525fe5a182bf07462e6412382551c9a60a44bf89a7204647cc63794349733154c5a182bf07460dec9ec97b5028a04f43f08bb1013e028447198370e4d2d0e15f83a306f604fc0a191f507621f8412385c30b7a16b41ee8b11019a285a53ec7c508da09e41f249858aa25562450c287051229f429b85468aa70afc1bd83a30aa61dee3e4827b05761a1c3d497f5028647d41ee87e126dd0ad66b08d530569192e3f08b430d2200dc3d485b92ee9154e15f837b0746192c974843b23265d1c8ee8b990aa5192e15f87c506f60ffc45089850462091c12a8e310ef629ec3d48671281e4d142db864b0fa936fe1ee801b0f52472c6df4e318b52553c5f684b91b4d2fb6811954f282a472c76f4985857e1f141d1837b11424cfc1ff93d902862fb404d80cd01b20dbc7c2898497db0e8c15f87cd174f4f640a1813d028a5ed43e2837b168650d413a920926da46ba5a1c4cb29fe4f2a503c18920a922865d38bed046238c43bdc77b1142281c3128b429c630afc5f68e3104aa091c1d18e4d86f62ec453d813d0b7938c61d1840a99271f1453d801b1dbe055c94383e708de067a641c7af0f5a39ea5d3cbed04aa0afc3e2837b174e04f48f94bed857e0e8c1bd93d92f6a051409e81430fc22ec404f80a10e4e19c43bd87d512b624745eec697097a5dd25d8c7c50dda1ea4bfa827514f52e9e8118e3097331f14b6c960508ce29b4b1e46e58ce233f226cd69309b11b7633986ba89d3464c21d92e906f613a2326c4bd237d12163d19772857f320c15f43ab9732157a15fc3ff00320afc19b83a30756382495a840b090a18242a384d1283217b64028cb8890b373c3e889651182256c45389bd0c9a2ec42248fdb08f239b40d48ba6881712144f481430fc2027c050983f0b790cde3e087670d0e5394b4c8e4d24aa190c36e86e508e21bcc8c883370e510eae1ff8019057e0e8c3e6840b147238246e785ed057e0ffc1d18e091b9e1f4c4ad80190f9a102c96d8a3917ba0eac649947717632ec45f68bfa9927382400c8a391b9e1f4c4b288c112b2227c3e68eb71d8238ac756975f19253b0622483c108ee09941a082ad05561c14297886b1971) (q (ReplayFast.packedGroup 6 0x7f489c440588ba1f147f3440189aa1002201c6452cf1100637486ac87e307f45ba43e988ae1f0cb3c90270c8a45121f2c407040602347e183dd9422528a1d7c3af0bfa35e21dac43d05a22c6a1a6c31d08ea0d321d8d71b0b790eb62d983ac875f36142fd8d7c875b1f0cb8a95a283f707ec100875a874f219c87c43a5998a549a1d0c72b0eae578a1cfc8af20b10e2e360955c84b71f14b8e825b07d90c561c587a885bf0c5416f439d8f8a038c2378cc8871708bc53d43818ece27221bfc46f2a650df6068965a86f74b8c932821886af5084a898724867f1a1c530432f8a9603a2187c76f0eda03a2165d4b714390ad622f978a84c3428413042718f620de4a6342618f8616bc322980f0fe20cfc3ba8d5f0b06188212ac2bd0031093e0988144848f167cb5941df83be374c3d98df083bf1ed43db8e82828b504444640dba84e3dcc06d413d8dea3d6209ccc5d0c46316a097c0e301ca118491040db81c60394230921c817304bc0ef92e908760df405c83f10f9209ecaf791f52f6a0474a3891e12e7502e6097840501b604e409e8fa1027204f40ef837d025e1f0497497450332098405c40db827204f406d8e092c6104e609787c103be0df421d92e90806299c09c8d2523265d1c01a86890db62bbc71a413d825e1f04127814503be0df4974812f04e204f4bb3414581b604bc0ef92e908760df41278145027a13dc01a82471bda10d416b96330b7258c47ad8557100a1582127c12f0f82077cba38bd3049e02e60ef80b904aa091c974812f15de1a241c5424f83be04bc1be843b0172093cba38e5b237a091c7098287a2da16f20efc12f080a077a130c1451931077e130812f080a0a1c0ef9023056a093c221942b299a0dfc9d394f0856b077c8f981df0b5204bc3e082b51a56408c09e81452f3a0b2a15ac1df188a04ba0efc6fd050e0ad41bd812f04f657bc9b093ad01b6077c57389e883bf036c15a83ff025e1f241bd828704f60f94af781df0d5621548928acf00c61e8c33886870fc24f642e08231097a2144b61856301465264a3a830f18821a7449188892e6a3702187cebd1a9e3b0c1a496ae856b04bcbc48a030f820ffc9f782b501b651d460c8dc10692267ca4c82b91172533a165c12f1ec21f0427b87a9048e479215ec76727be020cb4c82cb0b490a1e143839d073e0e845044287825e0a1c9d385a923e6408cbc842878dfa1dec14342b5a9ce40943218356850f04bc1f887c107fe4fbc1f8812f0f82076cbc48a03096a100c4e780db15ce0a1c2e185bb1afe1e8c4e14287825e1374143813d08010a1e2de901b138629ea108cced0c4e188c671412fa33604bc108843b2f6a09541f8885506fa1f14233960509d204941f34211825e10ec9b982112cba04bc1be843b25d20a1c1278a6713e202e418782b50f864db42d394db2b461ffc21a869105924e941c085f4856b42841688434850f08443e1812f06fa10ec9748287080604e41d78a6d2d2a54045b38e48850f08443e1965d025e0df421d936d0b4e568c14385ef296a5d14a6d8e49033a02e41238e12850f382406d90a12c610846097843b22e20ffc06d965d042204bc8f082b5140a1bf212bcc670c4e3522108c257025e0df421d92e90422091c14394351c6a1534ba84287acba095c1088255025e4ba412383a50e0a151c21d837d14f6478406d974723e65b7c14e86910a0a1ea46268287085e111c3f4866d03ca036c12a812f25d2091c53d83ff28ea11e445d891d1d9e3052143d3e506721644623874118950846097965d04221c1435280b923c20df421d92e907fe10d471985b10cdd095e733812e827f13ac60b412f874e04bc39a813f285661bc1af87a106fe52f450e41638e6a1d649bd8bd6827f04fc1f4812e827f036c656812f0d4a0ffc39a8a13040e1d641b58788825f5e240978143025e058c09f837b074e0cbc9ec82470f8a0dec7538bec827f04bc0a18163074e4f64123812f06f60cbc09f80db076a102c64984bd1712290c5c08adb16f22e343a089d082c704bc1d3814313d216f420580d930561e7c664412f81b6124c0b18257048e04bc3e2837b050e3a9c718428781b60a1cb1842b589a25c1415e428781b6058c12b8231074e04bc1bd87c507fe08440ed85470e0a2c741d683b1056a12f41da813d2e760a1c58543b5a3ea1f846b543b19a0238a47528e87140d0ad634f891d1282248c46094751b820ad49e643ad9c4e33dc75c8e991cfe0624275905482c7058c06d812f074e478c5d3412f825e098606d8492825f04bc13082470dfa4e9c811943523e509861ff80db025e59741d383b104c255d4a3388f5057b082c2a3870514921f1c325915284c31bf4097c3ff042204bc51c86370b5218d43b5977884230eb4a0c412f8422091cb2e83a707fe1c141da82611b8e0f7415e812e84c3033406c949104c10ed6068949111b504beb6f8165025d0ad61a48dc0842359741d38211056a0eb626885ed06010ad610881450a8e0ad41da83ac856b1c143f082b52e0a35b435143a7af120e9a3e3c7051492421a1d3c0db074e0ea4a6983a70ef7100c1ff8cbd019a081a1d3c0db074e124e70494292c610e9e20180db09264dcc1d391f3195a2264509449381b6124ca0c88f5074e58c496d83008927100c1f880db07fe1dec957855109251dee06d963107fe) (ReplayFast.packedGroup 6 0x1cbc9fe8c50886b0d840258435094a138431287f71b6209545138dd889c3012c1b08435094a00643978a390aa256043138db3144e378a252c04b190213843fb82550949138602580190e5e1544ac084a5944e323a21ac04b00320f0e39783b9888a1f8a1b0c04b003252fc51c86b08107012c00c808306c210f416885a526fa11ac2a5816286c3012c00c83ad01060b8c38383b9094a1bd46e784350b1a1f444ad88970b4613841b991df0c4e1f444ac889f12b6229c3118c9d199a45947ed83c107860864089836089c3012c00c83ad0dea373c2c687d112b2189c6408c871912323c2cf84e08b47012c00c83ad077232c22c6cdcf00965c5c65887d123fa256c4ac88a70b1a168c33d8e0d1c0a223470d45a399b633a44468cce8b1b36cc6f1964d09c319cc93b4435809600641d680830772129437a8dcf086a1f444ad8627048d12964fd9424886b363c6ab8c751ae235943d881890fa247547ed43b9916627ac439949312190856bff87f6827319cc93740db9c76289c6fb4083809600643978215075a4b6c2228083077212bc09c80db0fa10fa63ac8ebe8273012c00c83e9095e25640258019075a281c313813887d3313c3138d088773012c00c8215075a0ee2041c0830dea409436d8a2e877337ccaed43ad8eb212944bd87a30f3a1b0449642158096006439786932d86085426883b90b85085639787590f12550c14789411e36151c282829b1d660a9c507821481b7036cb32435b85ae10d2025c0b9009508d626886670b76170c3379897251e1582025d2a30dca1c1c11a835b087244fc1f48df300961ebc3d88d12809708d402586e51be6523435a89b686b708d40258df306b61ec4278435b8dca08d40258df3135e25cc68e423580961b943838235087244fc1f49665154a523211ac04b046a1ec435842358dca012c11a87d1291a576c4ad84bd0b5224bc2e093d70a7a369a11ac2350c4e1384684423598d60ae4627404ba546012a06dc7af0f6227c4689404b8dca1c1c02596192dae0d6c89f83ad025e05c4af493f88097012c372867501b61ec41b997f90fa1036e02586e5139a37cc34987070602151c70489c31a2618945c28d15046a12f406d42358e0e267c509404b9c1259943728707291a12f402596192dae0d6c89f812f2bd205c42e0404b8dca3824b3287d112b624bc9f1896110161a4c38383010a8e523425f867522ea012c25e8651139a282431486250e1a036c2938d631a0e360c52a858d0572438411a93d70b46480206dc5a90c6e505496b94f51462036a386c99f26ba358c683853d2e9d18a6497867518d6313c63882b921c2167c38693d70aee18a2504cc691aa2340c31282b91aaa4f5c31b902e93d31cfc3fe49c398a248ec640499f93d2267a403d7950a8d1b96951880714121b946f98ad513851b966f9872f29d226dc85085510dca56044908dcf2fdd282640386530e5e53a450496650fa2256c48e86e52bb5282685095da900f28244038df325322ef2403cdf31472382439794e90d264eac7578a271406201c3128d3a9413194c39794e925b628e47049835143a59943e88a0912b5287604182b51eb6190ca364a09acca091c3128d631aaa364c1bc8ee70ce62912123cc6b18d231cc63c8c7106f2091a372c5a90aa23e1caac84bd00621b9434b4a079a8a345c697888d1a6d27c611c8d9e93d30fc4bbc49d191864b7a4e1c6531be6318a4cfd3b31f721cd46428789142e15241ac47f78fee189c4cf49b98c4e338a4dbc9ab0c46189462e49ab9a6e189c62d499f8c4632224c5c033033925fe2798fb68e370e2438d494593f611124a0c75924a924de29e824c921b1caca5e4909a7422424a7148db8f8a1d9c4e0827b0de60cfa45ec7c5287d1f663e294f30eb24dec3ec48b98d0e3b42457cc791b5a34345388d9c91331a1c6fd42bd8b8e0af2446c673306505de3398ee702ee57e2444d4151c1921c613d8867811a5f8a221c45d0f8a537442a904f07ea1dbc13c8443280521561fa827b247a5c64981463b8f964e84b6781d9280a131c0a380310056047412e8ff70c7651b21eec203080e02341ee48518ece49521d6ce091b9d057e1d6815e86ab0d9c1aa982d01d1102ea0b840b092920e63f088bc8e371a3c8d5468b8d161c6a274c68b09d11ffe34393b88b031e8c2c047f98b565b923ecc737136d1f1e53b93b08ef710944a2476b81724cc2039c05500e51d5e07e92ac8e53127c682471b87125d0237ec35b0fb11bd639589368db7109c4c546c190721fe217ac1ff092d0a2eac0828b0e510b26a6e904f0f8a117422097e9306250cc1c195cb1c5e0b2487797ad05ea10c423c83a48b4b0b449ce907e89c30ae46b24401863e5c1a086c08902190ac620087c92b7e19fc375827b147e5904158953509c25c842d280cd1a8e4be227bd0230b5228147dd961285630fe4adf86eb09ee09ecb2082b10212351a356cb112c6910c61c1927f08611aae079929a8d3b1ebc3d68b2c8d131ea4ae485bc8c9739dc72946219682124a308c275235517d62cf92768bdb0fe489745b185ae4d622d7c1a30c21169627084cf12e916462de948f2b11114682590eb08a2443227bc6eb2f4d13a61c292ba892750140ec85a70db2580c0a343e3ae324c0c1f144798c8a5372221c3f50f3a1e9422e8a7d199110ee101871a8817)))) (q (q (ReplayFast.packedGroup 6 0x22242a3813f07ce29c43e284d713ba275c027805d0a1929c609f840493bb1b640a38afb243104fe13d813f181244bc14a84879e261f142a389dd2b0e446a09fc27b07ce121caf08a490f8a277409f911a93bb50eca4b87ec89af292409f86d90a0a446a09fca49041641cc6038c23027e57c2252c71f0615121e13d8be32abe09ec8c1870487c71f1422e83e329b90f9e4d7808487c35ee47664367a4e60e6a042c3e106ce02141fa87c508ba129494a8487070e04741f34487810a16fc13a8405911a16f21b3c3e107ea1f1422e94dd07c61294a24934b076e10141b3848716ba0a3c0ee81e10ba60f9c1c3929509ae17049228ffd20ea3c54826957d1f4d10161fa87c508ba53741f18279080a1f84a24849703ae2a142f4488d8f3e22321f0c3f50f8a1174a6e94490a8e0f8c42a850707c20a3c14689dc87c30fd43e2901726961174a6e83e321962154a2485070a8e110c24b918b03ae5f5c28683e10ba60f9c66b805d10550f86a41905f07c129b6018801f04c50f861f0893494d7023c781954a94cf1ebcad24a61a10a42243bc906e94bb1e8ca258a7a87af0cbc34083d728963e62526c89106152916af481710b7916961c385a4947f50eca3385050966186229ac6fb0a6928e6a3397050abd14d6874932d0e72134c29a4a31880a0da4aa64a238e661bdc4409675099a00da50ec14723e528265048685241d283e37b941c941313347fc95048d2b1a0434a84c913e1281e3a68b4093e31a0426d853b2cd2096453d801b09763fe24e3cb712262494a4e1c6eb0cfe1334bb4428b84f61d9caff94e50b0a0a2a26fcc3b006e58ac26f83509283537422e87c50d621bac4a049af8ff207bcb2493f48d1316a4502948f099e2bec34446298f9218a24d3c43d2c09267e220840492ff1b6493e463594ee18d24bdc1891b3125ce0c48714928348f437085e510a924d601391cb02c122263e484a504f61fe44448a7b006e1b942de49338e021e32471d4490c9e5372197c385065d18ee05c863b280a07643728146918b1cbc06a854b142d22bea0c8df5086918ee31d84928d7308e435c488d8f461e9c892428b84f61f144e088db2bfe1d9c37987312322231414546e5870e04743724889803e523c3d3973a90fb08e44bf4873847249aa358c27b02b2413c22e86b124d91e6eb9e971e8eff1ff449344b78f8a12da3aad52b0b751c361c1846727d10cbe122893485ab1cd4471875b05aa0cbc3904443906e413c22e944929e650244d3844301d11bd63e685fd0c46302c9b691408dcb09ecaf746db88ba5124a798b5d02f11b06762845d28925f4c5ae82f501d11ac60ff93c28c6f189c31185f9199918d63e2846714d518a6af7811d2e7518461c28f2a8a13035428445b1870618422a7c5a90a9e16c4ad78fbb1ff116c62d4854f10560e0c36f45a58b6652122d1d1bb044a5d7227ec15b240e3c7486b97c72e7213f43aa435d815e0d74a0d4081a6da2d02030c08100c1163629e89c68a9f16a49d38fbb1ff24d3a030c0b10282137403044bb89963c6c2a784ba89e33124265854f05fa1592270d7730c6a03a225bc46720cd1296018838504ea5cea21ad1f10f3650621a3c0b926da13448f894192aae0d1c3bf441fa57e4ada1e0c3e900310d86131821f267509c62a7803684ab16a4123c6472f01086678d945f05ae00da07dcdfd0b75036e397830f3009012e05c804a810708e44db404b809600641b0808301b603ec3d887d1232e37ccbff8131046211a410c8625036626dc7158d23145a5c442de844714221e9c2d685b1296108664ad891d0e5e28e42a891bf2b0212f4ab486271a8905deb6f85a910560ba207dc3730f621cbc3e88df32ffe256c118891d08d203ec62d89b725b6382462c859f129a19cc6308767096e107cb4c40fb8e5e15448df9581097a55a463040db81f6020c1b087b1009600643e891971be6256c4ac8131114e05dc06d867b0c4a60649d582550b7a38442ce978c81b737cc02586251962348c12a80da82ef1ec43e8895b114e465c098872f0c0628e42a8958102ee19ec3138e1b2df222220bbc6271bf2289c72240fb81060d843d8804b00321c1c3e88df32ffe256c4ac88a7113e10d412380fb303211241e09165144e621c40440fb8106012c6f980190e0e0d843d887d112b610d4123889712b219441e1825501f605dc65140fb8f621f444ac889f12b6229c22483c122ca09c4b888809043203ec43e885f1fa5091e0258c55192e32c412a8246886b1ec43e8895b114e1cbc2a89581086a331c6518e4f1dcd10d664b8247944e32d2041c3610f62012c04187d112ca230400c872f048e10d425285270c4a576c6b793fd24c2341a252c95b123a1cbc51c85512b0246fc25e956927d910d612383610f62012c04187d112ca230400c872f18da31f421a95db27fa498462744358e5e28e42a887512b0222bc3268ee6848f012c1b08019048e1ec43e8895b114e10d43128d631ade112472b8fda886b1ec43e8895b114e28e43138d65198e35c2123c3610f62020c025801918da31f463587d10892256cb3988a7189e331caed82551c12091a1b0c04b06c237cc00c8435094a3abc11884e108d2189468a44698e5e10f41688933016202bc624809b15e62c946e58469061e152c39244e19be6012c00c8a390ea213c2252c04b0032) (q (ReplayFast.packedGroup 6 0x42f49a194c31022206c17182eb05ce230c478908b215a495c9f290c50e0e1c74c6290ba8d4f033406a806d01a613bc82e8aab2162002402fcef70d92530c17182eb05ce422c856805f15ce1a9c861460d8ad642ea277c0091dee00e485f806d0d9242f4331929f1026206c40f88f10d9242f407580d11daa029c2ca8fc70ad62e62031c9711f8d002685f806d0d9242f407580d10202041c7c5905d0cc6002485b80630362069c7e3902d12e205c485d86030ad6274479d406382023e2c85e8009216e42fc083905d0cc61b24075918d1046209c42f88f10b2a031c9a64009801242e403680d5095214ac28089672185002685e856d020e41740808f8b217e01b436480d1129623ac474925d11c2207c76a8fc70566002427785c50b9a3fa40b58062856704047c5810720ba3b547e380eb01a2029c15981a70c0613d60b8902c874742c484583a3254a4712159c0eb01a23b540539249174905ce2ad90ba816f0414159406da17a43040368657217d01b6860806d217202dc7c5817320ba041c5d44173812601ac85e856f0d9203ac3668173217a15bc36487091dee0424858831d063242d48568bbd11d623a492e88e1103e13d485d84a3158e3d0c2a085d1205a180c7f4842b034513d607580d30e3a4714845821f27ca13d4171842b0c1a02aa384d0bd0ade1b24075870911ef00e43648815253d05ce8628173216204245d447578d9220549a146cd81864b7a0b9c09300d642f42b786c901d60c7c3bc8db70eae23a4473905d103e237c0b9925b020e073485a902d1dee3fa401c8b74816f01b485c90c10d9a040477b90bd21821b2447b80b7216d23de2b79754816f42ec251810320ba070c08290b100d642f42b786c901d602dc8568f5724ba13bc2cdc5c9217d02de02c90bb0206417408290b1020242f405b83a305fa4c9457343a39dee0e8c84540b7838601ac85e856f0d9203ac4088817103602dc42f88f10b360d140fb46cd8d9a206c47886c9217a15bc5d846cd82023bdc4da90bc80db42f4860856f11ee01b485d86cd1f16040477b8bbd11d620544dac55b16111b3686090bd0ade1b3441388f117791b3686088f700da42ec25880cd174e3bdc08481072162417418f8319218a42b438e91b3238a3b548458fc72f6e087cb75460d834e40b2036d0bd0ade1b245de88eb11d22054470881f00da42c4082810b02123e2c82e8ef700724a7a036c6c9217a0c7418f8319216a43148568bc11f164714845821f00da42dc02f93431dee041c36689b520b901b679d86030c1a01b481646cd81aa0334254852b006e140c8cf86cd2e352f060808ef72186431485e820f16135e0c85b48f7a17a43042b788f71f1604040818bbd1dee417485e86c901d62c225dec6c9217a2ec607585949613019447588e7102a030c001807891ef42f4860856f0d922c2482e810711ee3bda5d4cef7174f00e485e856f0d924b2a584d0c10386024c85e856f0d9203ac8be81e50d92019477b808b0cd22c22364c6c9217a42fc28f8ef7021242c428990b92186146485b820f218a0c7c2b8850b020e417433181011f16024c3bc80eb26ae3fa403381bf1e6d2e967e38b9992e242ea364d0bd217e146485b85132172035486193930d92083c3f64b8d836248c4bc9451d8a3a145c85b8b89a186083c85c4971834e40b408f8970970b44ec8164b81a986471417182e721163c7c8564b798fd642d25bac12501520b9ca5090ac936b3b547e3465f8f7257749bb87ee8cbb0bb44da8884860f197c330865d060d197e800865f12912dc67e2954c965b49e4b08883295f333ec57c8cfb0c4a1a9474f49858b5226122aac1990aa92c067ae875919092be63138eb08ed34dbc3b4487b90f6300a4f8c58b1a1525d64ba89f11dd6144c77649f18a2a145c8404975a0f63ba428f907c92832c0457c46c1a2563c5c28a91208c7702e4c0a863b0d820f9a31dc63b302a0f5a360c63b0e5a2a340c986c08c775874c0a80b9116a18ec1f3845b09be605405c863b07ce116c010803512e918eec0a83f50c76250439686c1b02a27c215fcb5d057d18eec0a83f50d8110ee22e83f5116a4f7431d8b2d077610ec3f086db01720274016809f003a026c05098150e4e098c0f8828f10325d4c5104b2d87ea02e445a83e7005a00ac05080d702c25d8c67e463b8c760fd40ad820317f2060231dc3f50c7522d621c8383307227622bec32b0afa22d4a844b2b965616f239dc68116f90ed639d8681076a0d42582cb2d1ca22c144d74b43803257dc4d64b418dee4ce2407d097101d2cd621e95c0965b1a4c2a34b2b8b5a1e8c2e184dd04312c8e5d28ef30a3e144c7784b1d9eb653cc48f80e8878f0f1c2074b1b89a247c4337830128324b6c65c87a70cce55246fa93cb088a040c98282ff14f6160436b852484bf097c125803696172bcc21b4af7a92a1e1a111c7a9044604ac76c4aef823a12b444745dd8bba3d524b3c5dd12cd2b9e10f80b904c527a639a89e90f112b5611c8375279d178e2f185dd044511c606980d108e12b3e2b58956885310a4a2b4ab991863cea538c83f11a217442bc90790a7d277601f80792f0603d483049d783aa075c9894889a74a5192286d3b71835121e3b3833e827f04fc26b8c09217e143444484868a1b44bc1db951d054e0a847d290f9213a0f8618d83e089af) (ReplayFast.packedGroup 6 0x3545428f8b020e3bdc01c810b21621b24075908b201a4d0a004c007000a1e9c30d90bd000e43042b7800501a204ac914819b216a10b40e790ad00123e2c080810502063bdc858905d26fe196c23a885f151500260029229216a04ac068819b085a42b400390c1039e42f42b780eb001242c4085810920ba3bdc03288f72f650026002812b01a2066c21690ad012e48a485a8327000e43040e790bd01d6017c77b810720ba196c004807a80bf42f400390c10ade1b2401c98cc8013001c86090bd0cb615bc36480eb2f35001e00286c9217a03ac004805f20ba03bc00390b700da3bdc4ee803f1022204c40b884b103e217c03e902d00c646345a981f31f161944082837d2162180c23a8191216a045c05b4063800e42dc364805f00da3bdc4ee881b11e2205c42f80050012417407790bd01d6018c7c58105216202241be86511b6e07dc35390c48113001c502407d800e42dc364805f00da3bdc4ee88111186001485e80d10256067489d807c80c7001c85b86c900be01b477b89dd1022230c82e8005217a03440d38063205a42ec095819d0c063cea036c00700be417400280d102023e2c03681a7205a04ac502819c80db001c85b90bd02023e2c08490b10d92463441388f12f7643143f590bd02023e2c00390b7231a208c42f810921620014004805f20ba03bc07592ed2169001e85f806d1dee04047c5810921620014004805f20ba03bc36490bd01d603443318089034e018c81690bb008a615c2b586ab082210b4000800712d242b2044c06d1dee0014004805f20ba03bc85e934d10c223c408680890952252c85c410da17a017c82e8005001203bc9a6885b103e01b477b81011f1603ac05340ef838206fc85a80b79a223fa2044c1011f1600143d087a7019a010c020908b1f8e0484963406d80be417400490bd01aa034403a80891fd206fc85f866301de42e425485010a5201b440b881b10be23c4925810d2176018c05b8f8a80c706c4031410da17a15ac5de40ef8b9a19aa044c07500be002400281272606060c002800901a2049c0b386c9019a017457d84c7099e151a02fc089216e033406a80d3155642c40688a851f16041c02f4089819a03540698aab216203445428f8b020e3bdc00287a10f4e1b2485e80eb011240b48ad94c303560b8c1758fc72116048402d888f0ed6126c34984c48113034406980d5150a3e2c0668aab2162041c77b86c9008a530a03ec6030219011600287a50f421e9c06982e305ce0222004c005217a171400490b7008a3bdcbc188111036234441f88c311e2254c85c85e5217e3fa403e8329216a40b4b9f812b1f8e03bc82e81d10c061854086cf3b217503be3318acf227642ea022c009216e171436490bd01d604240808107008a42c47c5905d2172024c2f290bf1fd2198c03381bf171a20a47e390c501de208447d85fe81df00143d090bd231a4ebc0d382e305ce40b4856877b1ee5011600490b702023e2c02290bd0b8a254c46988e1103e0aca004d0bd001215c42b68b8921890226ae690ac80db3bdc36492b8801342fc004806d000a1e843d386c9217a042408390b120ba198c04485f1095214acb9c86b30fd61d4c8624089820e41740808f8b021242c402985c5000a1e843d386c9217a03341ed81270bca17ac85c808902d63f1c0d88041278e42ec2558b11258e08ac544830b18ad01b600485c50d9242f477b806d20ba198c0778fe90bca42e495388f30bfd03be036905d0d9201f48cc80c7902e4ae203ec5c5000a0ca48f3902c80db171400286c901aa03440698a851f164d0c40888d1107e01b47f4832928ba40b2036c5c5000a1e9436490bd01aa0f6c09385e5270a42e410081ff127a2b1c79f87eb093642ec2138fa90bc100262e280050f4a1e843d386c9217a035406980cd216a01b47c5800920ba041c5558ef721620c7403e81c7039640b47f485e521724d0c40888d1158e42ec11183a280fb3bdc01c80930d9203ac5684009a16a07940048ef70212125c85f80091dee04248588475063a07040368f8b0d9242f4331809301de2ba456e810d132900260e0806d1f16024c2e280050d9242f40758065007242fc3318009253e204440b883f11be217c193844b07a2054c8168fe9085a4d82036d0bd020204140818ef72162417423a81c100fa42fa004c66325b24a7a002d0bd09de3e2c06390b7000a15ac0b9400589de3e2c85f80091dee040c82e90bd0cc61b24075800526b64a7a002c1bd0b8a031c85b84ef1f16040c82e80091dee01b485e80cd000a00ec01e8fc72116087485c866b1fd2179c2ef8aee843b06f42e284ef1f16040c82e80091dee01b436480eb0bca3fa40df8630837b031c85b90bf00123bdc2778f8b0206417485e8663020a42c4032806d0d9203ac06880cd0e1242e42b6821d218a0c7c3bc8db70a8a61644738fe9000600ec01e8bab11be3f547e3908b216a06f408e83df205a12b4447861302e108762778f8b00123bdc081905d0d924ae485e84ef1f1642fc081905d0cc60414858806d01d6205c42f87eb043a42d2384c0c7216e035425485010d9b14a486140c7a17e002477b84ef1f16040c82e90bd0cc60414858806d0d92277440b881b10be23c46db90c5177a031c54586a788ea2de2277c6a7216e033406a806d01a613bc82e8aab2162002477b90bf0d92))) (q (ReplayFast.packedGroup 6 0x5685e90b7002a146485f4015a17a42dc0028fc7231a208441d80f328c6005484d403f800a3f1c0f081d703ba3fa482e902d034a3f4a003d783257e2b3a002c06d00de00147f493a1226e19ba002c00500de017a002c06f216e42fc0028519217900160a48005217201bc036807d205a001c01f8ef7009e02e40a393a10b761e7c3d386690b0a02347aa403fa0ba01bc85b806d0ca2000403a803f0302205c42f83d11f16026c02a92450d7e051a003c06f216e000405590c103ae42f405b8ef7000e030c7c58571248a4314982908d0eaa01ca05bc04f02ea02e40a340ab80fa40b485f806d0ca2172c47f924080fb01bc03e8a0503a101f603e866900d901f603790ef0b7500fe01f929e800b01bc85b90bf00da194428785bb024600147f485cd2c7223e4468883f14e22b1c19490c1170a42ea002c06f0b76048c9d090b7093a42fc287913720ba1964860930302d63bdc01f80f5000a01e2037d0bd00de42e485f8513016e02ac77b80f900fa03e485f85130ada493403640aba17242fc28980ab09a22c1205bd0b9217e144c2b6806d0ca217142ff88f911f623444758ac72176156c7c580f30b2901be02e90bf00da194400084a901da3bdc295808f233a05ac7f480a9217a19a405b85ff160a23e431f8633107e05c403740eda17a04247c580ef000f42fc28f9343103623c440b885f1026207c076806d0ca216542b785710ad6430486290bb227602845c0902d21620f44003905c821342fc85e810d1dee03e428f841f0211043685e805d000242fc295808f02d62f247f480b70a8d03be254805d217e01b43288001006200ac087811d023e3fa481681c501de3e2c85e80890152053c42488f102123bdca5d808e821342f485f806d0ca203e428f80a68113142c2958ef701f20222077c4a90d9a04747f4811f205a071408790bf00da1944054814f1086466442e881707a241748ce8ef72686031e28f90bc80fb01f447540c380da1944c2f9782814f156c30685948113156c9ea90ba80fb4b2477b407ba98a304a036c131217a42fc036807d217202247f480b701863bdc07c807b0952029c6068143030235f466081e5015217fc47c88f3107e205c19493432f4a215c0dc40a98b8a172c28085852181029e03e90b900f612a42dc90bd01863bdc07c90bf00da02247f480b70002198c32b905d218216140eb97390a02467c2e280a7205a0ca48cc881726865e947c5908b0136178cb558208814f017404e811f15c23dca03dc0c31dee42f485f806d00fa42e40448fe9016e42dc5029783102220fc03d8663014e41742e280a880f75e0c40d88f1102e23cc2ff8acf0b8a01ea061d0bd217e01b403e90b901123fa405b8067233a417407e8663037e2c3486187f9054e3cc485890c51b6e15c418f8802816f019c28c851f216e430c77b82a1054e083c8ce908b2162431482e80ff0ae20c7c3bc8663037e0bbc7c5855b1e6e026485d408980da42fc85e80010112146428f90b721863bdc2dc816b14d5022685f90bd00da01f485c80c32182195c606816b016e3bdc044919081874d5c50291a4816f42ec860870f1caa53f45b14089a17e42f428f807d217201b42e285e52182195c60685ff02d223cc063905c80fb42fc85e800100fa0224331865720ba43040eb8169041101f603e85a709c6469a054c32903a240b2044c07d0b8a42fc85e851300da30342ff816b11e64a9c77b407da17e42f4289806d160a17242e6807d21823fa489b81e126ce41743318b0f198254b42a387c50d1101b685f90bd00da4db426890b7140a02a485c8533011202ae2e6807d02d63fa2054c52d1dee5e0c40d88f1014e2b3c85d94670d8a43142b889568113134450290b726da01b428590bf217a022485c852d1dee5e0c40b88f30bfe029e331865720ba43042c2918a8113134485b850b217e42f427189530a66235c47985ff0cc6195c82e90c102ea075cbeb406daaee01b203ec5c90b9a43043418fe880db1344a9c806c80f7464485d406f865240b2002c005102501b605c8063828e017e09185ba808b02e421a4043a61221aa01cc4352a39002628f90be800f15c42b790c516264302002c8c900dd00060008f8b02023bdc03281052162001c860804520ba070c85e865b001215bc00286c901d6034402190ad00720b8c95c834d1022205c40d90b510be23c421481f712aa40b41a2925a808701940e1856f1eae205495c403980023e2c0808ef700ca041485880072182011482e81c3217a196c2b780050f4a1e843d380eb01a608ac16c95cd084e40b485a809508ea5b9a000c0072182011482e90bd0cb615bc36480eb0126165447488e711da207c42f805f03ea029c00080430072030c8458ef7053242c41a180aa80bf017c7e3804520ba002406881a709e9017e85e80072182011482e865b0ade1b24075804103625b1c0534045800e430400280d501a2034c542810b1f1642c402f8fc700c6213c03682e305ce0114856902d039208ac16c81ab02264cca036c0631042034406980d5150a3e2c0838ef7007203ac054406381a2034c06a8a851f16041c3ab8ef680bf002400390c103a240b40e4800500be088406880d301aa2a147c58093020e3bdc01c810b216242f400390c10ade1b249a18bdb10260c7418c881f216a42b421382d905c624ea02fc0d101a6) (q (ReplayFast.packedGroup 6 0x1cc4393400b806a008c13140099fda3c5a003c2312aa10016015803122150006000801500de1b3485b4001800e00140009406800f005400385010966000400285c0800f000485b803f1dee005402790bb0b0a42f4860851b2f06001c58288110c5a2ae2000c03f1dee005425480010b8a140485e85690b0a430485f851f0cae0132000c009007e3bdc85e80f9009e42ec00a90c3041e43142bb84a9000a3f1c01d800b20ba000485f851f00f2206c47897bb0b2a42c432b90c103ae17942c2973902fe2ab436a807a801342f401f8ef700122c1201fd0c3217e0054053852b0952002c82e800100a6023c0b78fe9015200147e38111009e42ec85e856b0132083c15082a7218a422c858831f01fe1de446a9473039a072c85690c1216a161456f4015802a00fc85c800b20ba013c85d80051f8e42f402191851dee2f5401d80f90081010e85e80150016417401f81d32172013c85d80010ca201240b780431f1603cc8bf850b00bd012685e804f217642e42b98ef717aa013200ad0bd007e002c82e800503a61714abf90b9217e00fc005905d0092461477b8517000a3f1c01d80f900f22044409881f1186172486085c5002a42dc00081d3041208340ab80651f1601642ae91a32a050196005905d007e074c85c804f217600147e38dd1205a5d2c9244049a17242fc2e2800b20ba00fc0e9804f217615cc32890bd0a2601340248ef6809b00147e3803b25950126002816f080a059201fd0b91fd220b485c804f21763fa401f8ac7014a42f201fc0051f8e044402790bb094615cc00088d311ae23848cc85430a7e0ca4b9f8707218240b485a809d150253144a8842b0fd20b2a00ac00b20ba075c02790bb0ae65e0c07c881110364f0446188f1318a3cec94987410c065a74862400b802a3e2c02690b70092002c85e865b0c560794000803f00ca01ac77b90b92a3a12a433490c3054e083c85890c50ef22d8486687df0dde1bdc07380e516ca5c1427e804b16a100fe00590bd0cb603f402790bb0aea070c04c80051f8e00fc0d99340807f00547c5804d216e0124002806d1fd201f401f8089218a0c7c19290b11e0e42b201fd0bd217200fc052c513217d00fe02790bb0946497485e803f1279022625494052c7501f600a8f8b009a42dc02c809b001642f432d80fd038618ac02790bb000a3f1c000885d11d607cc0fb9187034a0d14059902d21620be4181812529fa1ab4a95861880db002c85e865b01fa070c0028fc700da42c40448777014a431403e884310ba27b203ec0051f8e044402690b7009201f400540a5862e00547c5804d216e00041958325216a42b417c855d273e0dba044c0051f8e002c85e865b01fa013c85d85750b3223ac4218acb217d01b60028fc70222013485b8049001642f432d80fd009e42ec2ba81c301321004862806d0b3223ac421807daf2614fc2e294d5217101b60028fc70222013485b800b217a196c07e81c3068a430c0fb820f10ba42e4421853e809b00547c5800b217a196c02790bb000e3bdc25e929c8093002c85e865b01fa013c85d8575000a3f1c285804d216e012424f8a68809b013485c80151f16002c85e865b01110136285804f2176128c00590bd0cb603f42ba859511d600fc92e893c807f166c005c04f2176002c2b590bc801742fc86081e500fa4314005851d1dee42f400a80a51f15002e03e90c500da42d40e090bf2182013c85d8099000a3f1c000800b1dee00ec07a929f018a205c193885f211a00fc33190bc801701b485a80c70016013418e80b72161002e86081e5000a019c005806b1fd242e400a8f8b018602ac85b40c781fa42f2026d0c100fa43142c4806d216a070485f804f217602640028fc7000220c444980151f16026c02680c7034a02cc81682e303ba03a419992512161031e0e0804f2176026446f8859269a42f203ec07d002a3e2a062c065018901f685f90c103ca01f40638ef7014a42f203ec06d216a0cac0e0804f217602640028fc700fa3bdc032803b01ea0316909929e80fb01bc85b806d216a0cac85f90c103ca001406190b900d642f402790bb013203f4331807d2f5d030e2959357181d02ae02790bb093e00147e380490986231c46688c3107a150409a8603034a53f481640a7800a170a036d0bf009e42ec0028fc7217a005407e86631f1601b477b803b000e147c94f90b7103601f647880a680db00547c590bf217a198c07e90c103ca00147e380a500fa42e405590b700da253a055d0c30a5e02ac05bc2a7218502ae0f280151f16430485e80a50002026c54090c521621de4655878b0dee151a03ec00101362a0486281e3009e42ec2c2807d01d22a9c18b8331215a42c46db877911de1ca448590b70e9e12a42959364814b42fc002850b0a32144ca8e90b721724d5c0be407d809e00047c881e3154e531200ac0051f8e06c400a406f800a36aa036c8cb11d6252a027c04f1f160014b1b405f800a00040e9816f011e007c029940702c1013e0028fc7036e0052020d2eb00f1005603680150542430a00ad0c300da422c0028fc700be044c816809d02223fa400a90bd01e6010400082a71e0642c40b782eb25fa42fc82e88250cc602940aa8893018a070c85a834f21822a04027406d9dee00147e390bd01e601049aa405fa17a03cc0028fc700824a32027c7792189) (ReplayFast.packedGroup 6 0x37448ae405b89b6051402d81ee837f02e420741bd92b6225c0de839a81e706fc079812a837f1a944de41bd82624fca0dcc1b9037a5004951918307f611c410341bda30606e43b086a523b24c84152829f11b202bc103406380c6170a0dcc1b91c122eca0dcd7e529c22eec5d683730372246c44a9569097a449c2e141b98f6619cc35296f5176903161d480c4800b007c00241b7a6f62c020dad0e9138506661fc8870832f1cf427841938d1e16c2061c79f0185064639a8eb281c33ddc07041839eee26ba0c0c3f90c2105fe1fb8b6a82fb373c0ef4175848a1a2a0b4c7a704b5054e3e287c6825b064c15840c3825a0eca054c0a92005029605592a3014902ae03d8d9d02d2030c0558d9b00f636740a986750ca62784b11415382d202ac6cd80df02a61f544ad891d154a1a5a0b4c0ab1b3605a40258da282d301ecbf28d9c82af029439b807b2d8636720a9c07b1b3a297c1d7874d179d02ae0ab807b80f6054c6d080ab2bb501ee6d187ad02a636846b880a514be05a46cd8673009657643e2895b12ca24bc4609373087a05c4329807b097a576c12a94152aea14f4385873f0082543c0b9c46f06a505c649691f9121905a6a7780a482a7029452f81531b360596c0984db14ba16ea0a9c16501be35f46b881691236248493d891312c2054caec8da282a704ac359838d2bb636140a980251aae331c3294169954a55a20b2d4010149037e47a95da814b0124052955b1b45030e7a78da2814b34240b48d9d0186366c0b8865302ca037cafd8231014a576a06fcda1135a037c17295fa82e3030c6cd81691b3a3b9c32695da8187030caed84db04d5030e0b48d9d0f5a342432981711ae21f44aed89611016258c6d080c3261505c639c8171141e36820b8cd090ca605a46ce89ad057253a4095416fa2c60f2cb454169afba366c02581690d0e09ec52f95ff02d60a2c27f93b91332471c01080311ffd05ae233899882d305a43a3804882d35f740b241678ece59020b2d5db1b36194c33a8d0902560ae42d4816512621c4429e957516ce17046c284bd0f5e01ea0b2c653123201ba0abd7dd1b39055631d865281571ee452f9373014e4b4c37f95e125ba02ac6618f4682a71f3452f916f0f7e0fec3ee84d6829f119c1c19645257a58120a4c14904720d24179814f036e0e6a0a7c897117606d42c541498472221444391cd117e21dc1cd4135933a2a7cba641119fb2442479c8fb3227a0444843412b824a23d4c0c4125824a388409a812b017235940a482671b65052609597dd0256386c0a48e1f0dee049471081350f5a1f3c4ad88972dba08c405c8d65073604c4a824149824a388409a812b0292381455f873909b61364b348e1d07ae116c26f4149824a388409a87ad0f9e2594460895923a62584492895b112e220c1db80b91aca04ac70084eb004a3874340863b16fa37e41188253072a0e6c68e87990692162c2ec881d05e504d609a8e21024b04ac37c8124826b04ac70085fb09923812095ce01157e38640958e2100962fbc09a85fb140e381209ac135017238646b2812b1c42380464f8abb0faa53646f9895b047a606448e8897125e16a433b8397301a1e5c34b84bd0b823e1caba89371c3904d670c80b91aca04ac710804b17de04c4a028e050f5e1f3c4ad90971a3a247455f85c3097a537c70e832f297504aeaad8bee824f27ec8b84125957e28245f7411183623f82086c5bb0b861e9c2d5835b1ff104264ce8ea281ff035c471831081f3029c2d040f38c4e2e52026d4d10b5250540268b7e81df22d4025405b80b6018a076c3830749031e320864306b1031602d81468187029c22240b78af61adc4df40a98e562bdc4e440a7875a02a4b0b80a7014a1cd4aa08d950e6a1f9414d40a98e6a550489a40a7814e27d4add8a22814f1cd4b0b80a504921bdc05385a90dee1334052825926165dcc5798a230332187c21b854903c62dc2052d6170e6a01641d693fb0dee59d43d187a50f3a1a140539773073e0664add861f086e15240f1899a80b3029402c87350aa2121482f896b0e4a15540cb89870eb50166b0b80a929d6586405280a9016e006402c40b78e6a55041c18ff108ce1f14ada98292b9e543c8778199162a158c2af84cb015a00dc50e822725cd016637787350152157c38085471fe22d9c2b1805925ca585c37f954115f244d43f185a904aa132c37e861f1f8a2bcc0cc84210f12287401b873f0fca089c97381df2c36095c3dd8c352d5a1ae41b98dd28153029439a9541014215242a680290c2a02dc054802116161fac0f18bd6816f00a43d087e9086d02a6bf084b90e6a550401498970a9a02843d480a915e502ae3248b708153137450240a58e6a02942a8854d015602a4c4b937308461bbc05b87a9296e1a4205bc0a50aa2152439a80a9016e1f943c440b7813e19247e240ab8e6a585c0528551014e08b411580a9312e1cd49b487848153550401440a785b6593c9a840a58e6a1f8c212848c811308140fe82b51eb603a203ec253076901eea46865280f310ec329406f8d6a537a036c14509b61ce40a087f9179601962b380b32b42157a02fc4ed1b421a94293404fa4d2537a026c0552b1101265c886270c4a2f3c3528bcc8087119c1c1935880831cd43c4403f99b213ac665403b8f5a22dc35d4015805a027c00e80a104c6))))) (q (q (q (ReplayFast.packedGroup 6 0x29c5834205840202e40e686930bf217f42a3936d18e105fe05c81cd009637cc0bf95d9009227543588c7882ff012c82780b90e7e08046f9895b123a24bc0bf805f12c2202c3be820501de07343118ea718e5081632996c1035505fe02582011be6413c39f80b9039a1a4c7a6865302fe1f544ad892f2d62267415b943318d505fe7a680b90bfa016c2a3804907ee05fc38081f2840302e46f980a4839b37cc31381cc83fb116457a41f7803a52a20f9c36306d211740f98a3083eb189c4e941e380924a5c07941d183a2029202ec05d05d23d7a0eccb25131610ca0cbc7370fc505764bd8d688243051c09085ee829b00dc57997e6825b0fec98d4015817204b43d28385070e00540ec8731029a1c9c04f80372d6a1b620a6c0a104e100562d3882b025a0e141c389fb0e6200541208216802b04b43d280b9029a605400a414d825a0e141c38197006d04b6a0287cb0172538c347868d029a04b439889fb02ba00dc12082970506481c0a3415d8b4e5f02096c9fb0b4e4acc7fc812c829b169c01c85ba825b1cc495986d9111e54c40a3403989a202e401c803109b6049c941403983ea16cc0ae8387003e00c43e580b91dfe124c51786e507ea4654369812d054600e40478107216605344fd86a0829b034c16d8e09029a07145308bbe825b0e1c05c849302ba1f2c77f85b300661b941fa802b003e00c412e858504f60fb40f19195025a0fec08f82af1f8a124c3598fa10c7a151c74097f70b1e457437a963083eb00c401580331ff107ce04d809f013a206487d8a2083cb11741fa86e083bf170c02985be83a743bc2c841cf97be24520c8c0b313f64c02085c6af0be5040e31380a4819b141428380351915032e06684410fc227ecbc392e10206032c7a889d7150a158a066c7e12f0e27ec22092e10206032c4eb80cd08821f844fd978725c2040c06581451ea23c04542810b23061f84bc393210f72159c02e81472e360a7c25240cd88821f844fd978725c2040c06581450b7a170c4cb879f0f4e1f6c4eb8f01019a137453d829f05261492081c97f0a01032e0a280cb0fc203ae3ac94b8819737bc0a287e101d65604220820b0ca23d4497089fb05c61c142b182ff150a032c0e540eb9bde074c0c88103088205143f0820b0ca23d4497089fb05c6151c07587c5019638cc0df82fb05ee0ab2075c14508824b840ef871d0fde3d1435140cb8e0e1e743e2872325de06fc3f387e5223e443c87691331ffa01ac19180970af2073c2e8862f121e23f493180cb058603ac87b881883bf1f84bc3922d0882082c05081451ea24b840f281df03e60754a3e86a283e71fbc38c83b083a7040c050814508823d44970820b0f3e16ac2d681d303be07965498ffa83bf028452681cb1509074e3cf80a1059e1c7453d87ef09ba3d1429b41918206428c0a241038882082c0a281030e3a074c0c881df04f60af20efc7e129721c120c8c9fb08821f840a2871d05fe077c17b82ab037e07940c8870483cb1f2419f41df8fc2041c53582951e061e7c19f96cd0e09040e0e981032a3a0a9c185410383a602842208f5103be0c2c081855b0d9e07941498be483cb11040ef830b1ea24b8454281d5055656d40df41df888205149708a9306be266438241d3b00e0a7c5ec8546828b048c220820b028a16f42d585ad040e033444841458fc25e1c091844125c2051436c85570612158a0a2c4410d4a082a091c7e108823d44970820b087a5e1c091814520463dec31c8aab150a0c2c8f982e100620cd20a2c1450fc21104596820a828b11047a892e1150a075c333820a824743dc5ac810b266d020eaea81e303c2080c6ba81f9054e0a6414681ef1ed23732032cbcb0ff2051426d87390282281403240738172017a036c5470bf639a202dc05b0d2601cc04185fb00d9020e02d804b010601cc091867503a6189447287f9291a1f448ba84bd12b6256411885bb0b861e9cb778a571b0637cc8b98d2d0a42380a0e9c0830246016c03981d306022f0a0e9c1d3017231c20e9c9ef297600840258eaf1be608c462c827506ba074c3d68b1d19a5074e6f98c5913de19d4a4687d1097a256c4ac85bb22e6180464d405b8106074c0ef805b19a1077e312805b1cd1074e04180730bf6016c036c3010a8d016e03680b900b5048e1488cd481071a94039c0730bfa17e431b88f5160901ce0e98ceb178a02e43d785fb014a54bc8f884d12832048c09891970fee1f448fe895b0f2e0dd444b892f02560e6c96082310ace07bc039896d15c6020a0e9c7cd204647cc5028131097a23d4524864b028602948cb8dc328b6074c0f7868904621eac1b341d3ac12151a0e8d2970255073605c80a48397190c253978483932c5407487ef06621e220e3c5a7236d07165c78baf03da2eda0e1d61d0031069638a81a5252d06ae7db865282bf18f4a34950d02be17ca0d3d5e90b7900e602a8038822f44bc2e283b7013a027c04d905721ea3ecc08b9011079e44f40d38fd9035647220d3d12f0b8a045c808809f21ea0f4c1e782bb013a5c9404d8fb3076e4e2486c90ab248e511a08bc09b1f66027c87a809d20ae00ac89783b72a0e045c4209263109a070c7ec81c5079a44f4b9293750646511c0d390ab263a421a0e2c09d20ae541c423921f013e43d497190d883870edc04e90572a0e210440f809b1f66) (q (ReplayFast.packedGroup 6 0x2d6103801708e60064aef8079840e015c02d800512b6229c05c801708e6006404a809706e20e0c077853b046253e420d8a4a80af081c00b84730032015c1c1846715ae5f242d386d080af00144ad88a7017213240774005840e005c23980190fa21f543d6805b08f601cc02b800507061d1c1038079308a26ca03cc7452b29015ea53911309ee5652002c207002e11cc00c87d10f5a11ec02b827b040e005c23980190faa016c3e887ad0f5e0edc04c809700f2068c00291b31fde21148574079840e005c2398019076e003c05f80950132024c04b8f67207a40ac2ad91b304e640e481d903f18f621d202bc207002e11cc00c87c5044a015c03c80e308da16ba03cc1a3044a0b849e280312e860fb202bc22500ae081c00b847300321f443d6847b0faa016c1db807905ba46ec05a91b3200e566a05ac2e3001e000c05f8095013240a4818886504e501e6103801708e600643e887ad08f61f5402d87af076e02d406080bd017e025404c80e708da1dcc9e98079206221147ef81510bca414202bc207002e11cc00c87d10f5a11ec3ea805b0f8a015c10f82252e9248dcbd5973d05fa038c07385af1a9a01e68d9953b2b35015e103801708e600643e887ad08f61f5402d80910132025c03c81a3000a13fc8d990f31f260e2c362805701863b42002c1a3000a042a03cc095012e40d414f904080e7081c3ea8e0900b5005e10380170fa2081c0398205012a026404b87910f621eb423d8079030e02e452c904f29ba5f6c39f862b03ea194a0c3c0b9148d01e610387ad08f61ebc3d8879100e6081404a8099012e01e40c38a87150629e4b9884570c56409c307873f0ece240c54e418780f2081c3d6847b040a214c1028187040e1e4403980950132025c55b8acd209e537439f862b03eb240c3074187840e1eb4bed847a80f3081c3d6847b002e081403c820f0faa5f54bed805a82ab18ac3074079a12222a48e682070f5a11ec3d787b100962a0c4e38a9480e7081c00b815500e608142018207040a01e402580172fba2c9c53389771366151c1ee8b5480e702e403986a503e901ce1038079009601cc1158ac280e701e410381870f62005c0394187812a025c53c820f030e527a03cc207002e081403c97db02ab1f443d6847a80f311e402d87d480e71f441034017840a256c4538155041a01cc05c88a7132208ec49788a71106081c049809700964f8c00b81cd20ee01e211dd61901df431c5314073840e2dcc0778ad3212201ca106c0b9041a256c497889711060a44c17823a8563570c07c423b94de08ec55142918c7611545c18271059228f2138c0990126025c38882f10cf208c4929847a841b09c41064115943e220c0498097022909c605c895b114e4244121805e841b283c569415592b608141038155009609c410682e320e2468a106c92f0132025c388966706ca1e543cb847b0e7e240445380950132025c3e094e50fde18ac22384570c1e107455b86a5041a04aa138c2070096256c49788a7012a025c138966706ca11ec39f8291152a28dca4387c120a62b0a148c92f012e599c23d873907fe611c44b8883055e0a4450d42af8126025c1784271840e012c4ad88971106024c04b8271153a2dbc51d80b90ca6477c0c382f084e3081c0258271146e41c450d868116fa256c44b823127c20a46ae88a1884e30a4405c82708523081c025895b114e220c049809721220bc4118873b08122b0a138c2070096256c4418093012e298c08a873a82ab081c4ad892f040a05549f18271039a37cc05c807884e308141fa820512b6229c0aa80170122267a135c65321222b3200bc693040e0254049809701de287c8488a1907e60fbc76d801715ce3e3c81a9211284d055605c895b04d609c40aa895b04d6229c84882910c762b32148c09108722762138c92f040e025c4d68365261e11ea135c8a70172298c84888b5158508164f386270c4a081210bc04b040f09ac10389832ab6085a0fac1f5014909ae10b955b04d653844c6426b842e09acaad82712c9626ca138c093012e4c42135c0b9042e099eaad8048848318ac56442078482081c13389f30c4627e2133c207048218943138b36840f02e4120820704bb296431289d2840f199c3158241040e500412dc9e30c4a2ada103c217040e025404c9091041e22b409889070b7a167430789f315ca06cc45289a522de2a1a120c25b0c4e1a9412094010255096e120940113c5090612080b90456274a120c62701721a94052822bac2a083a0abc0b902ad085e50a82170c4e1a945b44217842e2852111c6b71edd082604980970411040604880e9076e025404b932f206a2a140808105079e0f344a342218e5e08d210ecfdb148d08269fb96cb0b15081e8a68223148208745c3820916ee088404a80990126025c9f094e914e62b64a8f88ab110e24ac10382f106761c42111c2212345085e3128b4c8413088410e8b870412468c5204209842e0822110c21d170e1f8405c8a7322e24c64520821716ed087610497131482024c04b872f0fc610e456c90911156221c83b8b77040e04541a842178126025c835420f96f64242106c62713c5082605c8a72840f024c04b907709b62dda102cae50d4a2bb20e6cdf3039908060278652839b080410287d512ca23044b0880b02fe02e40e68c6d2bb60b8c05c96db00be) (ReplayFast.packedGroup 6 0x28cc2fe89831cca2892009c2070006256c00687d10f5a11ec002870d0516081c001895b001a1f443d6847b000a214400988990a8d004e103800312b61f542fe87d10f5e049c590400f840e000c4ad800d0fa21eb423d816700090036001895b040e55c40068005042e2a5403e8a1b00262a3c0078017041207b44ed40138d4a2a1c31289da801f003c061800f04862a8a007c00f040d0036103800d14f2003e001895b2ae10036001895b040e55c4001895b000a081c04a80970172291ca4f82310fa21f543d787ad150611ec4288a8f009617f454a8a9b14fd000e05c800f0462003400184690009000e4538017012a004c001821d1495000e0098003114e081c848957114f1004e0068003114e081c3e887af002642440938ab28027001400a8a52801f003c039800c801f000c103800f0fa1003605c803b001a000c4538883000a081c009805714324244aec8a1f0fa211ec3d887af0d0e286cb108a2880af005c049809727ee29bc11c8b728027220c009403b910600143408b7d046202e4009c2af0006225c1038a190023535c1ca400f914e225c04a80970f26106c1ca8a4a801b000c05c80050e56081c00b84730fc6090c222800d001e11ec86f83a10846151c5178a67164d003eaec8206801b001410388bd0095000e05c800f0006003444180170126025c50c93f714de029c12e400f80e6000e05c8013001a229c00280170122025404b8a4b1fb6106c52383710f8a000c02b868116fa512c3d4824b14f5000e04a8097114e005c20c8fdb08361e4c3cb800d148e081c0029175123a1a5c0938a530e620b8c4b089250022003c00188db047e11ec43188692472233c7c686bd09d6130a009c00d114e220c0028017012a024c04b80b91432292c9fb8fdb083229bc52384470f8a24b2006c8a7110600140498097071e42440068013143e41dc0778681022a2df2009c00d071e229c0028013046200ec39d80ee807700340028207123a0244025832f007612f426e84cb14f622e4ab4847a8077001445390911f0e096a009c8a7040e0e3c44b839b072a04c43cb879301c245d4077400d80e60e3c0028093012e1cbc006801309ba136c1b08ae70ab63e5c14f8f8e8027225c006823109160e6a006c00500e6003426e8351007615444418093012e004a01dc4dd000a220c049809717e60154a0a8013802641dc51586251395004e59e862513fd00363fc8091112e005c03c8073114e42444808883123a001438380950132024c04b80bf0f2e1e641b9803b05ae29ec0069243003612f4174807100260e4434d8f831ec628dc59e871d08564fdc3078f890afa3e02038c091000a00ec16b801b012a026405a855b1f7a0e44814400d8122001403c803b05ae00dc1b9800d017a025404c8131023e04741cd80c110d64e3c06485391dc601c482240c9800a1c7c5be971b0f8a030a060c091000a0b5c01b811f1ff2005c23982070f9a02540498d4d1ed61c7438f81bf1eea54f4b8d962108f60f54a3382231ec900ee1b98797000a024406080d301924cbc08f86ed006e2df401d80c281a7001404880950132025c81e9383023e1bb2064c0050122152c2ad8351018600ec01b811f0166484421b80d30201030e064820681830dcc3cb82070122490c06080c30ab6006c01d80c980962a52061c099012e424c1c88fca8183024c04b8f7f0722004a01dc207000a0244018871b0d1e13a410c826508f61cfc01d40bf80e6225c441800501220e5c0989243017e1e8c53d82d70326001400b82070126025c0258a3727ee175c5b940bf912e47b41cb40b5800a109496d40798f4e0dc41cb81312dbe20ac57940738ea2001202bc0b901dd0016002820700ae4f8c498895d12321f54a6f984100b5015e103801708e6006404a8099017203045af86a500e62d144ad88a7120238241358b2f048256da002c05708f600144ad892f114e02e404c809700f202d4135407980f2015c23d800512b624bc4418207002e024c04b80bf27ee26b451d907127f903063138a0a817f090c04c8097170602d633c871080f3015c23d800512b624bc45380b9040e005c23980190132025c5b780ef0cf2119cac6871280af00144ad892f1202229c103801708e600643e280b9012a026404b805700f22dbc077838308ce0d9439f8711017e1fd43ca8155167901e6103801708e6006403c80b50706510c060810b01860e0c3e280c915420fb40b4803126063d22085c207002e11cc00c83832886030c2ce80910dce240444180950132024c04b810b0c56184c3078b4727ee28ac1668a5c8217081c00b84732b6a0062061c383086e43bc7a440b5840e005c23980190132025c05a94432c82494c375825904925eac879861720810306a21867f0f8a039c3b9827f2e6654643fa86e90bb902d605a86eb277502d6103801708e600641c380910132025c05a83c924a61bacb159005096243ca05ac097016901e6103801708e600643e280b90f9a025c233846d00f2510cc6f83c7016b1bac87640798cfe0244b2c8b7c80af00144ad892f114e220c05c8207002e11cc00c809100ae016c05a846701de09ac3738079288614ec2d685ab0462097c06082711479030610380170132024c04b93f7143228ecacc94f8817f00144ad892f040e005c23980190f8a026404b85a92a9e510c338871116dd))) (q (ReplayFast.packedGroup 6 0x151c05a8735012e35bc6c896bd0782364c3e295d912b6259446081710ca61ff439f8ebe812f1cd49b696bd012e383c64183752e5e47f204bc0b90e6a4b9458d81cd2d7a1f8cb708e2526da60740778305012d03be39a890d2b7a016c2ab901502625b7a05ac0b901c202e46cb8e151692049c58d8e6f016a3a3a069c0bf0172090c6cb8e1519560dd48748e9d0f5a47f43e8813112b6225c1899290817f03bc21e819701de02fc7a58caa817f03bc2a380d31d2e012c05f821081a70fa4069801881df02e4077854701c20fa400c87c508ce60a4a8795b50ec611947e2930c81df090c6558ce32c3a189c11a8e8e81c3365c69f8df31d2d034e21e98290706119c39b950f2b6a1d8c7ca8353126502fe21e84670e1a570453b950f056e016c39f87d512b624bcbf98e972d623a8204cc0991bde024a04ac7d112b6225c127839a8127026404992a30a8e0254a0080be819310f43e284670e1a56dc218950f0c824a0205fc0b90e7a4b9458d4095812a25b205ac5f92e5e268a04ac04b016a02fc09398190e1a016c04a87d512b62474a6f8d80812b0254757823d024e012c05f805b0faa256c4979819087a570415b84f91b0102fe04a841702561f4421e870d2b82256c7578e8d056e24bc11e84f9291902d60258095082202d420b87d112b625640938a271d160a2c74680bd8cea5c2a05ac0950a8e02d4b979014816b17e431381271999024e04c92a30126397404c8095016a2d3c05e823108d202e458d9630817b02fc94880bd05a2385a05fca8d1d321c1c72082e311362254490889f24f650c457c86f3138256c42e38ddf1ce2385c3db9234816b024c05a8e5c817b4a44ae88e17166a377a05ac3012c6102660498099016a397472080bd2c3a43a47518af90e822be47518679017e24bc385853d265902fe05f8d41069222ec23b8447271614d2060c48322c502feb168e90817b024c72080951d3235040a48ce4816b026405a8095017a37cc06080c90e7e034c05f8e3881a71bec91f80d3101a0062069c6fb0f8a0e0c233976f01a653f421b40d3a1ba0ce43d493e502520efa064d6fd1be6006438381c31c72375c061c0030f620d246f98b3b08225ffc40491970fa249644af8233065611344ad89650ae2220c460858b01fa20c443f82c527ee06c466e40c19c5a0d242a38095017e1cfc06087d11012259422388c12a1e162c6e29197036632fa060c7b10f5a3714b208e58817f0d2405f9258817b026405a80951a52030c69c923f04b2092411880c10fa2256c44b839b026228b405e40c3813202d40258d2901821f444b089250f8a0e0c23389ab1c1253cca87873f0186419c1f692e72cda0584ae790dd25e5030e132827b0dba34ea060c7b10f5e1eb468a8d2d1a760e0c2338dfb113209ec445900929fa56e205ac093012a02d406180c11a823a6470b8e4104720dd41a489e50cba55446ef8ea315f2226414540c38126025405a80c1018637cc71c8349167e38e405c830716363a22061cd391a36030c397804b144e4db446d8d3a818734f433a936d00b634b43ea87af2881030691f82310182350470b8e4106921974b0e8ea2818308c406180c11a35030e061961d1bee0d2400c87c5060e105c9cb40c384620306948889d12ca58743ea984500b502d605a8dfe817f0c1c20b40b5812a024c72e8547017e08c429d89148133025404980991cba151c05a8dff017e08c45be873909b6490c340848e817f0dd465f8395113a189c4b284170fa102d66c58546813302646c58099016a350470b8ce5247e08c405f889b112a221c93d961d1d460ae4a8f81af05e102fe5a78231049209641cc8131017b135400d40b581321bec91f82310eee5ffc05a87c52892117482783f50c76076c25a910f21da4a0482688b1000102d605a889d12ca085447287d0816b4a44bff8db08133026459f80b519ba02fc22180bc817f2cfc66e86db017b189c74440b5984e0f944b640998132012c6ef83731a8208e4ae995511136225457c892b24f61f0437980b51d4604d470b84570872590c89f87ef03ba1cfcb5882b7002d02d63e08767268e1fbcc5c84572195026604c8a2d1be62d3a04cd04f0e7e0fd43e290170132350470b823906ea4a44aa8889b15f224acbed810881333abc6f982311a36128404bca271a75025604980b91b32296c6bd8097012a341c04c8d91009605fc054c6db106e0f9a04cc0b909a6485c63986270602029204ac0b926963d2c04a4097817235ec6b7809706920d1c6834097812602e46bd8d99012e1ec43d787ad1aaa360c6c98dfb04f61e94b418048812f000c05c80931b321f444b288c112be49642b88d6f14aa11f423b80fd03820cac330917c812b012c6c84093ad46151c3dc86f92d1a2452048c72d0d2901e632398030fe501ce323864906b101c602b86cb03f22c543c4405786da0bd201dd6a3037d005e0cf819d003e076200ac6a5185d004e35287c52b6e597ca79863502a6617407482932455003e3ac86f70151003661786a519590016a8180b32796041424a4003840e0014001895b001a1f443d6847b02ce003c103800312b61f443d780b900262c9c6f98a528027003c103800312b600343e887ad08f61f540028851039a2d542fe89b31cca151a007c2070006256c00687d10f5a11ec3d787d5000a003c0098a2910a2) (q (ReplayFast.packedGroup 6 0x1ce02b80cf00b2015c038d4dd08ba48f48d281e480b3151c02b847300b21f0415a807100e60edc22e94dd209e5f6c363958f10aa0fd4429934b29fa20dc00082dd0232114203cc057019d01ce025807100ae4c52038c0710096015c94c896c80e3016402b845d29ba413c1fb97db0d8e0564b8f88e302d60eec04d87e124f101663e6870506d2016406a807900e601c49728b4a80e3012c0389405023501c602b8369080e439c02597c30172015c2a38369080e439c0259267062201c422380bb01ce03bc6eb8deb2406256493d8973191903be203836900e2118422387cf1f822564118889f2cde0994af38763057d02ee6ac8d9118ee02946b385fd06f206242ed87ce80f3035402c87cd0e0a151c02b80b902420fd4025926701de1f3c4ad88a702f235646c88c7700f24a8c05d8d671a160de40c4841b290e0adc2a9865282f3012c93387cf12b605e4b0c8bf082f3229c025805706ea4a8c05d8be11742309c5dc8189290e106c61e82b70aa504863e6870506d2015c090944908ba53747a6965f2bea125c0eb8a851065048602b80ff80964c52077d4050c1103563e6849880b31f34382836900ae016420390e700e603bc39a80d481df00b400e802b005e03fc18895152f9103563e6870500b20354203836900e21fac3c440d58f9a0164382805729ba01cc067c04b12d901ce1b48e5f040605e43f080ef0f11016609887cd0e0a151c05c807329ba012c9338079019e016430487cf12b6225c0f140cf809602e402b926703ee04c42a38f5d0c121f3c4ad88972b3e2baa03cc7cd2c321c12039c0b903ee04c41b4854700e63d74042804b2e5618243e7895b112e01e406a80a9019d035658a960c80f302e40fb8643162a0102039c05700b245541be405981aa02e402b81b726e60484056883280af02e484180790c92016481180730eb21f943f5875f162a015c8f995ad0669015e203805680e701e402c902300e6010209bc7ef190a2c6202cd615204601e432486470c8a01645ae8137080e05ec02d8185009611748279281033505ee20386470c922d742a8872f033e07fc58c830f02f5067ea16849708be1fac5604185826e101c03c86470c922d74322805921061a9405c818508ba413c24b81ff01d20c3c13c805b0337310c7e74185ae5654dc939959e826f01e4322805921061a9405c808500965cacb7487d312b6225c067c1d12b3e55ea03cc07900b2033c3f88461026d033e03c879f16b501e695180791ef6033c39f87f30fda32143cf82471bcd033e03c94e729ba016402590830d4a06149b080cf00b6499c3e7895b125e229c2d486192d223aa4bb5853d033d01e602c94dd0096420c35285a90c36061430c853d03361cfc03c82b504c2373c02d87cf12b65a44754976b114e24bc0cfd4871a961c2a0cdd4dd0096420c352805925ee1fccb95805b088e1f3cb4892f52ed501e68418059017216a430d807908c218742a48775033e29b40cd419f80b2118430e94dd0c36615ca13819b0062007c0cf848108fe1b0c6d4419f80b227343f18559003501e67a487f10eea1e7c03c4059a106067c02c90fc833f068c204913f08ae612c05c864703a6101c0cf89a92ca9068e21c9170833f101c5ae90e6830f1f04243417f8c9256d20b9d50f02e61e220b4c17f0d4a05a20bfd48b1ce905ae36d844282cf5a1c0748b150f0e0cc43f7416583ba10da073c0e301ce117c3b2969a822b09ecaef94832b7100463e887d50f5e1eb40b3805b017204540088d8902ca361a008c7d502ce016c008899908ce0a2a0b2c9990d0e0e0498c896f16f900463ea816700b604543e88c830d3a1eb43d781ef00220594699411581721f540b3805b0fa21eb43d781151b1205ac3e887af02ce1f5402d80b90f5a0a2c6c441158faa059c02d811502d61f540b3805b051604566f987d502ce016c3e887ad0f5e1e4c3c7869d1a660cbc08a83971136248434b84bd140a05a6735862519a5045609885c3022a16f20b3ce090992049c3ea87d10f5a4db42a385fd00665fdc0c094ba81fb07042b880fd02b7114c08ec86f023904a6a24904f08ba0fdc717815b1146267cb8f87e12ec63b845e892810dae1c9a019ca35039a2d5a008c231002222141718167056e0bc4051821f0f8a1a04c0a8259006658ac57d87a905be04a4233976e80671f14396803329fe12b42b24033806660541c184de82cf4d7c17187c50d021cb4c0a824904b2059c354829f051212dc94284de82cf3b641c3956c802347344ae801082c30674b038016816f047c7644003800602da0aac00318c90546001939a827b000c400411f80061fea08ec0031061044604d8110822b137453d410baaea5052084c7b92de20262082c7b30d71040611c8fb52ba103be3f5866c81a7026471c87b928460264b448c268133556c069809905c606e461286271739026606980992ab62ed48a68bfb0692425c40788bb2b51034e05c8266816b02e4aed4099a306103461640958132025405a8ea52d4632aa05ac0b504860fa42a340b58486151c38082432c52151a054c9a92a7d025605a80a901a6201c37b88072dba02e46bd88070dce39643d682312ffe37147a6809481a702a405a813d100d02fe1fa81f2815302d405489b91d1d02a605f80b9169202a205fc0b91b2e012c6ee85311d2d02d605f80b901a6) (ReplayFast.packedGroup 6 0x1f604a85311d22026c2c7807d117e3504405916681373a440f6807d0b163502049c081008632bc6448cdb19c6024c672801900061ec44bc894300fa316cb29809481270264044ccdd01ba2e72042c38324e90206040963102121efc4b64081810210f44d3870d024e0844042804301021c3410884670f8a03b421e8e8d168609ec74540858086119c1c18d810c4e2d0c08a8cde8103104404a801112ca23044b0880b076e010c6588211136e459cb45858b2ca2594c2b88593065607042298b33023901ee264807a80874534002804280f73a2c0da8e8880e35e540394043808658c45a7816a808700148a680431d32377c05c8d99254635041b98f792ba65ab457c88951d461f0493d87670fde111c22b8e17120a1ffa021c005229a2f24006401380e21f1445e84672b6a1194c14950f162a1d8c81283830e6a029c3f188332d5202b49e584cb0086193cb3b8012808760a41c185ef2c42010c116803680e3000c00c807108d2012c0538dd70eb21cac54b84af2d860fa46e68deb00e617ec275859f031e17546f0862b118a01043f98a930cd901c600c87590e560a6a001c3b70096000c659969700060edc025801915e200245ff40278d1e00c401093f104321112004d4bb0d1e00c4010872f1422571406d830f004e03a2001c3b7009600643d880b90fa225944608003024e382400480712faa465a004c7c302e1000e3d883b70096006404087d112ca230405c80850eb2000c63b862700f601041a0970f08f9000e1db8019010a26c41db80190e5e0204359808507d228e403987b10fa2256444f8373078a4dcc4b288c126f61d643bb80b90e0e243441c8341054e0a941af836b000211dc23e80090d8205c42228269088e11341de80f500061e7416a87f303c23fd2042c0810f9a1acc042870501125cbc8cb408981021acc3e680850e0a13441db80190e5e02e4024808d075502161db804b010202e40448c77010a142c05c805f11ea189404940858096361c00c872f0d6601cc51c808481131ec41db804b00321f444ad88a70e0e5ffc8cb82310262022473e8cd1165219ec703846902ee34c431280c2811302048cb81312dbe1acca0c80730a0a021627585fb22a5020e0d293fe81030edc02580190f621f444ad88a70102465c098808316da33c433d8e2302ee502a041c3b70032465c09887b100961f444ad88a70ffe278415b916519421d9c397936f165502063d883b70fa202e40258c771b4a040c3e08a6500320af419b8b031a164ac402f40798c4e055c755405d8b5205dc916805d009901ce0c1854680e3017ca1b89f11ae501b604f80a12705016653b80c880af1cbc3ac804103960dac0e4401d805a0074c0a826280733d6c39e86a5163a02bca7b402f800a0062013c2d3178d008e016801d04c500160c18004802f1fc42c487ee800b015c0028023002e5f6c21d83f5004e537422e808123e2238c0f085d2804f005c00280230e5e02e49b684d12eea021200bc023002e01e4013876d0ede4a8c4e6954928d9009e9518079002e27340118005118a19bc58b8abd0fdd008e02b8027019e00bc0138023002e015c3e2845d073a332447180d90252008c0179449209e27143e2845d1992009c1fa81fc805f5e54002402786020012011c0050602015c011845d019d008e7a4802303c2190c91e80788047008c220802f27b9008e3e087ef00ae001401186f3004e49b401c804b12da02243374039a81201c2013c6f30f821fbc3b89025017200b400e98351312098c940819903e259ec1f140238f821fbc812802301721dc400286f3005e12447f38355003a4a040f2923d04c6219c0f884fb004d00be3e087ef0ee20ad402b898907ea2d74025840b12d9008e3e087ef0ee20ad402b8005004200b401889d906aa09dc24a840b1662485200bc0570872115c0d180170f820ad4b9887ef0ece44fc0ee8160802f068c204913f08ae005c07180e5015207741b4921c802f068c21c845700ae102489f8005002e067401882db060247a2002d2a3005e58640178023000a01644e680390c82190c063809b2a9a45a201cc005139a00bc011805900720fc43c594930fe500e63368022805f001402580570b6e00bc01180050096499c2a387d112c2249401c96f300da33c46688025081233ca036c023007200bc002804b24ce1f444ad804b00ae02e4bb683fd112e015c8ef8131081204bc143913e807300e402b800501fd00e602b8005009600bc01180590a8e101c7e1803900da17ec0418a451c0e33440c4904c80731f3487f402380ae033c002c03908ba512401780590f9a02ec011807309624ca4002856081770164017944900721f3428180738a8e0fd487381f3223e44a428990fe8073413c19980730176537422e87c5005e015c01c8021006200d41c28369199203547ff88e2807302ec01780590f9a22d401c80bf2892008c281904f066611743e28cc90e5e039c43580531ab62762073c489087d00e6827833300e602eca6e845d28921f14017805900ae076c5e880bf19921cbc61d88a106ae2bec06a88e3315a169401c853681ab078448840bb80e601642a3805701ae00cc47185fd022d01ce22e87c5005e01640b580a101b253ac21d8cc8805f01cc05d816b017601cc41b8f5b00b200bc28081e4817701cc02b804b25324c5204dc3590f15)))) (q (q (ReplayFast.packedGroup 6 0x20e05c84d10106007c031408381725064032814700aa17a2040c7a712fa2bea03ec07d008702e445784d100ca5dd4a0c94bb0ff2010c19792450bd101f647a83010fba58c2032c8f500ca1cbc3ee873d046a58c2032c73d0e5e08d403281cd0e7201ee47a896c80cb1cf4397823511ea26da023c62311ea001a021c4d126da022c9668508805b060c025802d072600b4b4840418bfa559a016c005000500563128006801f18e40ca8c90800f011c0168007001e00545a78008801f003c023802d00f6377c1b980431d4a2d3c6728041002a3a8c0328e99029219d46a081271ce21edca5d807d02622b8c8ef8e17112e1124a9088bb28b101f62de85c30b3a12f4911406580ca005203dc02d008e2d3c00a800700b30fe4a7995c52976199c1c2864114fa03a2023d55b0029003e05c8015005a3664021800f2d49010e00a802d01724c1c6cc802d000e00549838043169e59da021c007002a00b4021955b012a2d3c6ef850b008e1bbcb4f4047800e090c01680152ab63a6457c8673020219f46a04027804e52ea020c043002a00b472080412d4900560238c27000e00b400a93f503de136c3cf85ad0b8603143ed4047800e00b40848014805b011c025801112b6001c03e9097010201ec5da81270e7a0d1c01680f3144e30a413d8187007100b6023804b0022256c03e909700f62ed4003802d0eee016203dc0070ca2105c023804b0022256c03e909701022564a5d807b18b60fe413a8001010612dc68d4083a12e229c44b891d06ea4a5c5138a99035a24e49f3407b800e194420b8047009600444ad807d212e020448e895900f60dd45138a99001200e474d407b8106011c3498043009600444ad807d212e00b4757808129760e1403d823d046e225c48e8003193a37dc55a980d068a0fe41a3827500e6000433b80b68107010c023804b0022256c03e9097005a0204a5d8031070a01ec0d0812712ca23044b0880b0efa1cfc9f8805b010632746fb847d07f206a48254083808e012c00889651182256c44b891d12b2001c328841700860dd494b8a9919c238f40d9847c810328b439e92e4805b00b404094bb1f722d22040c047009600444ad807d212e001c6168bb526e622cc3ec8144805b011c025801112b601f484b8081005a30b4b0b8bb4805b0204023804b070a00b43498007008602e4013807b01c10206040802d008e012c0038e152cee03ca040c02d008e012c008895b00fa425c0408c2d176a0d7c19789e918550206003807d008e012c008895b06ea24744ac8651082e2a64b3b80091d4101f6023804b000e02e4024807d0afe365a03ec047009602e452d804929760e1404082310112364c3e4827d010601f2044c0470172012452d804b002225844058925000e194420b8ee7012a00241ec865281070e1405c8a5b000e09f429280388103011c02580b914b60124003801112b6247400481aa80fb02e402480431ade012c00889651182341cb28805f888e4b9a023c0070ca2105c05c8043008e35bc6c88049048614ec6cb82310fa2256c4b08883101601945e5816f1a0d011e0038651082e011c5ce8cdd0a7608c40de87d0808f011c6f780b90086017c222931880bf001c1218651082e010c2088bc9185a2fec4d08bb506921f44298895f24b220244b285710656230423e81eb03ce056a023c0070172010c001805f1c722cfc59d8c27002225844b2880b118252ec109807d1a72011c0138e970b16459cb45965107f209d40f581e702a20cac1f58000808f01f4003805f00222594460895b112e010c71c8c27167e02e47079297008e59dc070407d80be309c59f80070022258449281271cd20254b3b80091d2e3a5401c80251d2501eea5d803100421fe429082cd029a41940d3404790ee34e2013d61726e6284c33781fb004d010637f86f901a5003e37c80991b21001e0038183021225b2003c0431962003c74880410306010c00c801112b2256c7468417017202940038e890026523433a8ab1025501060078e91082e336c05c80a50086001c5a0875900be004c008950f0256256c2238897114e020a007d631001e011c0209818808f001c5a0800f0172001c023873330360ac48e04047801e606c020c0430026001a007c0b9259e001c02082312c624a4444e89650822010c0088019001e017a020d63103de189c02f8411000e010c66e81cd18b6049c1af8ccd012a025c023804119be1cfc09c405f8086000c0258dd6800f08440218cb10172576c003805f0c4e32741ba80950b1e01ec67285fd0faa4054a7c895b12c2256409882311016459c9218c5b19ba049c0258a27199a337c3d7828b017a338203dc05f0c4e0424044405f800e02e40528cdb02560dd402f8e8900f602647488011082e3abc513895b23fa309411e8e8b123a229c04a8133035a0fe413d867708364684000407b80be3a2402580991d21017e0218007025638dc7478b39012a142c02f8e8b184a2f2c69b893f01223a3202fc6b30172029402f8dd50d2601ea02fcc250a6203747484007800e017c03e8e8901ba309203ec109000d017e3138092800f001c0218081196d001e02180b9012602040038ddd1d4a01f402f4007808602e40038d6f1c8236f403ec5310005001e3fb8095008602d41b9807d00063a6474881ed0b1e25241a083491a82171c784800715f1) (q (ReplayFast.packedGroup 6 0x21b48fb8b8b04de328c288827b1db900ae00f89168037012c008895b003e001c48e802b2dbe0184009804b0e7a1704bba85670f3e1e8c3d385ad016200dc13a831505fe1f8a000c01f0096004c008895b112e00540008131252e049c02d8007005e0e3c48e801b005712f4a6f89ba803746b400d83f90bda16ec14a8f1c80371cf4a8e856680030004015803103bd000603a8007003e00bc0398015009600444b088dd12b62474009801b097a014ca6f956b00a2049c02d8523002a08f400f802f00e6012c00989bb04ea0e14118801112b6229c44b8959252e000411786710f3a00cc66a8189183e017c38a400184ea138c1db82b7058e4f9c9a981130312335427584e519f204f42d182a900010146009873d2dbe4b9401b401b80261cf40348051048a006a034c06d0342004c02583b70022256c44b8015005e01cc00f951d07f201bc0038081044a000410d809100b601a41cb8377011501a61fc800100e60edc88a904b022601a2048c22507f206043cd408ba22a01a603484bf098202dc18d90f88103012c017951d07f2004c05780b10022256c039801f002a225c48e83b70e7a0b8c0c8805b01020a5400080690436022c8728fc921b640d425f84c10636044c05b408b80d20dec19092e329be21b433b84c124c6047c950818d209502061fc82ad04ea006a037c2f9051a0a9c000909f222e3f4482690ed00d2086c11e84bf02260c8405b406daaae004a00dd77500350186118806e803f00543a1801308d200540258013024e00bc008895b112e247439e832f003e0184036813102760e5c3cb837117ba00dc3768a7b0dbe12ea036c061065e16fc4fb806c803f007c03687a30f4a0244079401f802a0e3c91680050096004c0938081005e01cc00889611016256c48e83b70116007c08785ad117202547538007194e3abc33b8625047a08dc64d8c9713be328c3a484eb016e473a04ac04b011616b41c38091809600444ad8897002a4a5c09885c1097a247434b86710f8a1ea2045c015071e48b40258013065e0242040c093002501be757801480b30b3c4b54015809600444ad891d00261cf405c80150ca6537c25e977500960054002806f000e00444ad891d017206ac11886530026537c25e873d0d261f3409387c5005e022c01c87e300b253cc49a8123245a22cc2b38705060a0204a8e966b2cc501be025801112b6247405c801500de194a00ac013002a024e1af890c8117188c05540158172022c04e809f13aa417c00a408b817200140258013065e00444ad891d01164b6c4a28093003e02542a885b51b4e01563e28054812b007c008808b0ff225648e980130e7a1a4c3e680070c4a00bc2d68c7100e622e42fd859f18f21c1451c91f709d61f1430381db20a9024e3fc80918e7a00dc046c0b12c4d003e00f873d0aa216d40078563015e1382045c70d00270014009404fad164124b2840138026022c0e640338f5e17d2009c08b002600cc0958623000e3a9c009812b0096004431180070b52256c48e804f1a3d00ce02587c50022256c48e80b90066023400385a9012200bc03985fd00aa04c480a820080ab16a481194152dbe20ac25e8afb00aa1a5a048c0131d4d023631180338066022e025801112b602e400984450122022c11c86a51c124b6c00386252756316463183750f5e167ca27408b802602e4222804b0022256c48e808b29be0232045c0130172012c008895b125e12f41e186530d4a001c3128c6b189e4dc429e935d0f8a022a048c01301721114025801112b6225c48e8fb70d321e5c1ca808da5b6194a019c1cd18ba0054009804b003b00444ad8897017258540e840138d26007400981cd011a024c0198091136d024e31180072046024605c805c811b004c0e6834b002607344db804b0022256c48e806e80270074349804b00221a9400987c5000e18945c7808b8172256c84b8afc803b022c00e804b3052064ca5d401d809608c404580b9003a1a4c1fc8a6d0022256c48e808d039a37ccafd869f0d3212f43388a05021a16ec2e180070fc21e7c0a086252b8a1d7410c876918f1023611880b9009600444ad891d070657ec34c8eaf1a1a19c462787c90c4a553c003408b809600444ad891d07061a4c3e6802f0116001c04687f914260fe4484805b21fe09ecaf794fd2096182c3039123231e44b2046c1cd136d022e02583832046565c053854f07f209542338a7d0eea543a044c013160d020e352801480fb30d43528c1480f7062400340658552421a02ac6712a9d011eb0a9296808b165c29980728077460c99082a92ab60fec01d96a300e61bc470486672876165a021c74b0cdd00ee337914d230600ec05c97e51b6a057cb2584bd0d4a001c02486251736167c5c98b9b17422e8c1b987b7132500beb5180b9005e010c0228055009601ea017c739005e13442dd941900c61e8c742402fa83204c4022802f00864db402a8065008e5c5cb2391fc80cb50640a1804501bd0156032804580fa0154022407d8e7a088202ac4d10b761e8c03e4045a83217a402a8044805f010c0418065005e1d44021808300ca00bc39784d10ace13442dd85ad0f465064397977526da015443582190ece0eaa041c4d128320c0496d8cb9087a201203ec30100da0022032c8f52c61010e268936d00ca01f4021805b010602342f686f30755) (ReplayFast.packedGroup 6 0x1ddc03680010122018400086790132001cb07809104720ae41ba8885115224c483b82ed290e5d34b58937101e2062c227898e813308e41ba85a92bfa22a44989487223a4dc2048c229163d022e05c805700e9009e02980b92fc201e4021802b004e060c0004027804e019e33c810080a70d7c029930d00e5014e09381972fc205f4a77805700d6022c03780530c4e00b2029c0b900ae01d400097e100f219e41bc806b1322015c03395f92d6e2a4444a88a9097a0e5c31380530cca11244b9800680cf0004bf0807906be167433c926909ce1a5a02fc0b92fc201e402b82651c6602440008673012a0a3c380828900e61cd402f830d13f601ac0be807500ce0a04113859d011613ac35e8927129a025e1ba8373004d022e313805a80cf02e4039879f011613ac3138066811719cc35e8927123a225cab484bd0b8204c431381d080bf026400180950e0201cc14997e100f202440008673017238cc02f80410086005403b87b506f2022c3e18055019a173a045c281044e1674045405f812202640018735012a1c0400097e11c66099403c80970136017c113859d013a08e4a18891b2f1a009c43e8004813b1674339802b003e0dd43da92d515221cfc25e87ed0b02157a02fc0732fc201e4339879f0f561f0c02f801909d61af4493891d01f5017e0398673047250c448d89130d7a13ac01f84f300bd026e00689cd29750266bf08e330bae1e743478280812f02e458340958e6a02e49b995b320421112048d7e10e661bdc4408eba811b1fb43f8873f0829015e352808d0eb21cac02b879d0e42152c0b186432f0a07543f94057a6f6617402b408f80160014991804a811b199c4f58a12811720d4494892b115204d203eca05000d0006000807c801b0004006408980020572040c001187101ee000833c807f000401f407980022be203bc0011b5d01d6000961a80df0004819406d8002095a035c00100ed01a6000963080cf00048c44065800229d2031c001155101860008afe80bf0004705405b800239e202ac0011b19014e0008e4680a30004677404f80023402025c00118cd010e0008d68808300046ae403980023522019c001148500b60008de8805700046904027800236e2011c00115b5007e0008d18803b000465d401b800232a200cc0011a6900560008d0e8023000463f400b80023362002c0011929000e00080031d6a00040418cfe80073c64000c015000205b40028015003602e40444001805a00bc05c80150006000437786210036090c005850505420a7c5ec807280070054121801b0172008a000c001005a02e400d80150486002c002937322be550ca75844506d60a5c1418f1f0b0603e42a8802708c606ea000c0050002060c00196910002060c118801112b6006409891f312d9006644b8005000200543bb80b9073601e463b4015830600b400280010032104400d801d196627f462f801519e9007600280010c4a001c00f801d0c4e1a94721401d8002007431386a51d55007e31280070036000431386a51a850076016802f00e600642088001008200543528b50803300b40c1801112ca23044b0880b003600140008019000e4d143128c5f009e33d200cc02f00e600743528ea70031007600d80050002189c6598c5f008233d200dc02f005a049c00d8253003a01cc00086090e7a007c89782a1051222342de91b50c5228e45ec401f8036094c0178073005a049c000801d0c12094412283b701720a1414b829f053a007cb9b9387149e04442df401f805e007439e80cb0fc5007601681270036094c122801d07f20004a5d809d20462804c188ac500f6412a00ec02f00e600042fd8b292975006e017812700e600046f7801b003a182200dc73d25ca00b401781270002007c0518f290056006c1fc94bb0bda427410982a7074d00ae01683b7005e01cc5ec86a316460a4c152894107c2301200dc73d25ca006c6f7802d005e049c00280b90002023c083866f1cc6019409f401f803600b4008896111ba00bc03980b9005600cc03184bd0a46138c00f8beb1f660aa47d24033805600b400d87f90e7a4b9457d80b907f252ec7d28f1304ea45c417f952b045e16f48d68fea80571cf4972802d005e049c03a917100560c1400f83f9058252ea015c0731e522faa00fc0b90036018ca008def000a0004021855b255e25b200ec01b0ff237bc016802f024e01cc00085fb00b62ca4197949c80371cf40464019800a007400c4015876e00444b0896510162304b4591670b16594419580fc80270dfc0bf80e880030004a0080128003007c0178073002a012c008895923a6256c4978897123a004c17180010cee3abc11e801b29be12f40158127282a042c8f7805b026214f41cb879306ee0934033806b0bb22aba015c01b009600444ad8015123a537c25e8001112e199494b401b809600444ad8897002a006c94b8131123a0154000401b8002007c0178ca50c4e1a940924001802a012c008895b0002004c003801f123a256439e86230c4a006c0198697097a5dd402580150026007c0938a27199e00e4669401b800e189400986750ce633ac506803919f100060008007003e00bc0398015009600444ac91d312b624bc44b891d076e004c171812700b6006c09894610dc608f411b802b29be19dc25e8625072e47bc4ef8c9b06ee093408f86050c16))) (q (ReplayFast.packedGroup 6 0x4aa009c03b001a00dc01c801b0026170c2de801709ba1e8c3d380d701c603440728a7b045e00043ba87171f5e0b3c50b4025853e00b200ac2930059003e004800e80230aa40164009802a0024008907c803301140168033003612f401b8041006a0a9400c804d1e6643548ac91052016429c8a5831b0ae603dc01e8155004a052c9cc404d804a001c6198587186100960b485871839006601b802d0066009400c8c20804b00b401a82a5004a00cc79990d522b2441480590a7229615cc01e815517ce052c6104019800e30da007ceeb001e420200bc019002d012e00c8c008003006432f8000808f006428640438032398a020d7e5000100fe00c93d08077538400040398f72000201bc03b000100d699080008067103400040318032082a016d183000100ae00d8029ae0a38fa013d55b000100961fd800080471c0c00040218df2000200fc023173e00048a681c5003e02e4010841323064c84b25829f054a398c11c90988047008c0f68020804700048a681c50002453405c80a517fa05240c18e628043189c000914d172d007e000914d1ce60d2443c40179e8e005c97d8980803b1bc40004017802e2602007c00f20f500567768eeb002a3ba200dc001280a1ef400d802f2ab6071c9d097e51b69006e0968000800b4c6400c84448007000c0024019a29a000200ac51300e5004628a8072801f145c039400b8b1e01ca004c51f00e5001e2fb8072800b187c00340038aa2001a000c18300020064004801b000a000c05c801106ea5ab4025806b22e100260418014800b001400a872f26de002405c8019000a005400780070042002a007d22d0e5e4dbc02689850aa207a413684dd006251bc0078bd080170014bee8001003e02e43978019001618940278011003a5c4c501401d8c4a001400a801d004a0af402540218e5e002c46d8004803302e400c872f29d200149b780232fba0004010805d000e18940278011003a00942e3804a804b08e4407873f25160adc8b180c118a62212010c0052fba000401180190e5e53a4343936f29760084018817505ae0864136873f000e18940278011003a203c02540238032007e6938004803302e400a80830006002c00280150022060c00086750d4a5004003808f123e09ec3a381528017382400a4005803201e400a800501721a9470480070c4a012c00d800b00221ecc2cf8375030621cc0004005830600547048001005e01cc00c8079002a02e435280070c4a012c00580110b3e08e40828a510e7e0dccb7e800480331cf400c80070c4a01ac3f140198d4a0052007c059001e00da00ac0690b5200549fa8000802b005403c800d00f600bc03986930e0a006439e81271472500400f8051007e163c8a7401f805e01e403d807300d2189c02d801f1d4e000a00fc0250e821dfa00cc01500f202e403a806900da08e400c9430802b5f74000801500da01a44f08003017201d433a82390d320066491889d2c2a0e6a00ac06913c2000c05c8075280201bcbee80010cea281425e8697124622740234013a3e6001a006c00d002a029c011400d80260064013802b0f061e04014843903061f1400c86ff003e2d2c0064029803200ac3c0802900e6009c00981830f8a5f8402b80b9088a119c1c195b708ca5a9c01682a905260fe41f6820b010224d42f28974805b1f140138467014e0212015c0130172543c8278467160d009e00980b9117a3d34222942480271cdc07580130f8a009a009c013004f585c00a401380465a9c01392d300321bdc00090230e6e004c0b980af0e7e5b342c6856280475a9c01140298e020062013c0190dfe000a00cc0190129008e02b806880271f14969965f0025007e05c8003000200cc011802d00c90066bf6873500ae26c400c87b901721e143f2913500d1006601c89b12fc202e4b76801f0f4a0e2419687352d0e1e341b5802910d60a8c14c91eb1d8e006401398ac80531cd43c6836b2d0e1e1401c89b12fc202e43eb802b25865bec0b381830031009e02080270c9220ca00fc9b1006a0cb401c97e105025bb405c818300861f8484796251c2610bc00f92d31f8a03a43c587eb005218645b385b5111201fca3f8536808726c401a832d2d0e1e34972836b1f8a01042358164806b457c1b58021136202cc05c803501f26092020c7ed0fe211ac58a403993621f14c1484672b6e543c00b846516e2053a015c87b00e5009e23580e323a2077483f401f833a45b48eb401980f2000c000803300ca019c0314015ad4e005400187590e56579c00c801500061cac05c83b8803300540498002802b014c05c8019002a010c02083790e0e01dc01389cd2fc201e433c801f266a1f0c04686450172010cbf080790cf204dc008873f0112532a00fc0b900a60064021804106f21c1c03b8057014a009cbf080790cf2015400f80730caa13ac2fb8007147e1cd4878882f2bcd007ebca80268033009c038805300c2007c04b8027139a017c01597e100f219e402b80392fc201e404384bd2742006432a807c810f1cd43f1818300025f8403c87b506d2488c34b859d1246227400684070b7a04c41cc82310556021c7ae84e7003101860c18001012e5ab2016c2392522226c44a892b24f60dd409a402780a6015c01381830002022c030801f15aa12f4016862300f90186013808b0306014cbf0807900ae) (q (ReplayFast.packedGroup 2 0x2e40138049008200d400d802f0052004402284bd005e005401280130022009c00d8029017200e402284dd0b723984ac48003007200bc0068015004a004c05c80270022006c014804509ba5e843388e61006e00c401d89cf002e038c000873f0e3200640048043008e012c01f86970f66167c005891b24ee) (ReplayFast.packedGroup 1 0xd40118027006e00c400e802b001a008401d8011003602e40009401001e011c01f801f000e073c0528bb718623de46194001817200040028def0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41603 : (runProg 6 (evenMask 217) (s41603,get4 s41603 0) p41603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h104 h106 h108 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7265,(R u1 Z3 1)⟩,⟨Z802,(R Z4100 u78 78),Z802,Z802⟩,⟨Z1432,(R Z4833 u12 12),Z1432,Z1432⟩,⟨(R (R Z2268 u12 12) u42 42),Z5525,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩⟩,⟨⟨(R u84 Z181 84),Z3527,(R (R Z7479 u104 104) u108 108),(R u84 Z181 84)⟩,⟨Z969,Z4334,Z969,Z969⟩,⟨Z1634,(R Z4952 u78 78),Z1634,Z1634⟩,⟨(R u121 Z2538 121),Z5808,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3735,(R Z7714 u108 108),(R u71 Z361 71)⟩,⟨Z1112,Z4462,Z1112,Z1112⟩,⟨Z1813,(R Z5054 u78 78),Z1813,Z1813⟩,⟨(R u84 Z2711 84),Z6822,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R Z597 u108 108),(R Z3982 u12 12),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1271 121),Z4704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),Z5359,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2905,Z6950,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3375,Z7308,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4200,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1476,(R Z4873 u12 12),Z1476,Z1476⟩,⟨(R Z2347 u125 125),Z5570,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3574,Z7532,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),Z4358,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u1 Z1668 1),(R Z4973 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,Z5832,Z2589,Z2589⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R Z7753 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z4595,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1839 u52 52),Z5233,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2766 u125 125),(R Z6859 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4017 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1317,(R (R Z4745 u12 12) u78 78),Z1317,Z1317⟩,⟨(R u57 Z2097 57),Z5400,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),(R Z6994 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R Z7341 u52 52),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z4247,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u126 Z1541 126),(R Z4892 u12 12),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2435 127),Z5630,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3619,(R Z7594 u28 28),(R u7 Z310 7)⟩,⟨Z1046,Z4398,Z1046,Z1046⟩,⟨Z1728,(R Z4995 u78 78),Z1728,Z1728⟩,⟨Z2642,Z5866,Z2642,Z2642⟩⟩,⟨⟨(R u106 Z481 106),Z3827,(R Z7799 u108 108),(R u106 Z481 106)⟩,⟨Z1182,Z4631,Z1182,Z1182⟩,⟨(R Z1893 u38 38),Z5290,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2826,Z6885,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z713 7),(R Z4038 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1363 u28 28),(R Z4782 u12 12),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5439,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7070,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3475,(R Z7418 u104 104),Z87⟩,⟨Z910,Z4290,Z910,Z910⟩,⟨(R u127 Z1589 127),(R Z4932 u78 78),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u46 Z2469 46),Z5689,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z329 71),Z3663,(R Z7641 u52 52),(R u71 Z329 71)⟩,⟨Z1075,Z4434,Z1075,Z1075⟩,⟨(R u106 Z1758 106),(R Z5032 u78 78),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2663,Z6772,Z2663,Z2663⟩⟩,⟨⟨Z541,Z3862,(R (R Z7848 u52 52) u104 104),Z541⟩,⟨Z1222,Z4661,Z1222,Z1222⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5331,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2858,Z6910,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z749 71),(R Z4066 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1387,(R Z4807 u12 12),Z1387,Z1387⟩,⟨Z2230,Z5488,Z2230,Z2230⟩,⟨(R u126 Z3208 126),Z7195,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R Z7276 u52 52),(R u1 Z7 1)⟩,⟨(R Z806 u78 78),(R Z4106 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u84 Z1438 84),(R Z4840 u12 12),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2300 46),Z5556,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨Z185,Z3534,(R Z7488 u52 52),Z185⟩,⟨(R u84 Z1000 84),Z4340,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1643,(R Z4958 u78 78),Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z5817,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3741,(R (R Z7728 u52 52) u108 108),(R u71 Z366 71)⟩,⟨Z1119,Z4485,Z1119,Z1119⟩,⟨Z1817,Z5201,Z1817,Z1817⟩,⟨Z2735,(R Z6834 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z609,(R Z3988 u12 12),Z609,Z609⟩,⟨(R u121 Z1279 121),Z4716,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),Z5385,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6958,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,Z7314,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4219,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1485,(R Z4878 u12 12),Z1485,Z1485⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5584,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩⟩,⟨⟨(R Z270 u38 38),Z3593,(R (R Z7559 u52 52) u104 104),(R Z270 u38 38)⟩,⟨(R u84 Z1016 84),Z4364,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u65 Z1689 65),(R Z4977 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),Z5839,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3787,(R (R (R Z7761 u28 28) u52 52) u104 104),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z4600,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1847,Z5250,Z1847,Z1847⟩,⟨(R Z2771 u125 125),(R Z6864 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4021 u12 12),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1328,(R (R Z4749 u12 12) u78 78),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5405,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7002,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R Z7355 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),Z4258,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1554,(R Z4898 u12 12),Z1554,Z1554⟩,⟨(R u127 Z2443 127),Z5639,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3633,(R Z7601 u108 108),(R u7 Z316 7)⟩,⟨Z1051,Z4403,Z1051,Z1051⟩,⟨Z1741,(R Z4999 u78 78),Z1741,Z1741⟩,⟨Z2647,(R Z6726 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z493,Z3832,(R (R Z7813 u52 52) u108 108),Z493⟩,⟨Z1197,Z4640,Z1197,Z1197⟩,⟨(R u102 Z1899 102),Z5296,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z720 7),(R Z4054 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1369,(R Z4787 u12 12),Z1369,Z1369⟩,⟨Z2194,Z5473,Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z7108 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3496,(R Z7430 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4295,Z935,Z935⟩,⟨(R u127 Z1594 127),(R Z4937 u78 78),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z5790,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z333 71),Z3690,(R Z7646 u28 28),(R u71 Z333 71)⟩,⟨Z1082,Z4441,Z1082,Z1082⟩,⟨Z1771,(R Z5037 u78 78),Z1771,Z1771⟩,⟨Z2695,Z6786,Z2695,Z2695⟩⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,⟨(R u84 Z1226 84),Z4667,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1977,Z5338,Z1977,Z1977⟩,⟨Z2863,Z6921,Z2863,Z2863⟩⟩,⟨⟨Z768,(R Z4072 u78 78),Z768,Z768⟩,⟨Z1391,(R Z4811 u12 12),Z1391,Z1391⟩,⟨Z2235,Z5492,Z2235,Z2235⟩,⟨(R u127 Z3256 127),(R Z7217 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R (R Z7288 u52 52) u108 108),(R u1 Z14 1)⟩,⟨(R Z810 u78 78),(R Z4113 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1447,(R Z4844 u12 12),Z1447,Z1447⟩,⟨Z2332,Z5561,Z2332,Z2332⟩⟩,⟨⟨Z194,Z3548,Z7505,Z194⟩,⟨(R u84 Z1004 84),Z4344,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1654 u128 128),(R Z4962 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2556,Z5821,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z389 1),Z3754,(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨Z1126,Z4490,Z1126,Z1126⟩,⟨Z1822,Z5208,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6843 u28 28) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z621,(R Z3994 u12 12),Z621,Z621⟩,⟨Z1296,(R (R Z4735 u12 12) u78 78),Z1296,Z1296⟩,⟨Z2048,Z5391,Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7326,(R u65 Z31 65)⟩,⟨Z864,Z4226,Z864,Z864⟩,⟨(R Z1496 u125 125),(R Z4883 u12 12),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u63 63),Z5617,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3609,(R Z7578 u28 28),(R u102 Z292 102)⟩,⟨(R u84 Z1020 84),Z4386,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u65 Z1698 65),(R Z4984 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u122 122),Z5845,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z440,Z3805,(R (R Z7765 u28 28) u108 108),Z440⟩,⟨(R u71 Z1163 71),Z4614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5279,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u126 Z2807 126),(R Z6870 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z663,(R Z4026 u12 12),Z663,Z663⟩,⟨(R Z1338 u122 122),(R Z4772 u12 12),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2123 121),Z5423,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R (R Z7027 u104 104) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,Z7377,(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z4278,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1574,(R Z4922 u78 78),Z1574,Z1574⟩,⟨Z2454,Z5674,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z320 71),Z3642,(R Z7614 u108 108),(R u71 Z320 71)⟩,⟨Z1058,Z4410,Z1058,Z1058⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5023 u78 78),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2655,(R Z6744 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R Z517 u12 12),Z3839,(R Z7827 u108 108),(R Z517 u12 12)⟩,⟨(R Z1207 u20 20),Z4649,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z1905 102),Z5313,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2849 u63 63),Z6893,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4058 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1374,(R Z4793 u12 12),Z1374,Z1374⟩,⟨Z2207,Z5478,Z2207,Z2207⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7135 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3503,(R Z7446 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),Z4306,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1600,(R Z4943 u78 78),Z1600,Z1600⟩,⟨Z2507,Z5794,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3696,(R Z7669 u108 108),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4448,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1788,(R Z5042 u78 78),Z1788,Z1788⟩,⟨(R u84 Z2701 84),Z6799,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z578,Z3915,Z578,Z578⟩,⟨Z1235,Z4682,Z1235,Z1235⟩,⟨(R u7 Z1987 7),Z5345,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2868 127),Z6926,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4090 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u84 Z1422 84),(R Z4820 u12 12),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2239 u108 108),Z5501,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7241,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7296,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4191,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4868 u12 12),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5566,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3566,(R Z7518 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z4350,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1658 u128 128),(R Z4967 u78 78),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5826,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z405 1),Z3763,(R (R Z7749 u28 28) u104 104),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z4506,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1829,Z5220,Z1829,Z1829⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨Z644,(R Z4002 u12 12),Z644,Z644⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4739 u12 12) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2054 u38 38),Z5395,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z7335,(R u1 Z36 1)⟩,⟨Z882,Z4235,Z882,Z882⟩,⟨(R u126 Z1530 126),(R Z4887 u12 12),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z5626,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z305 7),Z3614,(R Z7590 u28 28),(R u7 Z305 7)⟩,⟨Z1032,Z4392,Z1032,Z1032⟩,⟨(R u65 Z1704 65),(R Z4988 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),Z5855,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z469,Z3823,(R Z7778 u108 108),Z469⟩,⟨(R u71 Z1171 71),Z4624,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5286,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6879 u52 52) u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4033 u12 12),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1352,(R Z4778 u12 12),Z1352,Z1352⟩,⟨(R u106 Z2171 106),Z5429,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7057,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3469,Z7404,(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4283,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1584,(R Z4928 u78 78),Z1584,Z1584⟩,⟨Z2461,Z5682,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z325 71),Z3649,(R (R Z7628 u52 52) u108 108),(R u71 Z325 71)⟩,⟨Z1070,Z4415,Z1070,Z1070⟩,⟨Z1754,(R Z5027 u78 78),Z1754,Z1754⟩,⟨Z2659,(R Z6760 u108 108),Z2659,Z2659⟩⟩,⟨⟨Z525,Z3858,(R (R Z7833 u104 104) u108 108),Z525⟩,⟨Z1217,Z4654,Z1217,Z1217⟩,⟨(R u102 Z1956 102),Z5321,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2853 127),(R Z6897 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4062 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1378,(R Z4801 u12 12),Z1378,Z1378⟩,⟨Z2213,Z5483,Z2213,Z2213⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7168 u52 52) u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,(R Z7459 u52 52),(R Z163 u12 12)⟩,⟨(R u84 Z948 84),Z4315,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4947 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z5800,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3725,(R (R Z7693 u28 28) u108 108),(R u7 Z341 7)⟩,⟨Z1105,Z4456,Z1105,Z1105⟩,⟨Z1797,(R Z5047 u78 78),Z1797,Z1797⟩,⟨(R u84 Z2707 84),Z6811,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z593,Z3947,Z593,Z593⟩,⟨(R u57 Z1248 57),Z4688,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z5354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z6937,Z2888,Z2888⟩⟩,⟨⟨Z790,(R Z4095 u78 78),Z790,Z790⟩,⟨(R u84 Z1428 84),(R Z4829 u12 12),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2248,Z5514,Z2248,Z2248⟩,⟨Z3318,(R (R Z7253 u28 28) u108 108),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z7272,(R u1 Z4 1)⟩,⟨Z803,(R Z4102 u78 78),Z803,Z803⟩,⟨(R u84 Z1434 84),(R Z4834 u12 12),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,Z5551,Z2295,Z2295⟩⟩,⟨⟨Z182,Z3528,(R Z7480 u104 104),Z182⟩,⟨(R u84 Z997 84),Z4335,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1637,(R Z4953 u78 78),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z5809,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3737,(R Z7716 u52 52),(R u71 Z362 71)⟩,⟨Z1114,Z4478,Z1114,Z1114⟩,⟨Z1814,Z5193,Z1814,Z1814⟩,⟨(R u84 Z2712 84),(R Z6824 u104 104),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z598 u108 108),(R Z3983 u12 12),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1274 121),Z4711,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z5382,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,Z6953,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3376,Z7309,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1478,(R Z4874 u12 12),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5572,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z247,Z3579,(R Z7547 u104 104),Z247⟩,⟨(R u84 Z1013 84),Z4359,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u1 Z1672 1),(R Z4974 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z5833,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z422 65),Z3783,(R (R Z7755 u28 28) u108 108),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z4596,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1842 u52 52),Z5239,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2767 u125 125),Z6860,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z651,(R Z4018 u12 12),Z651,Z651⟩,⟨Z1322,(R (R Z4746 u12 12) u78 78),Z1322,Z1322⟩,⟨(R u57 Z2099 57),Z5401,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3425,Z7346,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z4248,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u126 Z1544 126),(R Z4894 u12 12),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2437 127),Z5632,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3620,(R (R Z7595 u28 28) u52 52),(R u7 Z312 7)⟩,⟨Z1047,Z4399,Z1047,Z1047⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4996 u78 78),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2644,Z5869,Z2644,Z2644⟩⟩,⟨⟨(R u106 Z482 106),Z3828,(R Z7801 u52 52),(R u106 Z482 106)⟩,⟨Z1184,Z4632,Z1184,Z1184⟩,⟨(R Z1894 u38 38),Z5292,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2828,Z6886,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z714 7),(R Z4040 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1364 u28 28),(R Z4784 u12 12),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5445,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7073,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7419 u108 108),Z88⟩,⟨Z915,Z4291,Z915,Z915⟩,⟨Z1590,(R Z4933 u78 78),Z1590,Z1590⟩,⟨Z2472,Z5690,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z330 71),Z3665,(R Z7643 u28 28),(R u71 Z330 71)⟩,⟨Z1076,Z4438,Z1076,Z1076⟩,⟨Z1765,(R Z5033 u78 78),Z1765,Z1765⟩,⟨Z2664,Z6773,Z2664,Z2664⟩⟩,⟨⟨Z543,Z3863,Z543,Z543⟩,⟨Z1223,Z4662,Z1223,Z1223⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5332,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u127 Z2859 127),Z6918,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4067 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1388,(R Z4808 u12 12),Z1388,Z1388⟩,⟨Z2232,Z5489,Z2232,Z2232⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z7198 u108 108),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3335,(R (R Z7283 u104 104) u108 108),(R u1 Z9 1)⟩,⟨(R Z807 u78 78),(R Z4107 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1439,(R Z4841 u12 12),Z1439,Z1439⟩,⟨(R u46 Z2304 46),Z5557,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u84 Z186 84),Z3545,(R Z7491 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),Z4341,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1644,(R Z4959 u78 78),Z1644,Z1644⟩,⟨(R u121 Z2548 121),Z5818,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3742,(R Z7734 u28 28),(R u71 Z368 71)⟩,⟨Z1123,Z4486,Z1123,Z1123⟩,⟨Z1818,Z5202,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6835 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z615,(R Z3990 u12 12),Z615,Z615⟩,⟨(R u121 Z1280 121),Z4722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2035,Z5386,Z2035,Z2035⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6961 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3384,Z7320,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4223,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1487,(R Z4879 u12 12),Z1487,Z1487⟩,⟨Z2401,Z5589,Z2401,Z2401⟩⟩,⟨⟨(R Z271 u38 38),Z3594,(R (R Z7562 u52 52) u108 108),(R Z271 u38 38)⟩,⟨(R u84 Z1017 84),Z4370,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u65 Z1692 65),(R Z4979 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u122 122),Z5840,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z3789,(R (R Z7762 u28 28) u104 104),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z4603,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1848,Z5251,Z1848,Z1848⟩,⟨(R u126 Z2800 126),(R Z6865 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z657,(R Z4022 u12 12),Z657,Z657⟩,⟨Z1331,(R Z4768 u12 12),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5408,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3018,(R Z7017 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R (R Z7358 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z897,Z4259,Z897,Z897⟩,⟨Z1558,(R Z4899 u12 12),Z1558,Z1558⟩,⟨(R u127 Z2444 127),Z5640,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3635,Z7605,(R u7 Z317 7)⟩,⟨Z1053,Z4406,Z1053,Z1053⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5000 u78 78),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2649,(R Z6727 u108 108),Z2649,Z2649⟩⟩,⟨⟨Z512,Z3833,(R (R Z7823 u104 104) u108 108),Z512⟩,⟨Z1202,Z4642,Z1202,Z1202⟩,⟨(R u102 Z1900 102),Z5298,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2837,Z6890,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z722 7),(R Z4055 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1370,(R Z4790 u12 12),Z1370,Z1370⟩,⟨Z2196,Z5474,Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z7112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3498,Z7437,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z4298,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u127 Z1595 127),(R Z4938 u78 78),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5791,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z334,Z3691,(R (R Z7648 u28 28) u108 108),Z334⟩,⟨Z1088,Z4442,Z1088,Z1088⟩,⟨Z1773,(R Z5038 u78 78),Z1773,Z1773⟩,⟨(R u84 Z2696 84),(R Z6788 u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,⟨(R u84 Z1227 84),Z4675,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1981 7),Z5340,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2864,(R Z6922 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z772,(R Z4076 u78 78),Z772,Z772⟩,⟨Z1392,(R Z4817 u12 12),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z5494,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3257 127),Z7220,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z7289 u108 108),(R u1 Z15 1)⟩,⟨Z811,(R Z4114 u78 78),Z811,Z811⟩,⟨Z1461,(R Z4845 u12 12),Z1461,Z1461⟩,⟨Z2334,Z5562,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,Z7506,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1005 84),Z4346,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1655 u128 128),(R Z4963 u78 78),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2560,Z5823,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R (R Z7743 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1127,Z4494,Z1127,Z1127⟩,⟨Z1823,Z5213,Z1823,Z1823⟩,⟨(R Z2745 u61 61),(R (R Z6844 u28 28) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z625,(R Z3996 u12 12),Z625,Z625⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z4736 u12 12) u78 78),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2049,Z5392,Z2049,Z2049⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,Z7332,(R u65 Z32 65)⟩,⟨Z869,Z4227,Z869,Z869⟩,⟨(R Z1497 u125 125),(R Z4884 u12 12),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2428,Z5618,Z2428,Z2428⟩⟩,⟨⟨(R Z294 u78 78),Z3611,Z7581,(R Z294 u78 78)⟩,⟨(R u84 Z1021 84),Z4387,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u65 Z1700 65),(R Z4985 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5847,Z2613,Z2613⟩⟩,⟨⟨Z446,Z3806,(R (R Z7766 u28 28) u52 52),Z446⟩,⟨(R u71 Z1165 71),Z4621,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5280,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 Z2809 126),(R (R Z6874 u104 104) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4027 u12 12),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1339 u122 122),(R Z4775 u12 12),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2125 121),Z5424,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z7032 u52 52) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3447,(R Z7378 u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4279,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1579 u63 63),(R Z4923 u78 78),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2455 46),Z5676,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u71 Z321 71),Z3644,(R Z7616 u52 52),(R u71 Z321 71)⟩,⟨Z1062,Z4411,Z1062,Z1062⟩,⟨(R u102 Z1750 102),(R Z5024 u78 78),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2656,(R Z6754 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z518 u12 12),Z3840,(R (R Z7828 u52 52) u108 108),(R Z518 u12 12)⟩,⟨Z1212,Z4650,Z1212,Z1212⟩,⟨Z1911,Z5318,Z1911,Z1911⟩,⟨(R Z2850 u63 63),Z6894,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4059 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1375,(R Z4794 u12 12),Z1375,Z1375⟩,⟨Z2209,Z5479,Z2209,Z2209⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7153 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R (R Z7449 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4307,Z943,Z943⟩,⟨Z1606,(R Z4944 u78 78),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z5796,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3703,(R Z7676 u52 52),(R u7 Z338 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4450,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1790,(R Z5043 u78 78),Z1790,Z1790⟩,⟨(R u84 Z2702 84),(R Z6801 u104 104),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,⟨(R u57 Z1239 57),Z4683,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1990 7),Z5346,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2869 127),(R Z6928 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4091 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1423,(R Z4821 u12 12),Z1423,Z1423⟩,⟨(R Z2240 u108 108),Z5504,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7248 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7298,(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4195,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4869 u12 12),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5567,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3568,(R Z7520 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),Z4354,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1659,(R Z4970 u78 78),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z5828,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z410,Z3775,(R (R Z7750 u28 28) u108 108),Z410⟩,⟨(R u7 Z1135 7),Z4590,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1831,Z5227,Z1831,Z1831⟩,⟨Z2758,(R Z6852 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z646 u78 78),(R Z4004 u12 12),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4742 u12 12) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2055,Z5397,Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6985,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,Z7336,(R u1 Z37 1)⟩,⟨Z883,Z4239,Z883,Z883⟩,⟨(R u126 Z1533 126),(R Z4889 u12 12),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2432,Z5627,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z306 7),Z3615,(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨Z1038,Z4393,Z1038,Z1038⟩,⟨Z1706,(R Z4989 u78 78),Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z5857,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u106 Z470 106),Z3824,(R (R Z7787 u104 104) u108 108),(R u106 Z470 106)⟩,⟨(R u71 Z1172 71),Z4625,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5287,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2816 126),(R Z6880 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z705,(R Z4034 u12 12),Z705,Z705⟩,⟨Z1355,(R Z4779 u12 12),Z1355,Z1355⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5434,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3046 121),Z7059,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,(R Z7407 u108 108),(R u65 Z69 65)⟩,⟨Z907,Z4284,Z907,Z907⟩,⟨Z1585,(R Z4929 u78 78),Z1585,Z1585⟩,⟨Z2463,Z5684,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z3651,(R Z7633 u28 28),(R u71 Z326 71)⟩,⟨Z1072,Z4416,Z1072,Z1072⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5029 u78 78),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2660,Z6761,Z2660,Z2660⟩⟩,⟨⟨Z529,Z3859,(R (R Z7843 u104 104) u108 108),Z529⟩,⟨(R u84 Z1219 84),Z4655,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z1957 102),Z5322,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2854,Z6898,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z745 71),(R Z4063 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1379,(R Z4804 u12 12),Z1379,Z1379⟩,⟨Z2214,Z5484,Z2214,Z2214⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7176,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3521,(R Z7469 u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z4318,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z4948 u78 78),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z5802,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3727,(R (R Z7695 u28 28) u52 52),(R u7 Z342 7)⟩,⟨Z1107,Z4458,Z1107,Z1107⟩,⟨Z1799,(R Z5049 u78 78),Z1799,Z1799⟩,⟨(R u84 Z2708 84),(R Z6813 u104 104),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z594 u108 108),Z3963,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1265 121),Z4695,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),Z5355,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6939,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z791,(R Z4096 u78 78),Z791,Z791⟩,⟨(R u84 Z1429 84),(R Z4830 u12 12),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2250,Z5516,Z2250,Z2250⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z7273 u104 104),(R u1 Z5 1)⟩,⟨Z804,(R Z4103 u78 78),Z804,Z804⟩,⟨(R u84 Z1435 84),(R Z4835 u12 12),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2297 46),Z5552,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u84 Z183 84),Z3530,(R (R Z7481 u52 52) u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),Z4338,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1638,(R Z4954 u78 78),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z5811,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3738,(R (R Z7723 u104 104) u108 108),(R u71 Z363 71)⟩,⟨Z1116,Z4480,Z1116,Z1116⟩,⟨Z1815,Z5195,Z1815,Z1815⟩,⟨Z2713,(R Z6825 u108 108),Z2713,Z2713⟩⟩,⟨⟨Z599,(R Z3984 u12 12),Z599,Z599⟩,⟨(R u121 Z1276 121),Z4712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),Z5383,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6955 u108 108),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3378,(R Z7310 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4207,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1481,(R Z4876 u12 12),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5574,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z268,Z3589,(R Z7548 u108 108),Z268⟩,⟨(R u84 Z1014 84),Z4360,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u1 Z1675 1),(R Z4975 u78 78),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2599,Z5835,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z424 65),Z3784,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z4598,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1843 u52 52),Z5242,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2769 u125 125),(R Z6861 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z653,(R Z4019 u12 12),Z653,Z653⟩,⟨Z1325,(R (R Z4747 u12 12) u78 78),Z1325,Z1325⟩,⟨(R Z2105 u42 42),Z5403,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2962 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7347,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4254,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1547 u78 78),(R Z4895 u12 12),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u127 Z2439 127),Z5633,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3627,(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨Z1049,Z4400,Z1049,Z1049⟩,⟨(R Z1735 u38 38),(R Z4997 u78 78),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨(R u106 Z486 106),Z3829,(R (R Z7808 u104 104) u108 108),(R u106 Z486 106)⟩,⟨Z1191,Z4635,Z1191,Z1191⟩,⟨(R Z1895 u38 38),Z5293,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2829,Z6887,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z716 7),(R Z4042 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1365 u28 28),(R Z4785 u12 12),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,Z5446,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7078 u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R Z7421 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4292,Z917,Z917⟩,⟨Z1591,(R Z4934 u78 78),Z1591,Z1591⟩,⟨(R Z2479 u64 64),Z5691,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3670,(R Z7644 u28 28),(R u71 Z331 71)⟩,⟨Z1077,Z4439,Z1077,Z1077⟩,⟨Z1767,(R Z5034 u78 78),Z1767,Z1767⟩,⟨Z2665,(R Z6774 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z544,Z3864,Z544,Z544⟩,⟨Z1224,Z4665,Z1224,Z1224⟩,⟨(R (R u102 Z1975 102) u110 110),Z5333,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2860 127),Z6919,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z758,(R Z4068 u78 78),Z758,Z758⟩,⟨Z1389,(R Z4809 u12 12),Z1389,Z1389⟩,⟨Z2233,Z5490,Z2233,Z2233⟩,⟨(R u127 Z3254 127),(R Z7200 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R Z7284 u104 104),(R u1 Z12 1)⟩,⟨(R Z808 u78 78),(R Z4108 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u84 Z1440 84),(R Z4842 u12 12),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z5559,Z2310,Z2310⟩⟩,⟨⟨(R u84 Z187 84),Z3546,Z7494,(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4342,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1646,(R Z4960 u78 78),Z1646,Z1646⟩,⟨(R u121 Z2550 121),Z5819,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z386 u104 104),Z3750,(R (R Z7737 u28 28) u108 108),(R Z386 u104 104)⟩,⟨Z1124,Z4487,Z1124,Z1124⟩,⟨Z1819,Z5203,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z618,(R Z3991 u12 12),Z618,Z618⟩,⟨Z1282,Z4724,Z1282,Z1282⟩,⟨Z2036,Z5388,Z2036,Z2036⟩,⟨(R (R Z2930 u104 104) u128 128),Z6964,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4224,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1490,(R Z4880 u12 12),Z1490,Z1490⟩,⟨Z2402,Z5590,Z2402,Z2402⟩⟩,⟨⟨(R u102 Z286 102),Z3595,(R Z7568 u28 28),(R u102 Z286 102)⟩,⟨(R u84 Z1018 84),Z4374,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u65 Z1694 65),(R Z4982 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),Z5841,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3801,(R (R Z7763 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z4604,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1854,Z5277,Z1854,Z1854⟩,⟨(R u126 Z2803 126),Z6866,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4023 u12 12),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1336 u122 122),(R Z4769 u12 12),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5409,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3020 57),(R Z7018 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,(R (R Z7360 u28 28) u52 52),(R u65 Z62 65)⟩,⟨Z899,Z4262,Z899,Z899⟩,⟨Z1559,(R Z4901 u12 12),Z1559,Z1559⟩,⟨(R u127 Z2446 127),Z5643,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3637,Z7612,(R u71 Z318 71)⟩,⟨Z1054,Z4407,Z1054,Z1054⟩,⟨(R u102 Z1744 102),(R Z5021 u78 78),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2651,Z6741,Z2651,Z2651⟩⟩,⟨⟨(R Z514 u12 12),Z3835,(R Z7824 u104 104),(R Z514 u12 12)⟩,⟨(R Z1203 u20 20),Z4643,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z1902 102),Z5300,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2847 u63 63),(R Z6891 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4056 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1372,(R Z4791 u12 12),Z1372,Z1372⟩,⟨Z2198,Z5475,Z2198,Z2198⟩,⟨Z3071,(R Z7126 u52 52),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3500,(R Z7440 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z4302,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u127 Z1597 127),(R Z4939 u78 78),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5792,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3692,(R (R Z7650 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4443,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1782,(R Z5039 u78 78),Z1782,Z1782⟩,⟨Z2698,(R Z6789 u108 108),Z2698,Z2698⟩⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,⟨Z1228,Z4676,Z1228,Z1228⟩,⟨(R u7 Z1984 7),Z5343,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2865 127),Z6923,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z774,(R Z4086 u78 78),Z774,Z774⟩,⟨Z1393,(R Z4818 u12 12),Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z5495,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7224,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,Z7293,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4115 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4846 u12 12),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5563,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3563,(R Z7508 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1006 84),Z4347,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1656 u128 128),(R Z4964 u78 78),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2570,Z5824,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z396 1),Z3757,(R (R Z7744 u28 28) u108 108),(R u1 Z396 1)⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨Z1825,Z5214,Z1825,Z1825⟩,⟨Z2748,(R (R Z6846 u28 28) u52 52),Z2748,Z2748⟩⟩,⟨⟨Z638,(R Z3997 u12 12),Z638,Z638⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4737 u12 12) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2052 u38 38),Z5393,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),(R Z6978 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3401,(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨Z871,Z4228,Z871,Z871⟩,⟨(R Z1498 u125 125),(R Z4885 u12 12),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z5619,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z302 7),Z3612,(R Z7588 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1022 84),Z4389,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u65 Z1701 65),(R Z4986 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z5848,Z2629,Z2629⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3809,(R (R Z7768 u28 28) u52 52),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1167 71),Z4622,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1867 u104 104),Z5283,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6876 u52 52) u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4028 u12 12),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1340 u122 122),(R Z4776 u12 12),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2126 121),Z5425,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R Z7381 u52 52),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4281,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1580,(R Z4924 u78 78),Z1580,Z1580⟩,⟨(R u46 Z2458 46),Z5680,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u71 Z322 71),Z3645,(R (R Z7623 u104 104) u108 108),(R u71 Z322 71)⟩,⟨Z1064,Z4412,Z1064,Z1064⟩,⟨(R u106 Z1752 106),(R Z5025 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2657,Z6757,Z2657,Z2657⟩⟩,⟨⟨Z519,Z3841,(R Z7829 u108 108),Z519⟩,⟨(R u84 Z1213 84),Z4651,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1914,Z5319,Z1914,Z1914⟩,⟨(R Z2851 u63 63),Z6895,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4060 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1376,(R Z4796 u12 12),Z1376,Z1376⟩,⟨Z2210,Z5481,Z2210,Z2210⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7154 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R (R Z7451 u28 28) u52 52),Z141⟩,⟨(R u84 Z945 84),Z4308,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1614,(R Z4945 u78 78),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z5797,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3716,(R (R Z7683 u52 52) u108 108),(R u7 Z339 7)⟩,⟨Z1103,Z4451,Z1103,Z1103⟩,⟨Z1791,(R Z5044 u78 78),Z1791,Z1791⟩,⟨Z2704,(R Z6802 u108 108),Z2704,Z2704⟩⟩,⟨⟨Z583,Z3927,Z583,Z583⟩,⟨(R u57 Z1242 57),Z4684,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1992 7),Z5347,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,Z6931,Z2874,Z2874⟩⟩,⟨⟨Z782,(R Z4092 u78 78),Z782,Z782⟩,⟨(R u84 Z1425 84),(R Z4822 u12 12),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,Z5512,Z2241,Z2241⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7250 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7300,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4198,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1473 u61 61),(R Z4870 u12 12),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5568,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3570,(R (R Z7527 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),Z4355,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u1 Z1663 1),(R Z4971 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z4592,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1833,Z5228,Z1833,Z1833⟩,⟨Z2761,Z6856,Z2761,Z2761⟩⟩,⟨⟨(R Z647 u78 78),(R Z4014 u12 12),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1315,(R (R Z4743 u12 12) u78 78),Z1315,Z1315⟩,⟨Z2083,Z5398,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z6988 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7337,(R u1 Z38 1)⟩,⟨Z884,Z4243,Z884,Z884⟩,⟨(R u126 Z1535 126),(R Z4890 u12 12),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2433 127),Z5628,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3616,(R (R Z7592 u28 28) u104 104),(R u7 Z308 7)⟩,⟨Z1041,Z4394,Z1041,Z1041⟩,⟨Z1712,(R Z4993 u78 78),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z5858,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u106 Z476 106),Z3825,(R (R Z7792 u52 52) u108 108),(R u106 Z476 106)⟩,⟨(R u71 Z1174 71),Z4627,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1871,Z5288,Z1871,Z1871⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6883 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4035 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1358,(R Z4780 u12 12),Z1358,Z1358⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5435,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3047 121),Z7062,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3471,(R Z7413 u28 28),(R u65 Z70 65)⟩,⟨Z908,Z4286,Z908,Z908⟩,⟨(R u127 Z1586 127),(R Z4930 u78 78),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u46 Z2465 46),Z5685,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z327 71),Z3656,Z7636,(R u71 Z327 71)⟩,⟨Z1073,Z4421,Z1073,Z1073⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5030 u78 78),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2661,Z6766,Z2661,Z2661⟩⟩,⟨⟨Z535,Z3860,(R (R (R Z7844 u52 52) u104 104) u108 108),Z535⟩,⟨(R u84 Z1220 84),Z4658,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z1969 102),Z5325,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R Z6899 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z746 71),(R Z4064 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1384,(R Z4805 u12 12),Z1384,Z1384⟩,⟨Z2226,Z5485,Z2226,Z2226⟩,⟨(R (R Z3121 u108 108) u122 122),Z7181,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3522,(R Z7470 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z958,Z4322,Z958,Z958⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4949 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z5804,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3729,Z7698,(R u7 Z343 7)⟩,⟨Z1108,Z4460,Z1108,Z1108⟩,⟨Z1802,(R Z5051 u78 78),Z1802,Z1802⟩,⟨Z2709,(R Z6814 u108 108),Z2709,Z2709⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z3974 u12 12) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1268 121),Z4699,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z5356,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6942 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z794,(R Z4097 u78 78),Z794,Z794⟩,⟨Z1430,(R Z4831 u12 12),Z1430,Z1430⟩,⟨Z2259,Z5518,Z2259,Z2259⟩,⟨Z3321,(R (R Z7255 u28 28) u52 52),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R Z7274 u108 108),(R u1 Z6 1)⟩,⟨(R Z805 u78 78),(R Z4104 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u84 Z1437 84),(R Z4836 u12 12),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2299 46),Z5553,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3531,(R (R Z7484 u52 52) u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z4339,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1640,(R Z4957 u78 78),Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z5814,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3739,(R (R Z7725 u52 52) u104 104),(R u71 Z365 71)⟩,⟨Z1118,Z4484,Z1118,Z1118⟩,⟨Z1816,Z5200,Z1816,Z1816⟩,⟨Z2719,Z6832,Z2719,Z2719⟩⟩,⟨⟨Z606,(R Z3986 u12 12),Z606,Z606⟩,⟨(R u121 Z1277 121),Z4715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),Z5384,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2926 u128 128),(R Z6957 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,Z7313,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4218,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1484,(R Z4877 u12 12),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5575,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R Z269 u38 38),Z3591,(R (R Z7557 u104 104) u108 108),(R Z269 u38 38)⟩,⟨(R u84 Z1015 84),Z4362,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1680,(R Z4976 u78 78),Z1680,Z1680⟩,⟨Z2602,Z5838,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z427 65),Z3786,(R (R Z7760 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z4599,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1844 u52 52),Z5243,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2770 u125 125),Z6863,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z654,(R Z4020 u12 12),Z654,Z654⟩,⟨Z1326,(R (R Z4748 u12 12) u78 78),Z1326,Z1326⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5404,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2963 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R Z7351 u52 52),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4255,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1553,(R Z4896 u12 12),Z1553,Z1553⟩,⟨(R u127 Z2441 127),Z5636,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3632,Z7598,(R u7 Z315 7)⟩,⟨Z1050,Z4402,Z1050,Z1050⟩,⟨(R u106 Z1740 106),(R Z4998 u78 78),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2646,Z6724,Z2646,Z2646⟩⟩,⟨⟨(R Z487 u78 78),Z3830,(R (R Z7810 u52 52) u104 104),(R Z487 u78 78)⟩,⟨Z1196,Z4639,Z1196,Z1196⟩,⟨Z1897,Z5294,Z1897,Z1897⟩,⟨Z2831,Z6888,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z719 7),(R Z4053 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1368,(R Z4786 u12 12),Z1368,Z1368⟩,⟨Z2191,Z5447,Z2191,Z2191⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,Z7427,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4294,Z932,Z932⟩,⟨(R u127 Z1592 127),(R Z4935 u78 78),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z5789,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3689,(R Z7645 u28 28),(R u71 Z332 71)⟩,⟨Z1079,Z4440,Z1079,Z1079⟩,⟨Z1770,(R Z5036 u78 78),Z1770,Z1770⟩,⟨Z2693,(R Z6775 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨(R u84 Z1225 84),Z4666,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5334,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2862 127),Z6920,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z761,(R Z4071 u78 78),Z761,Z761⟩,⟨Z1390,(R Z4810 u12 12),Z1390,Z1390⟩,⟨Z2234,Z5491,Z2234,Z2234⟩,⟨(R u127 Z3255 127),Z7208,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R Z7287 u108 108),(R u1 Z13 1)⟩,⟨Z809,(R Z4112 u78 78),Z809,Z809⟩,⟨Z1443,(R Z4843 u12 12),Z1443,Z1443⟩,⟨(R Z2321 u61 61),Z5560,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z189,Z3547,(R Z7502 u28 28),Z189⟩,⟨(R u84 Z1003 84),Z4343,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1649,(R Z4961 u78 78),Z1649,Z1649⟩,⟨(R u121 Z2551 121),Z5820,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z387,Z3752,(R (R Z7739 u28 28) u52 52),Z387⟩,⟨Z1125,Z4488,Z1125,Z1125⟩,⟨Z1820,Z5206,Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z620,(R Z3992 u12 12),Z620,Z620⟩,⟨Z1288,(R (R Z4734 u12 12) u78 78),Z1288,Z1288⟩,⟨Z2047,Z5390,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z7325,(R u65 Z30 65)⟩,⟨Z859,Z4225,Z859,Z859⟩,⟨(R Z1495 u125 125),(R Z4881 u12 12),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u63 63),Z5591,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3596,Z7572,(R u102 Z289 102)⟩,⟨(R u84 Z1019 84),Z4385,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u65 Z1695 65),(R Z4983 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u122 122),Z5843,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z436,Z3803,(R (R (R Z7764 u28 28) u52 52) u108 108),Z436⟩,⟨(R u71 Z1161 71),Z4607,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1860,Z5278,Z1860,Z1860⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6867 u52 52),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4024 u12 12),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1337 u122 122),(R Z4771 u12 12),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2121 121),Z5413,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z7020 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,Z7370,(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z4266,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1564,(R Z4921 u78 78),Z1564,Z1564⟩,⟨Z2449,Z5673,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z319 71),Z3641,(R Z7613 u104 104),(R u71 Z319 71)⟩,⟨Z1056,Z4408,Z1056,Z1056⟩,⟨(R u106 Z1746 106),(R Z5022 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2652,(R Z6743 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z515 u12 12),Z3837,(R (R Z7825 u52 52) u104 104),(R Z515 u12 12)⟩,⟨(R Z1205 u20 20),Z4644,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z1903 102),Z5308,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2848,Z6892,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z725 7),(R Z4057 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1373,(R Z4792 u12 12),Z1373,Z1373⟩,⟨Z2204,Z5476,Z2204,Z2204⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7133 u28 28) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3501,(R Z7442 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z4303,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u127 Z1598 127),(R Z4940 u78 78),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z5793,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3694,(R Z7668 u104 104),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4446,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1787,(R Z5040 u78 78),Z1787,Z1787⟩,⟨(R u84 Z2699 84),Z6790,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z577,(R Z3895 u12 12),Z577,Z577⟩,⟨Z1232,Z4679,Z1232,Z1232⟩,⟨(R u7 Z1986 7),Z5344,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2866 127),Z6925,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z778,(R Z4088 u78 78),Z778,Z778⟩,⟨Z1421,(R Z4819 u12 12),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z5496,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7232,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,Z7295,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4116 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4847 u12 12),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z5564,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3564,(R Z7510 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z4348,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1657 u128 128),(R Z4966 u78 78),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5825,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3762,(R (R Z7746 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1129,Z4502,Z1129,Z1129⟩,⟨Z1827,Z5215,Z1827,Z1827⟩,⟨Z2749,(R Z6847 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z641,(R Z3998 u12 12),Z641,Z641⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4738 u12 12) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u38 38),Z5394,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2946 57),(R Z6980 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7334,(R u65 Z34 65)⟩,⟨Z873,Z4231,Z873,Z873⟩,⟨(R Z1499 u125 125),(R Z4886 u12 12),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2430 127),Z5625,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3613,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨Z1023,Z4391,Z1023,Z1023⟩,⟨(R u65 Z1703 65),(R Z4987 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z5850,Z2632,Z2632⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z3822,(R Z7777 u104 104),(R (R Z464 u12 12) u42 42)⟩,⟨(R u71 Z1169 71),Z4623,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1868 u108 108),Z5285,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2813 126),(R Z6878 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4030 u12 12),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1341,(R Z4777 u12 12),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5427,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7056,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R (R Z7393 u52 52) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4282,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u127 Z1583 127),(R Z4925 u78 78),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2459,Z5681,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z324 71),Z3647,(R Z7627 u108 108),(R u71 Z324 71)⟩,⟨Z1067,Z4414,Z1067,Z1067⟩,⟨(R u106 Z1753 106),(R Z5026 u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,(R Z6759 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z522,Z3854,(R Z7832 u52 52),Z522⟩,⟨(R u84 Z1215 84),Z4652,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1923,Z5320,Z1923,Z1923⟩,⟨Z2852,(R Z6896 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z740 71),(R Z4061 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1377,(R Z4799 u12 12),Z1377,Z1377⟩,⟨Z2212,Z5482,Z2212,Z2212⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7163 u104 104) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3517,Z7454,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),Z4314,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4946 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z5798,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3722,(R (R Z7692 u28 28) u104 104),(R u7 Z340 7)⟩,⟨Z1104,Z4454,Z1104,Z1104⟩,⟨Z1794,(R Z5045 u78 78),Z1794,Z1794⟩,⟨(R u84 Z2705 84),(R Z6808 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z584,Z3939,Z584,Z584⟩,⟨(R u57 Z1245 57),Z4687,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1993 7),Z5349,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R Z783 u12 12),(R Z4094 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1426,(R Z4824 u12 12),Z1426,Z1426⟩,⟨Z2247,Z5513,Z2247,Z2247⟩,⟨Z3317,(R (R Z7252 u28 28) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7303 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4199,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1475,(R Z4872 u12 12),Z1475,Z1475⟩,⟨(R (R Z2346 u110 110) u125 125),Z5569,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3572,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1011 84),Z4356,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u1 Z1666 1),(R Z4972 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5830,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R (R Z7752 u28 28) u52 52),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z4594,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1836,Z5231,Z1836,Z1836⟩,⟨Z2764,(R Z6858 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z649 u78 78),(R Z4016 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1316,(R (R Z4744 u12 12) u78 78),Z1316,Z1316⟩,⟨(R u57 Z2095 57),Z5399,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z6990 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R Z7338 u104 104),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z4244,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u126 Z1539 126),(R Z4891 u12 12),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,Z5629,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z309 7),Z3617,(R (R Z7593 u28 28) u108 108),(R u7 Z309 7)⟩,⟨Z1044,Z4396,Z1044,Z1044⟩,⟨Z1715,(R Z4994 u78 78),Z1715,Z1715⟩,⟨Z2640,Z5864,Z2640,Z2640⟩⟩,⟨⟨Z480,Z3826,(R Z7798 u104 104),Z480⟩,⟨(R u71 Z1175 71),Z4628,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1883,Z5289,Z1883,Z1883⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z710 7),(R Z4036 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1361,(R Z4781 u12 12),Z1361,Z1361⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5437,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u121 Z3048 121),(R Z7064 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,Z7416,(R u65 Z71 65)⟩,⟨Z909,Z4288,Z909,Z909⟩,⟨(R u127 Z1588 127),(R Z4931 u78 78),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u46 Z2467 46),Z5687,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z328 71),Z3661,(R Z7639 u108 108),(R u71 Z328 71)⟩,⟨Z1074,Z4422,Z1074,Z1074⟩,⟨(R u102 Z1757 102),(R Z5031 u78 78),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2662,Z6767,Z2662,Z2662⟩⟩,⟨⟨Z540,Z3861,(R (R Z7845 u104 104) u108 108),Z540⟩,⟨(R u84 Z1221 84),Z4659,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5327,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2856 127),Z6900,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4065 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1386,(R Z4806 u12 12),Z1386,Z1386⟩,⟨Z2228,Z5486,Z2228,Z2228⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7182,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3524,(R Z7472 u52 52),(R u84 Z179 84)⟩,⟨Z961,Z4323,Z961,Z961⟩,⟨Z1633,(R Z4950 u78 78),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z5805,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3732,(R Z7713 u104 104),(R u7 Z344 7)⟩,⟨Z1110,Z4461,Z1110,Z1110⟩,⟨Z1805,(R Z5052 u78 78),Z1805,Z1805⟩,⟨(R u84 Z2710 84),(R Z6816 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z3976 u12 12) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1270 121),Z4703,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2016 71),Z5357,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6947,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z801,(R Z4099 u78 78),Z801,Z801⟩,⟨(R u84 Z1431 84),(R Z4832 u12 12),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5524,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3323,Z7258,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41603 ok41603)
