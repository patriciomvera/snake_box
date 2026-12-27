import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s23070 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819738703521300504) (lf 155653) (lf 155653)) (node (lf 11611234445) (lf 864791191127326774) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 137999044902938) (lf 1794139) (lf 1794139)) (node (lf 3440987) (lf 891820485338775620) (lf 3440987) (lf 3440987))) (node (node (lf 112711552966797) (lf 954848888547131420) (lf 112711552966797) (lf 112711552966797)) (node (lf 1116998272919437464) (lf 126450951569466) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1099008066820260036) (lf 1103512763877933126) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 810733704162213916)) (node (node (lf 6715326495144419672198) (lf 864785690750566444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 954875284410613892) (lf 1080990361923141704) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056437) (lf 972885277557686280) (lf 2056437) (lf 2056437)) (lf 1026920779927552054)) (node (node (lf 6375858207) (lf 98964502691892) (lf 6375858207) (lf 6375858207)) (node (lf 1966284) (lf 138002265882632) (lf 1966284) (lf 1966284)) (node (lf 3293449) (lf 7969849205141493235732) (lf 3293449) (lf 3293449)) (lf 1035947767908483083))) (node (node (node (lf 1597575) (lf 1035911484024619032) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 1026920779055136822) (lf 16040583343) (lf 16040583343)) (node (lf 15101305045) (lf 1130534359092019232) (lf 15101305045) (lf 15101305045)) (lf 3391851)) (node (node (lf 2214731789) (lf 954848888547246108) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 1080969471201968192) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755045) (lf 720652908340805640) (lf 66527500755045) (lf 66527500755045)) (lf 1116978478555529244)) (node (node (lf 14563877013) (lf 864785693569187884) (lf 14563877013) (lf 14563877013)) (node (lf 40136939708425) (lf 1035944470984310868) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)) (lf 125353654517818)) (node (node (lf 53330676293657) (lf 1116991671688036404) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531272257522516036) (lf 1103490769752735756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 8191237156723686408214) (lf 3227927) (lf 3227927)) (lf 125352782102539))) (node (node (node (lf 2483200005) (lf 9150611964845915668504) (lf 2483200005) (lf 2483200005)) (node (lf 12148170915) (lf 1116998268757737530) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 16442523686) (lf 1843297) (lf 1843297)) (lf 3506553)) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362592289) (lf 8412724209487914467392) (lf 4362592289) (lf 4362592289)) (node (lf 16175177933) (lf 891795194289242120) (lf 16175177933) (lf 16175177933)) (lf 1080958476085461003)) (node (node (lf 8043492070650799079562) (lf 9150503889449974857772) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99740291233317385788735498) (lf 1080989262411546724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161192) (lf 7305631306099873546252) (lf 206716307161192) (lf 206716307161192)) (lf 1035933474257109003)) (node (node (lf 1008911880453062808) (lf 1008905279691817012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14967054535) (lf 134700107366420) (lf 14967054535) (lf 14967054535)) (node (lf 3211559) (lf 972865486348140576) (lf 3211559) (lf 3211559)) (lf 702645108646051864))) (node (node (node (lf 9740205143286557491204) (lf 7822230220953321111580) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953510069) (lf 1008922871206674490) (lf 12953510069) (lf 12953510069)) (node (lf 6913024035) (lf 134702925938750) (lf 6913024035) (lf 6913024035)) (lf 83571943997464)) (node (node (lf 7822122132367603810436) (lf 810742494819418156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15235375299) (lf 1008922871206674504) (lf 15235375299) (lf 15235375299)) (node (lf 16108085478) (lf 6979616776) (lf 16108085478) (lf 16108085478)) (lf 954862086377865268)) (node (node (lf 121506840682645) (lf 819754092120686644) (lf 121506840682645) (lf 121506840682645)) (node (lf 14832738501) (lf 134700106678280) (lf 14832738501) (lf 14832738501)) (node (lf 3162371) (lf 5903651739295679725588) (lf 3162371) (lf 3162371)) (lf 126453166161992)) (node (node (lf 10847144912192639614982) (lf 864791188308705334) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972287513) (lf 134700241584150) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293511) (lf 107759119400998) (lf 3293511) (lf 3293511)) (lf 9150359763266782461976)))) (node (node (node (node (lf 286739) (lf 1026904284635545624) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 918834384642572342) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 1130496975696117792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 918828892453707914) (lf 1080949679992553500) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11584834533905444192282) (lf 131948912394298) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029942616103) (lf 134703731245130) (lf 61029942616103) (lf 61029942616103)) (lf 864776899690758172)) (node (node (lf 48929945346069) (lf 1026915279751823404) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026937276964839556) (lf 1117024657037197384) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056439) (lf 909835981346619400) (lf 2056439) (lf 2056439)) (lf 100064887291958)) (node (node (lf 14966595743) (lf 8412580087702768582708) (lf 14966595743) (lf 14966595743)) (node (lf 6107603027) (lf 16442523656) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 8191246162823429537812) (lf 3260685) (lf 3260685)) (lf 119855828156506))) (node (node (node (lf 1335443) (lf 83571340017688) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 1080963973644107830) (lf 1581231) (lf 1581231)) (node (lf 14832803997) (lf 16442523684) (lf 14832803997) (lf 14832803997)) (lf 3408241)) (node (node (lf 1812111379) (lf 85769021095964) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 918839884214009920) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755017) (lf 675621309442588680) (lf 66527500755017) (lf 66527500755017)) (lf 819749699509993516)) (node (node (lf 50029859676187) (lf 918828887084433452) (lf 50029859676187) (lf 50029859676187)) (node (lf 57730333745221) (lf 1080980467258097748) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079)) (lf 9329000506)) (node (node (lf 88521357631641) (lf 8265060178308352278580) (lf 88521357631641) (lf 88521357631641)) (node (lf 1531272257522401300) (lf 1130525561656688652) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162395) (lf 972859989864153110) (lf 3162395) (lf 3162395)) (lf 1080990363735162982))) (node (node (node (lf 13221666949) (lf 9150666008041444212760) (lf 13221666949) (lf 13221666949)) (node (lf 819754100241744018) (lf 119852807815226) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101321437) (lf 1130511270018580522) (lf 15101321437) (lf 15101321437)) (lf 3359103)) (node (node (lf 99516339626131) (lf 1008892086894460956) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581217) (lf 8486529200181396406336) (lf 1581217) (lf 1581217)) (node (lf 15906480301) (lf 720660604922314760) (lf 15906480301) (lf 15906480301)) (lf 94567329153068)) (node (node (lf 1286173) (lf 9150593961442522431532) (lf 1286173) (lf 1286173)) (node (lf 119860392116362) (lf 1080989263351119972) (lf 119860392116362) (lf 119860392116362)) (node (lf 136905708437720) (lf 891789696731234316) (lf 136905708437720) (lf 136905708437720)) (lf 1116998270033264704)) (node (node (lf 2886000675) (lf 8855464075059188760628) (lf 2886000675) (lf 2886000675)) (node (lf 14966907031) (lf 1130491477466808342) (lf 14966907031) (lf 14966907031)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179)) (lf 8264843990133075312664))) (node (node (node (lf 352267) (lf 8855247889082935050268) (lf 352267) (lf 352267)) (node (lf 16711688375) (lf 1117009263874179130) (lf 16711688375) (lf 16711688375)) (node (lf 15504007363) (lf 1130512371275055172) (lf 15504007363) (lf 15504007363)) (lf 954846693215076376)) (node (node (lf 7822230220957885309060) (lf 8043591158634331406380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55530505183301) (lf 1080980466318344264) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317723713640) (lf 108856349081608) (lf 202317723713640) (lf 202317723713640)) (lf 98965107064884)) (node (node (lf 990878240020267148) (lf 819754096684089396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906480269) (lf 137999044263944) (lf 15906480269) (lf 15906480269)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619)) (lf 954875280248963148)) (node (node (lf 58827831877675) (lf 1008906378532044854) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769369) (lf 1103469879971020826) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375437) (lf 8781505956480817807402) (lf 3375437) (lf 3375437)) (lf 810731500642664472)))) (node (node (node (node (lf 1106053) (lf 7822284261949826400280) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 1080963973643829302) (lf 4228243495) (lf 4228243495)) (node (lf 9224371956933029675162) (lf 1103490771094913056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440993) (lf 972888577166475338) (lf 3440993) (lf 3440993))) (node (node (lf 81605370723245044590002182) (lf 7822284264148849655836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483357) (lf 131949851967546) (lf 483357) (lf 483357)) (node (lf 131407143526599) (lf 1130534362850115672) (lf 131407143526599) (lf 131407143526599)) (lf 1008892087498440732)) (node (node (lf 18143619751945) (lf 1116987273641410604) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027628456416746422278) (lf 8855473095452583051340) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056419) (lf 1071965570347876360) (lf 2056419) (lf 2056419)) (lf 9328721978)) (node (node (lf 12819095703) (lf 864790092957876276) (lf 12819095703) (lf 12819095703)) (node (lf 1794259) (lf 1130485979237498892) (lf 1794259) (lf 1794259)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303)) (lf 1035951066443415563))) (node (node (node (lf 1089541) (lf 954846691000483864) (lf 1089541) (lf 1089541)) (node (lf 16174817453) (lf 105557948629050) (lf 16174817453) (lf 16174817453)) (node (lf 69825498701915) (lf 138001460477990) (lf 69825498701915) (lf 69825498701915)) (lf 3359091)) (node (node (lf 14161191059) (lf 7822338307344378200092) (lf 14161191059) (lf 14161191059)) (node (lf 96114251522628260181950494) (lf 8412670166292385923136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66528037642313) (lf 855765297221763080) (lf 66528037642313) (lf 66528037642313)) (lf 94562832187403)) (node (node (lf 85231410240267290920763402) (lf 1035922479140896812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101532535098123534404) (lf 119855224012890) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8523800631) (lf 693631310979350540) (lf 8523800631) (lf 8523800631)) (lf 9060728890)) (node (node (lf 106113677893785) (lf 8265096207105371308084) (lf 106113677893785) (lf 106113677893785)) (node (lf 119311307415701) (lf 1130491477332590612) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845)) (lf 126452897923174))) (node (node (node (lf 319495) (lf 7084324429206577840156) (lf 319495) (lf 319495)) (node (lf 1387137825643986964) (lf 7114129466) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305049) (lf 1130525563669954602) (lf 15101305049) (lf 15101305049)) (lf 126452897726475)) (node (node (lf 117108525703317) (lf 9150611967044938924060) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033746499) (lf 1035933474525855808) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 882793492458504200) (lf 69826572574827) (lf 69826572574827)) (lf 98965375107124)) (node (node (lf 15944730714125) (lf 1035922479409578028) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495237412451287052) (lf 9150666050922397696102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007277) (lf 909804097522712588) (lf 2007277) (lf 2007277)) (lf 116557292929096)) (node (node (lf 15235113123) (lf 8855473082258443518004) (lf 15235113123) (lf 15235113123)) (node (lf 1108004269683425430) (lf 1130507970141470742) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244351) (lf 891800694129475616) (lf 3244351) (lf 3244351)) (lf 702645113209454616))) (node (node (node (lf 1400971) (lf 7084369465202851627036) (lf 1400971) (lf 1400971)) (node (lf 12953493657) (lf 119855223881786) (lf 12953493657) (lf 12953493657)) (node (lf 55531981545509) (lf 134703328591940) (lf 55531981545509) (lf 55531981545509)) (lf 1026904286984699928)) (node (node (lf 10256632912558071889926) (lf 8855247897879028072492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 117111747289283) (lf 1026943867054456904) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974511) (lf 891806189405683720) (lf 1974511) (lf 1974511)) (lf 1116991672695062580)) (node (node (lf 2214846487) (lf 954862082686664756) (lf 2214846487) (lf 2214846487)) (node (lf 6375989323) (lf 16844619784) (lf 6375989323) (lf 6375989323)) (node (lf 3449251) (lf 6272613642368306118676) (lf 3449251) (lf 3449251)) (lf 1117004867103031372)) (node (node (lf 90068884532267569981440010) (lf 1080963973643714614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564368537) (lf 1130496975293464602) (lf 14564368537) (lf 14564368537)) (node (lf 3490125) (lf 7969876249829001691198) (lf 3490125) (lf 3490125)) (lf 810731502924365848)))) (node (node (node (node (lf 1597573) (lf 864774699795087384) (lf 1597573) (lf 1597573)) (node (lf 1564847) (lf 981884782781349942) (lf 1564847) (lf 1564847)) (node (lf 15101305051) (lf 1130522264463933472) (lf 15101305051) (lf 15101305051)) (lf 3391845)) (node (node (lf 1433735) (lf 8855301932278463594524) (lf 1433735) (lf 1433735)) (node (lf 434221) (lf 1008911876090298432) (lf 434221) (lf 434221)) (node (lf 135255434215622) (lf 134706147213416) (lf 135255434215622) (lf 135255434215622)) (lf 1035913685262712860)) (node (node (lf 88520954929301) (lf 7822284272944942678060) (lf 88520954929301) (lf 88520954929301)) (node (lf 15503777987) (lf 8855464092651374805076) (lf 15503777987) (lf 15503777987)) (node (lf 1859763) (lf 122052770775048) (lf 1859763) (lf 1859763)) (lf 119855827861562)) (node (node (lf 1318945) (lf 1026919677798449204) (lf 1318945) (lf 1318945)) (node (lf 1744981) (lf 1130491476795719692) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 720658410730946582) (lf 3195157) (lf 3195157)) (lf 1035953265466703883))) (node (node (node (lf 4630585349) (lf 9150593950447406153752) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 1026926274868150330) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 138001997414438) (lf 15101321435) (lf 15101321435)) (lf 3408249)) (node (node (lf 29139004497941) (lf 8855355975473992138780) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565935485086) (lf 954868682575216704) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630363545429098538) (lf 972858889278226440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008900883859898412)) (node (node (lf 87421711769747) (lf 94566456295468) (lf 87421711769747) (lf 87421711769747)) (node (lf 58829979623499) (lf 1035953265735155812) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943)) (lf 105562444988480)) (node (node (lf 864779649745649816) (lf 9150539922645040398388) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9002984002601856041108) (lf 1103489670777962516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 7305793443383040573466) (lf 3277089) (lf 3277089)) (lf 136348771008632))) (node (node (node (lf 40133852274697) (lf 810733698726395932) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307581975) (lf 954875276826345530) (lf 34638307581975) (lf 34638307581975)) (node (lf 1013431976714764448) (lf 1130512370872401982) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 810731505138958360)) (node (node (lf 117108525670533) (lf 1035913684658733084) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 1116998269160849472) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574767) (lf 87967909806088) (lf 69826572574767) (lf 69826572574767)) (lf 98960878764043)) (node (node (lf 88521223397517) (lf 1116987273641803820) (lf 88521223397517) (lf 88521223397517)) (node (lf 15906480331) (lf 136347898544234) (lf 15906480331) (lf 15906480331)) (node (lf 69826438225983) (lf 6272568606372032331796) (lf 69826438225983) (lf 69826438225983)) (lf 123154631229512)) (node (node (lf 10773348923200854310916) (lf 1116991671688314932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53332287332425) (lf 1130512368188047382) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178821) (lf 999907975236206628) (lf 3178821) (lf 3178821)) (lf 774702703623634968))) (node (node (node (lf 80999653353768227677749252) (lf 819740902544556060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581209) (lf 125351439925306) (lf 1581209) (lf 1581209)) (node (lf 1603336999258325028) (lf 1103500669249847366) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1116976279532273688)) (node (node (lf 10671562903) (lf 7084369473998944649260) (lf 10671562903) (lf 10671562903)) (node (lf 117111747289221) (lf 125351439925320) (lf 117111747289221) (lf 117111747289221)) (node (lf 811091) (lf 891817184522125320) (lf 811091) (lf 811091)) (lf 100064886734902)) (node (node (lf 4228112411) (lf 1035926877187293236) (lf 4228112411) (lf 4228112411)) (node (lf 7449862223) (lf 138001460477960) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761)) (lf 1035944469373550603)) (node (node (lf 95668988559498) (lf 7822284278442500816950) (lf 95668988559498) (lf 95668988559498)) (node (lf 136904298930389) (lf 1130512368456482842) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473749) (lf 972881980096708670) (lf 3473749) (lf 3473749)) (lf 819738698957897752))))) (node (node (node (node (node (lf 286725) (lf 864774695634288664) (lf 286725) (lf 286725)) (node (lf 15906218155) (lf 8855301946572114755638) (lf 15906218155) (lf 15906218155)) (node (lf 52232909905995) (lf 1130534358689366042) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473755) (lf 8191327254005001420868) (lf 3473755) (lf 3473755))) (node (node (lf 774704907278172292) (lf 1008892084880883740) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228341803) (lf 1080990361923141690) (lf 4228341803) (lf 4228341803)) (node (lf 134156258156740) (lf 1130534361642156102) (lf 134156258156740) (lf 134156258156740)) (lf 819740903148535836)) (node (node (lf 1253401) (lf 94562832302124) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 1117019159478976584) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007267) (lf 999906875724562440) (lf 2007267) (lf 2007267)) (lf 1035927979182309430)) (node (node (lf 10805829787) (lf 864790089333997620) (lf 10805829787) (lf 10805829787)) (node (lf 16107962572) (lf 134704670638088) (lf 16107962572) (lf 16107962572)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765)) (lf 1035947770391609434))) (node (node (node (lf 1204363) (lf 83569997840408) (lf 1204363) (lf 1204363)) (node (lf 1433773) (lf 1035927976967716918) (lf 1433773) (lf 1433773)) (node (lf 15101305037) (lf 16844636196) (lf 15101305037) (lf 15101305037)) (lf 3457387)) (node (node (lf 2214731785) (lf 981870486714122268) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 1116998268757803072) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498697) (lf 76968364179464) (lf 57731273498697) (lf 57731273498697)) (lf 1116978478823964700)) (node (node (lf 14563942553) (lf 8855301941074556616748) (lf 14563942553) (lf 14563942553)) (node (lf 57730333745223) (lf 1080980466318524500) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253)) (lf 126450682773515)) (node (node (lf 87045020344130017658339344) (lf 98964502806580) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531272257522515988) (lf 1130512367516958732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 882787997316579350) (lf 3277079) (lf 3277079)) (lf 126450951569419))) (node (node (node (lf 4630683653) (lf 8855473066865280729112) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 105561572507706) (lf 12148170899) (lf 12148170899)) (node (lf 193520556818520) (lf 134706147213350) (lf 193520556818520) (lf 193520556818520)) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 954848891365916700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 1008911876761583680) (lf 1581247) (lf 1581247)) (node (lf 16175177901) (lf 972859988789870600) (lf 16175177901) (lf 16175177901)) (lf 1080958477897957420)) (node (node (lf 981871590655615114) (lf 8265096202707324796972) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 981896882577490058) (lf 1117018059967381604) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161176) (lf 7453205258689818394636) (lf 206716307161176) (lf 206716307161176)) (lf 1035933476740448320)) (node (node (lf 1335331) (lf 9150593965840568942644) (lf 1335331) (lf 1335331)) (node (lf 16577716441) (lf 137998642249748) (lf 16577716441) (lf 16577716441)) (node (lf 3227943) (lf 87967909855264) (lf 3227943) (lf 3227943)) (lf 7084252369413516525592))) (node (node (node (lf 9740205143287027277830) (lf 8264952078723155656732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499317) (lf 1026937269984591930) (lf 1499317) (lf 1499317)) (node (lf 15504023779) (lf 138001460822078) (lf 15504023779) (lf 15504023779)) (lf 83572212432920)) (node (node (lf 7822230220957885309074) (lf 7084360466799689891884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1613893) (lf 1026937269984591944) (lf 1613893) (lf 1613893)) (node (lf 131957436235950) (lf 93461307244552) (lf 131957436235950) (lf 131957436235950)) (lf 981883684142137396)) (node (node (lf 720662262378037388) (lf 7084369478396991160372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15906480325) (lf 137998641561608) (lf 15906480325) (lf 15906480325)) (node (lf 3187075) (lf 693635709025861652) (lf 3187075) (lf 3187075)) (lf 131950724382792)) (node (node (lf 10847144912193109417990) (lf 100060390441014) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 66526426865689) (lf 137998776467478) (lf 66526426865689) (lf 66526426865689)) (node (lf 3342663) (lf 108858631045158) (lf 3342663) (lf 3342663)) (lf 6715425574329711493144)))) (node (node (node (node (lf 548883) (lf 83569997725720) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 954863182198407222) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 1130507970812559392) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342687) (lf 8191327255104513048646) (lf 3342687) (lf 3342687))) (node (node (lf 385041) (lf 1116978477548388380) (lf 385041) (lf 385041)) (node (lf 532539) (lf 136347495776314) (lf 532539) (lf 532539)) (node (lf 57731273252903) (lf 1130534361910591562) (lf 57731273252903) (lf 57731273252903)) (lf 85771235688476)) (node (node (lf 18143619768329) (lf 1035922479140782124) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 131949851967560) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 972886377069330440) (lf 2023651) (lf 2023651)) (lf 105557411708939)) (node (node (lf 10671579287) (lf 864790091615698996) (lf 10671579287) (lf 10671579287)) (node (lf 5704933395) (lf 16845176840) (lf 5704933395) (lf 5704933395)) (node (lf 3293453) (lf 891794097059708948) (lf 3293453) (lf 3293453)) (lf 119856096591962))) (node (node (node (lf 1597587) (lf 7822338305145354944536) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 100064014712886) (lf 1974447) (lf 1974447)) (node (lf 14832738461) (lf 16845176868) (lf 14832738461) (lf 14832738461)) (lf 3441009)) (node (node (lf 1812127763) (lf 1080949679992668188) (lf 1812127763) (lf 1812127763)) (node (lf 96111964126363120197550110) (lf 8855355995265201438784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66528037642341) (lf 693635708220506120) (lf 66528037642341) (lf 66528037642341)) (lf 94561892663307)) (node (node (lf 50029725442067) (lf 954857684640268332) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933166948361) (lf 1035947768177016922) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495)) (lf 131950724382778)) (node (node (lf 106113677910173) (lf 918833287144243252) (lf 106113677910173) (lf 106113677910173)) (node (lf 117112149942421) (lf 134699570495500) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 999881587628425238) (lf 3195163) (lf 3195163)) (lf 1117019160485757030))) (node (node (node (lf 1105927) (lf 1116976278928293912) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 123151745351738) (lf 1482805) (lf 1482805)) (node (lf 15101321433) (lf 1130512369530224682) (lf 15101321433) (lf 15101321433)) (lf 3383707)) (node (node (lf 117108525670547) (lf 8486529180390187106332) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 1026926275271098432) (lf 1597507) (lf 1597507)) (node (lf 1080994217999302828) (lf 84664945688584) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 819754097288069172)) (node (node (lf 18143888236565) (lf 8486529189186280128556) (lf 18143888236565) (lf 18143888236565)) (node (lf 1679437) (lf 1080990361923174502) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 7305793435686459179020) (lf 2056411) (lf 2056411)) (lf 105562445430848)) (node (node (lf 3422871587) (lf 9150611980239078457396) (lf 3422871587) (lf 3422871587)) (node (lf 1108007568621060294) (lf 134700241043478) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3244331) (lf 8191237162221244547104) (lf 3244331) (lf 3244331)) (lf 8412417942723020161048))) (node (node (node (lf 614411) (lf 9150395794262824747036) (lf 614411) (lf 614411)) (node (lf 1499289) (lf 116556688949306) (lf 1499289) (lf 1499289)) (node (lf 15504007331) (lf 1103500669115629636) (lf 15504007331) (lf 15504007331)) (lf 981868290710913048)) (node (node (lf 1237015) (lf 8412526040109193527340) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 1117009263874179144) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317723713640) (lf 118753161691144) (lf 202317723713640) (lf 202317723713640)) (lf 98965375500340)) (node (node (lf 990879889489035404) (lf 864790088797077556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 121509793800333) (lf 134700912082952) (lf 121509793800333) (lf 121509793800333)) (node (lf 3260675) (lf 7453178241490100633620) (lf 3260675) (lf 3260675)) (lf 1026932874287022156)) (node (node (lf 90067113590792198824411146) (lf 1026920777309962294) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426767385) (lf 1130491477735243802) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391821) (lf 7453367404769078444074) (lf 3391821) (lf 3391821)) (lf 7822230218754297856024)))) (node (node (node (node (lf 1138821) (lf 8265006119719660945432) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 100064014434358) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029609626) (lf 1130512368859136032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490145) (lf 999917871512141912) (lf 3490145) (lf 3490145))) (node (node (lf 1302667) (lf 8265006121918684200988) (lf 1302667) (lf 1302667)) (node (lf 532533) (lf 136347898544186) (lf 532533) (lf 532533)) (node (lf 135805726941383) (lf 134705073422430) (lf 135805726941383) (lf 135805726941383)) (lf 1008892087766876188)) (node (node (lf 48930482233365) (lf 94566456180780) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217785703672605851654) (lf 1035940072937799756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 972888576092618760) (lf 2056403) (lf 2056403)) (lf 112155286781963)) (node (node (lf 14966579351) (lf 918833285130944564) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 1103466580496564236) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 7305631311597431685142) (lf 3260687) (lf 3260687)) (lf 1117015861950873696))) (node (node (node (lf 872488965) (lf 8855392002071987912728) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 954868679756480570) (lf 1974465) (lf 1974465)) (node (lf 69825364451407) (lf 134703328296998) (lf 69825364451407) (lf 69825364451407)) (lf 3391859)) (node (node (lf 10403111059) (lf 8043699236229295472668) (lf 10403111059) (lf 10403111059)) (node (lf 864796144030826654) (lf 954868681233039424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076801067) (lf 882786895388639240) (lf 61030076801067) (lf 61030076801067)) (lf 94567328710700)) (node (node (lf 85232590831888008332066826) (lf 94565114118188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12101532535098123517960) (lf 1080983765792981082) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791)) (lf 8456192011)) (node (node (lf 123705863938201) (lf 8412670159695316156468) (lf 123705863938201) (lf 123705863938201)) (node (lf 121510330671253) (lf 137998641709076) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785)) (lf 126452293746699))) (node (node (node (lf 581639) (lf 774704902646890524) (lf 581639) (lf 581639)) (node (lf 12148170901) (lf 131948912115770) (lf 12148170901) (lf 12148170901)) (node (lf 123709890961569) (lf 134701583761450) (lf 123709890961569) (lf 123709890961569)) (lf 702645113813434392)) (node (node (lf 117108257235077) (lf 1035913683316555804) (lf 117108257235077) (lf 117108257235077)) (node (lf 13356277955) (lf 1080969471202246720) (lf 13356277955) (lf 13356277955)) (node (lf 62129856929871) (lf 891800691847462920) (lf 62129856929871) (lf 62129856929871)) (lf 864790088797028363)) (node (node (lf 18143888187405) (lf 8855473077860397006892) (lf 18143888187405) (lf 18143888187405)) (node (lf 182524098199564) (lf 1117019159881777254) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007261) (lf 972854492306014220) (lf 2007261) (lf 2007261)) (lf 116557561364552)) (node (node (lf 124256760709283) (lf 9150620987438333214772) (lf 124256760709283) (lf 124256760709283)) (node (lf 1108007568620961942) (lf 1103489670912180246) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277119) (lf 909815092638990368) (lf 3277119) (lf 3277119)) (lf 6641602569237720039448))) (node (node (node (lf 1663115) (lf 819740898920677404) (lf 1663115) (lf 1663115)) (node (lf 16711688373) (lf 1026943867054456890) (lf 16711688373) (lf 16711688373)) (node (lf 57731139018789) (lf 1103512763743715396) (lf 57731139018789) (lf 57731139018789)) (lf 1035911486239457304)) (node (node (lf 10256632915856673923078) (lf 9150395803058917769260) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840311491) (lf 1080987063388209224) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974509) (lf 93465468026888) (lf 1974509) (lf 1974509)) (lf 1116991671687872523)) (node (node (lf 4228128799) (lf 981883680853540916) (lf 4228128799) (lf 4228128799)) (node (lf 7449731147) (lf 16441982984) (lf 7449731147) (lf 7449731147)) (node (lf 3482023) (lf 7010483405318030360596) (lf 3482023) (lf 3482023)) (lf 1008922873824018516)) (node (node (lf 783720904639398026) (lf 1116992771199549494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16711950553) (lf 1130507970409906202) (lf 16711950553) (lf 16711950553)) (node (lf 3375445) (lf 882809987549134910) (lf 3375445) (lf 3375445)) (lf 8855247886883911794712)))) (node (node (node (node (lf 1138823) (lf 954846689523990552) (lf 1138823) (lf 1138823)) (node (lf 1958063) (lf 1008906380545622070) (lf 1958063) (lf 1958063)) (node (lf 14832853205) (lf 1130525562998865952) (lf 14832853205) (lf 14832853205)) (lf 3457381)) (node (node (lf 1433759) (lf 9150449837458353291292) (lf 1433759) (lf 1433759)) (node (lf 434205) (lf 1026926274868215872) (lf 434205) (lf 434205)) (node (lf 135255904018630) (lf 138004682096744) (lf 135255904018630) (lf 135255904018630)) (lf 1035913683047514123)) (node (node (lf 10268893333) (lf 8043645201829859950636) (lf 10268893333) (lf 10268893333)) (node (lf 126457193447558) (lf 9150611997831264501844) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 130849266532360) (lf 1728691) (lf 1728691)) (lf 119856096297018)) (node (node (lf 35736342732825) (lf 1035926877187407924) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933972369429) (lf 137998104838156) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227925) (lf 891795194289373206) (lf 3227925) (lf 3227925)) (lf 1080989264223535204))) (node (node (node (lf 1409392645) (lf 1008889887871205400) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 1035933474257109050) (lf 3959873587) (lf 3959873587)) (node (lf 15101321375) (lf 138002265882662) (lf 15101321375) (lf 15101321375)) (lf 3424633)) (node (node (lf 46731190542357) (lf 918820094346887196) (lf 46731190542357) (lf 46731190542357)) (node (lf 864796144030826654) (lf 8412697187890150195264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545428901930) (lf 999880487445102600) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026915282369413164)) (node (node (lf 120407194837147) (lf 8412634126500250615852) (lf 120407194837147) (lf 120407194837147)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023607) (lf 7969687071156861091852) (lf 2023607) (lf 2023607)) (lf 954868683447631936)) (node (node (lf 1008894837821505688) (lf 954862085505450036) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9003002017000365523092) (lf 1103490770289606676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178789) (lf 891800691847495712) (lf 3178789) (lf 3178789)) (lf 6346382606463792283672))) (node (node (node (lf 9739988966106397196292) (lf 7084360458003596869660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388631) (lf 112157300195386) (lf 12282388631) (lf 12282388631)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (lf 83572212318232)) (node (node (lf 117110136348821) (lf 85770363551772) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624729795) (lf 112157300195400) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 2550431752) (lf 69826438324327) (lf 69826438324327)) (lf 98965375221812)) (node (node (lf 86322065875085) (lf 94566456573996) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 1117024657439916144) (lf 13758980237) (lf 13758980237)) (node (lf 1720444884563640414) (lf 7010438369321756573716) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 125353386082376)) (node (node (lf 30239724199971) (lf 98964503085108) (lf 30239724199971) (lf 30239724199971)) (node (lf 66526963769429) (lf 1130514567211335702) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162439) (lf 118754235842596) (lf 3162439) (lf 3162439)) (lf 7822194189957278826520))) (node (node (node (lf 81000833945388945089052676) (lf 864776894657544220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2040001) (lf 1080989262411497530) (lf 2040001) (lf 2040001)) (node (lf 1603338648727093284) (lf 1130522267014070342) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 83571944439832)) (node (node (lf 12282175639) (lf 819749695013699628) (lf 12282175639) (lf 12282175639)) (node (lf 125907840311429) (lf 1080989262411497544) (lf 125907840311429) (lf 125907840311429)) (node (lf 811059) (lf 972881979022753800) (lf 811059) (lf 811059)) (lf 864791193341919286)) (node (node (lf 6375596059) (lf 98963160514612) (lf 6375596059) (lf 6375596059)) (node (lf 16175079629) (lf 134703328296968) (lf 16175079629) (lf 16175079629)) (node (lf 3211529) (lf 8191075026037589147668) (lf 3211529) (lf 3211529)) (lf 1117009264881107028)) (node (node (lf 1417261) (lf 8043645207327418089526) (lf 1417261) (lf 1417261)) (node (lf 123709622493337) (lf 1130514567479771162) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490133) (lf 1071961172301643838) (lf 3490133) (lf 3490133)) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 548869) (lf 83567716024344) (lf 548869) (lf 548869)) (node (lf 15906218125) (lf 9150449851752004452406) (lf 15906218125) (lf 15906218125)) (node (lf 52232909840411) (lf 134700912132128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139))) (node (node (lf 918820095354028164) (lf 1026906483658801180) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959775259) (lf 1117019159478976570) (lf 3959775259) (lf 3959775259)) (node (lf 1892455) (lf 1130522267282505802) (lf 1892455) (lf 1892455)) (lf 85765799510027)) (node (node (lf 18143619768341) (lf 954857684640153644) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276495052932) (lf 131948912394312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007251) (lf 107759119400968) (lf 2007251) (lf 2007251)) (lf 1116992772206690358)) (node (node (lf 10805829783) (lf 7822284277342989189172) (lf 10805829783) (lf 10805829783)) (node (lf 1966304) (lf 138003205521416) (lf 1966304) (lf 1966304)) (node (lf 3195149) (lf 882786897804951572) (lf 3195149) (lf 3195149)) (lf 119856096428122))) (node (node (node (lf 1335435) (lf 1080947480969412632) (lf 1335435) (lf 1335435)) (node (lf 12953444525) (lf 8855473083357955145782) (lf 12953444525) (lf 12953444525)) (node (lf 15101304989) (lf 138001460477988) (lf 15101304989) (lf 15101304989)) (lf 3506539)) (node (node (lf 1204243) (lf 1008892084880998428) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 105561572573248) (lf 35738356211759) (lf 35738356211759)) (node (lf 66528037642343) (lf 891789696731021320) (lf 66528037642343) (lf 66528037642343)) (lf 810742494416699403)) (node (node (lf 972865490711134356) (lf 9150449846254446313516) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933166964745) (lf 116556689129556) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221)) (lf 126453166161978)) (node (node (lf 87046200935750735069642768) (lf 7822338320538517733428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12544182333624451366932) (lf 1103492968776024076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 8191246163922941165590) (lf 3293463) (lf 3293463)) (lf 126453166194790))) (node (node (node (lf 10000375941) (lf 1080947480969691160) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 112155286896698) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457315872) (lf 138004682096678) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3219847)) (node (node (lf 86321931657363) (lf 8412697168098940895260) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953575585) (lf 9150593972437638709312) (lf 12953575585) (lf 12953575585)) (node (lf 15906676941) (lf 999881586956746760) (lf 15906676941) (lf 15906676941)) (lf 1116987274648551468)) (node (node (lf 981870491076804746) (lf 9150539918246993887276) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 112163810721930) (lf 125352782151780) (lf 112163810721930) (lf 112163810721930)) (node (lf 206716307046488) (lf 7969714092754625363980) (lf 206716307046488) (lf 206716307046488)) (lf 105562445267008)) (node (node (lf 2617548835) (lf 8486529193584326639668) (lf 2617548835) (lf 2617548835)) (node (lf 14967054487) (lf 1130534358286712852) (lf 14967054487) (lf 14967054487)) (node (lf 3260711) (lf 7231979448788838760480) (lf 3260711) (lf 3260711)) (lf 702645109585575960))) (node (node (node (lf 106507) (lf 8412526031313100505116) (lf 106507) (lf 106507)) (node (lf 1581239) (lf 116555346772026) (lf 1581239) (lf 1581239)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (lf 918817895927611416)) (node (node (lf 7822230218758660702340) (lf 810742495758942252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 42336097181763) (lf 1035944469373550664) (lf 42336097181763) (lf 42336097181763)) (node (lf 16108085422) (lf 104457765699592) (lf 16108085422) (lf 16108085422)) (lf 1008905281637974068)) (node (node (lf 990879889489084564) (lf 819754093060210740) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13758931085) (lf 134700240912392) (lf 13758931085) (lf 13758931085)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139)) (lf 136348502523976)) (node (node (lf 88859811120685952352403462) (lf 954863182198292534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526963769417) (lf 1103512760656707606) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457353) (lf 118754235842598) (lf 3457353) (lf 3457353)) (lf 810731499703140376)))) (node (node (node (node (lf 548899) (lf 83571339903000) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 1026920777310076982) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 1103489671583268896) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375457) (lf 972886378143219782) (lf 3375457) (lf 3375457))) (node (node (lf 385035) (lf 85770363158556) (lf 385035) (lf 385035)) (node (lf 483381) (lf 8456585274) (lf 483381) (lf 483381)) (node (lf 61029808136231) (lf 1130525566756962392) (lf 61029808136231) (lf 61029808136231)) (lf 954848891969896476)) (node (node (lf 48930482233367) (lf 94565114003500) (lf 48930482233367) (lf 48930482233367)) (node (lf 56629748359235) (lf 9150539935839179931724) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023635) (lf 999907975236206600) (lf 2023635) (lf 2023635)) (lf 105562444922938)) (node (node (lf 12819095707) (lf 8855301945472603127860) (lf 12819095707) (lf 12819095707)) (node (lf 1745107) (lf 134706147213320) (lf 1745107) (lf 1745107)) (node (lf 3162383) (lf 972858890352525332) (lf 3162383) (lf 3162383)) (lf 1026943869403299936))) (node (node (node (lf 1597603) (lf 8265096191712208519192) (lf 1597603) (lf 1597603)) (node (lf 1581229) (lf 1080963974583681078) (lf 1581229) (lf 1581229)) (node (lf 1826911) (lf 138004682096676) (lf 1826911) (lf 1826911)) (lf 3457393)) (node (node (lf 10134659219) (lf 1116978477548503068) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608856825886) (lf 918839885556187200) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 62129454227529) (lf 720657306387382280) (lf 62129454227529) (lf 62129454227529)) (lf 94567328596012)) (node (node (lf 50031738724379) (lf 1008900880974020652) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259970569) (lf 8855473103149164445786) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 5682272791614206427148) (lf 8121147447) (lf 8121147447)) (lf 136347495383051)) (node (node (lf 123705863954589) (lf 8855355988668131672116) (lf 123705863954589) (lf 123705863954589)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244315) (lf 720660605325017114) (lf 3244315) (lf 3244315)) (lf 1117019159478976523))) (node (node (node (lf 73735) (lf 6641602571436743295004) (lf 73735) (lf 73735)) (node (lf 3557187621) (lf 125351037042746) (lf 3557187621) (lf 3557187621)) (node (lf 123710025179297) (lf 1130514568553513002) (lf 123710025179297) (lf 123710025179297)) (lf 3506559)) (node (node (lf 117110136283283) (lf 1026906484061798428) (lf 117110136283283) (lf 117110136283283)) (node (lf 4765294659) (lf 8855464081656258527296) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 891797393312530440) (lf 1957999) (lf 1957999)) (lf 819754091852234763)) (node (node (lf 18143888236557) (lf 1026915280154820652) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336231399437) (lf 1117019159479009382) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 882782499758440460) (lf 2056429) (lf 2056429)) (lf 112159246352456)) (node (node (lf 6644097059) (lf 1026919679543509044) (lf 6644097059) (lf 6644097059)) (node (lf 999917878626533526) (lf 137998775926806) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3391797) (lf 882793494874718240) (lf 3391797) (lf 3391797)) (lf 702645111867277336))) (node (node (node (lf 1155211) (lf 810733703289798684) (lf 1155211) (lf 1155211)) (node (lf 2039991) (lf 1035947767908483130) (lf 2039991) (lf 2039991)) (node (lf 1035953273856082082) (lf 1130522266879852612) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008889888475185176)) (node (node (lf 84022336846697872777953286) (lf 8486313016404165951532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042086981) (lf 116556688949320) (lf 55531042086981) (lf 55531042086981)) (node (lf 24696987752) (lf 6979633160) (lf 24696987752) (lf 24696987752)) (lf 1080962874132037643)) (node (node (lf 1302559) (lf 98960878813236) (lf 1302559) (lf 1302559)) (node (lf 8707854107422429315212) (lf 137999446966280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293443) (lf 7969687075554907602964) (lf 3293443) (lf 3293443)) (lf 1026932874555457612)) (node (node (lf 90068884478223274941366282) (lf 1035927976698921014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101272277) (lf 137999044345882) (lf 15101272277) (lf 15101272277)) (node (lf 3440973) (lf 972870984980430890) (lf 3440973) (lf 3440973)) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204357) (lf 8412580072309605793816) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 954863185017077814) (lf 7449600047) (lf 7449600047)) (node (lf 9224362949183415074970) (lf 1103492970118201376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3514795)) (node (node (lf 1433739) (lf 8412580074508629049372) (lf 1433739) (lf 1433739)) (node (lf 532525) (lf 954868679756546112) (lf 532525) (lf 532525)) (node (lf 135255904018658) (lf 138003608305758) (lf 135255904018658) (lf 135255904018658)) (lf 1026906486007955484)) (node (node (lf 48929945329673) (lf 864785691287486508) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106405347334) (lf 1080976069211586636) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056371) (lf 999917870841004040) (lf 2056371) (lf 2056371)) (lf 112159514787898)) (node (node (lf 14966841503) (lf 954862082686779444) (lf 14966841503) (lf 14966841503)) (node (lf 1728659) (lf 1130488178260787212) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 7969714098252183502870) (lf 3293455) (lf 3293455)) (lf 123154363039840))) (node (node (node (lf 1409359877) (lf 9150539907251877609496) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660588) (lf 981890277923356730) (lf 131954281660588) (lf 131954281660588)) (node (lf 12913153249393756454942) (lf 138001863180326) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 8412634117704157593628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935550638) (lf 8855392024062220468288) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076604459) (lf 891794094777597960) (lf 61030076604459) (lf 61030076604459)) (lf 954857688331354156)) (node (node (lf 85232590957989897477251082) (lf 1080958476085690412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 7010456379322219577356) (lf 2040055) (lf 2040055)) (lf 9329164346)) (node (node (lf 123708011454621) (lf 954862084163272756) (lf 123708011454621) (lf 123708011454621)) (node (lf 9003002018649834406084) (lf 1130496974890811412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211553) (lf 7453205266386399789082) (lf 3211553) (lf 3211553)) (lf 136348770959466))) (node (node (node (lf 1237127) (lf 7527046286976412385308) (lf 1237127) (lf 1237127)) (node (lf 134152566751380) (lf 136347495497786) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101304993) (lf 1130534359763107882) (lf 15101304993) (lf 15101304993)) (lf 702645114081869848)) (node (node (lf 117110136316053) (lf 8855473069064303984668) (lf 117110136316053) (lf 117110136316053)) (node (lf 13624713411) (lf 105561572851776) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929839) (lf 972865486348091400) (lf 62129856929839) (lf 62129856929839)) (lf 864790093830291508)) (node (node (lf 10477894764999764770828) (lf 1035922480751755308) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1495237412451287052) (lf 1117024657037197418) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941725) (lf 999876090070286348) (lf 1941725) (lf 1941725)) (lf 119856096297032)) (node (node (lf 55528894341157) (lf 1035926878798266420) (lf 55528894341157) (lf 55528894341157)) (node (lf 1108007568218308758) (lf 1130511268676403222) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3350935) (lf 999887085186564128) (lf 3350935) (lf 3350935)) (lf 774702702684110872))) (node (node (node (lf 1155085) (lf 8043600157037493141532) (lf 1155085) (lf 1155085)) (node (lf 1482905) (lf 123152416636986) (lf 1482905) (lf 1482905)) (node (lf 1603338648727339076) (lf 1130534361507938372) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 1035911484024225803)) (node (node (lf 10256632915856606773254) (lf 810742499382820908) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182403) (lf 1117015860944044104) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 1071950177184858120) (lf 974947) (lf 974947)) (lf 1116991672963498036)) (node (node (lf 6375612447) (lf 1008905279020417076) (lf 6375612447) (lf 6375612447)) (node (lf 6375989319) (lf 16844636168) (lf 6375989319) (lf 6375989319)) (node (lf 3514795) (lf 7305631310497920057364) (lf 3514795) (lf 3514795)) (lf 1026937272333533268)) (node (node (lf 95669055742090) (lf 100064014319670) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101272217) (lf 1130511268944838682) (lf 15101272217) (lf 15101272217)) (node (lf 3391829) (lf 891817186803892286) (lf 3391829) (lf 3391829)) (lf 9150395792063801491480)))) (node (node (node (node (lf 1204359) (lf 1008889885857742872) (lf 1204359) (lf 1204359)) (node (lf 12819226795) (lf 8486529194683838267446) (lf 12819226795) (lf 12819226795)) (node (lf 14832853197) (lf 134700912672800) (lf 14832853197) (lf 14832853197)) (lf 3506533)) (node (node (lf 95668115947654) (lf 864776898818342940) (lf 95668115947654) (lf 95668115947654)) (node (lf 368669) (lf 1035933474257174592) (lf 368669) (lf 368669)) (node (lf 1108016365720846534) (lf 666609712007053320) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035913685531148316)) (node (node (lf 10805780631) (lf 8412580083304722071596) (lf 10805780631) (lf 10805780631)) (node (lf 48933166964805) (lf 1035944469642133588) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 5903624713299868942348) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154631229498)) (node (node (lf 53328528777241) (lf 98963160629300) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734814781461) (lf 1130496974353940492) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 7010528442413815775254) (lf 3162391) (lf 3162391)) (lf 1117018060974129252))) (node (node (node (lf 2483134469) (lf 1026904285038542872) (lf 2483134469) (lf 2483134469)) (node (lf 3959840803) (lf 105560230330426) (lf 3959840803) (lf 3959840803)) (node (lf 14967070879) (lf 138003205521446) (lf 14967070879) (lf 14967070879)) (lf 3449251)) (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015575691422) (lf 981890278997311552) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630361895557480490) (lf 81370839941128) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035922479140667403)) (node (node (lf 120407060603027) (lf 8486421102795223040044) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979607107) (lf 9150621013826612281444) (lf 58829979607107) (lf 58829979607107)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929)) (lf 1026926277485690944)) (node (node (lf 1008911880453079196) (lf 981883681927544884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9003002018649834291348) (lf 1130514567077117972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227941) (lf 87967909838880) (lf 3227941) (lf 3227941)) (lf 6641530511643681980440))) (node (node (node (lf 79791760533807327459983364) (lf 810733699665920028) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819292311) (lf 1080976068271767610) (lf 12819292311) (lf 12819292311)) (node (lf 7181475939) (lf 1130522266477199422) (lf 7181475939) (lf 7181475939)) (lf 864774700399067160)) (node (node (lf 117110136283269) (lf 9150666010240467468316) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161600707) (lf 1080976068271767624) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324303) (lf 107756703219720) (lf 69826438324303) (lf 69826438324303)) (lf 918833289358835764)) (node (node (lf 121506572230797) (lf 9150666019036560490540) (lf 121506572230797) (lf 121506572230797)) (node (lf 130305886871749) (lf 134699569741832) (lf 130305886871749) (lf 130305886871749)) (node (lf 1720444884563640382) (lf 7969669061156398088212) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 125353654517832)) (node (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53332287332377) (lf 1130522263792844822) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211591) (lf 891820483057057830) (lf 3211591) (lf 3211591)) (lf 8264916047727113371672))) (node (node (node (lf 81000834017446539126980612) (lf 85766739279900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688345) (lf 1117018059967332410) (lf 16711688345) (lf 16711688345)) (node (lf 134156258156770) (lf 1130525565549002822) (lf 134156258156770) (lf 134156258156770)) (lf 774704907143184412)) (node (node (lf 12282159251) (lf 819749697295401004) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 1117018059967332424) (lf 125908377182341) (lf 125908377182341)) (node (lf 1666396739890462770) (lf 104460584468488) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 954863185621057590)) (node (node (lf 4228112407) (lf 1080962874132086836) (lf 4228112407) (lf 4228112407)) (node (lf 16107962572) (lf 134703462531080) (lf 16107962572) (lf 16107962572)) (node (lf 3227913) (lf 720657311219318804) (lf 3227913) (lf 3227913)) (lf 1117009265149542484)) (node (node (lf 3020251173) (lf 8265006136212335362102) (lf 3020251173) (lf 3020251173)) (node (lf 136904298930329) (lf 1130525562596212762) (lf 136904298930329) (lf 136904298930329)) (node (lf 3359067) (lf 7969885260326791331908) (lf 3359067) (lf 3359067)) (lf 819738699897421848))))) (node (node (node (node (node (lf 286731) (lf 954846689523875864) (lf 286731) (lf 286731)) (node (lf 129753983303820) (lf 864791192469504054) (lf 129753983303820) (lf 129753983303820)) (node (lf 1558297154224275530) (lf 137999447015456) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277151) (lf 999906876395864132) (lf 3277151) (lf 3277151))) (node (node (lf 918828891447050372) (lf 85769020981276) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576050203) (lf 126452293746746) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 1130525565817438282) (lf 61029942616135) (lf 61029942616135)) (lf 85771235573788)) (node (node (lf 13745439023113) (lf 981879282807029804) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 136347495776328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007219) (lf 1071964470836232200) (lf 2007219) (lf 2007219)) (lf 100064014286859)) (node (node (lf 12819112095) (lf 8043645206227906461748) (lf 12819112095) (lf 12819112095)) (node (lf 1728595) (lf 138003608223752) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 7969885233938512265236) (lf 3244301) (lf 3244301)) (lf 1117012563684425818))) (node (node (node (lf 1597579) (lf 1116976278525247512) (lf 1597579) (lf 1597579)) (node (lf 16174669997) (lf 1035927978309894198) (lf 16174669997) (lf 16174669997)) (node (lf 14832804045) (lf 138001997414436) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 1543675923) (lf 1026906483658915868) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 7822338327135587500096) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129454243913) (lf 972854491231649800) (lf 62129454243913) (lf 62129454243913)) (lf 810742500255236140)) (node (node (lf 1269787) (lf 864785694911365164) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 9150666041026793046100) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543)) (lf 9060565050)) (node (node (lf 87046201075363972919787536) (lf 8043699249423435006004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1531270608053633044) (lf 1130514566540247052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 891795196571336726) (lf 3326231) (lf 3326231)) (lf 1080990361923141643))) (node (node (node (lf 13221601413) (lf 1116976278525526040) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 116553870278714) (lf 12282388627) (lf 12282388627)) (node (lf 193520556769312) (lf 1130507971483648042) (lf 193520556769312) (lf 193520556769312)) (lf 3416479)) (node (node (lf 117108257235091) (lf 981870489130188828) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575585) (lf 1008911878103760960) (lf 12953575585) (lf 12953575585)) (node (lf 15906676909) (lf 82470351585288) (lf 15906676909) (lf 15906676909)) (lf 1116987274916986924)) (node (node (lf 981871590588432522) (lf 8486484153190006341676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 119860459298954) (lf 9150666049822886068324) (lf 119860459298954) (lf 119860459298954)) (node (lf 16712130777) (lf 720652913172807692) (lf 16712130777) (lf 16712130777)) (lf 1080969473014235200)) (node (node (lf 2885984291) (lf 1026919678201331764) (lf 2885984291) (lf 2885984291)) (node (lf 14564253847) (lf 1130488178931875862) (lf 14564253847) (lf 14564253847)) (node (lf 3309863) (lf 7969849211738563002400) (lf 3309863) (lf 3309863)) (lf 7822122132363240767512))) (node (node (node (lf 221195) (lf 810733701947621404) (lf 221195) (lf 221195)) (node (lf 12953510041) (lf 1080980466318344250) (lf 12953510041) (lf 12953510041)) (node (lf 15369789603) (lf 1103490773510832196) (lf 15369789603) (lf 15369789603)) (lf 954846692946640920)) (node (node (lf 7822230220957683957892) (lf 7527082324569524437036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 116555346772040) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040902830) (lf 107756703236104) (lf 16040902830) (lf 16040902830)) (lf 1035926877187244043)) (node (node (lf 990879889489084556) (lf 819754095341912116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832738445) (lf 137998775795720) (lf 14832738445) (lf 14832738445)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907)) (lf 136348770959432)) (node (node (lf 1400875) (lf 981884780365168694) (lf 1400875) (lf 1400875)) (node (lf 53332287234073) (lf 1130534358420930582) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195211) (lf 855777394668585002) (lf 3195211) (lf 3195211)) (lf 7084360455804573614104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774696171208728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 1035927976699035702) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675210) (lf 1130511269347491872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408225) (lf 999907975907491910) (lf 3408225) (lf 3408225))) (node (node (lf 385055) (lf 864776895194464284) (lf 385055) (lf 385055)) (node (lf 483373) (lf 1117024657037197370) (lf 483373) (lf 483373)) (node (lf 65427854647335) (lf 134704670769240) (lf 65427854647335) (lf 65427854647335)) (lf 954848892238331932)) (node (node (lf 48929945346057) (lf 1080958476085575724) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630151028807) (lf 9150611993433217990732) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 108858631045128) (lf 2023603) (lf 2023603)) (lf 9060286522)) (node (node (lf 14966579355) (lf 9150449850652492824628) (lf 14966579355) (lf 14966579355)) (node (lf 14698586323) (lf 138004682096648) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 999880488116797460) (lf 3211535) (lf 3211535)) (lf 1035951068658057312))) (node (node (node (lf 7158066364012550996100) (lf 8412670144302153367576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974445) (lf 1116992771602710582) (lf 1974445) (lf 1974445)) (node (lf 53332690034767) (lf 138000118136870) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 10403094675) (lf 85770363273244) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 8265096213702441074752) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66527500738633) (lf 81366410756104) (lf 66527500738633) (lf 66527500738633)) (lf 864785695783780396)) (node (node (lf 50031738740763) (lf 1026915279751938092) (lf 50031738740763) (lf 50031738740763)) (node (lf 57730333745161) (lf 1035947769519194202) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800679) (lf 7305586270103599759372) (lf 8523800679) (lf 8523800679)) (lf 136348770959418)) (node (node (lf 123705863954585) (lf 918833288486420532) (lf 123705863954585) (lf 123705863954585)) (node (lf 121510599237781) (lf 1130485979774369812) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293467) (lf 6272613645666841002010) (lf 3293467) (lf 3293467)) (lf 1117019160754192486))) (node (node (node (lf 188423) (lf 774704901707366428) (lf 188423) (lf 188423)) (node (lf 3557072917) (lf 126450682888250) (lf 3557072917) (lf 3557072917)) (node (lf 15101321377) (lf 1130522265135022122) (lf 15101321377) (lf 15101321377)) (lf 83571943604235)) (node (node (lf 99516339658901) (lf 8855464061865049227292) (lf 99516339658901) (lf 99516339658901)) (node (lf 5033730115) (lf 1026926276613275712) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 87963480621064) (lf 62129856929895) (lf 62129856929895)) (lf 98959939239947)) (node (node (lf 2214830107) (lf 9150611975841031946284) (lf 2214830107) (lf 2214830107)) (node (lf 182524098199620) (lf 126452293779558) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056413) (lf 891789699013197836) (lf 2056413) (lf 2056413)) (lf 112159514787912)) (node (node (lf 12013887651) (lf 1035926877456089140) (lf 12013887651) (lf 12013887651)) (node (lf 1108007568621060246) (lf 1130496975025029142) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3391803) (lf 7969885240535582031904) (lf 3391803) (lf 3391803)) (lf 9150287705672744402968))) (node (node (node (lf 1269899) (lf 819740897981153308) (lf 1269899) (lf 1269899)) (node (lf 1581237) (lf 119853881704506) (lf 1581237) (lf 1581237)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069)) (lf 1008889888743620632)) (node (node (lf 10256524826167014998022) (lf 810742498040643628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926090784102505085681668) (lf 1080983764853276744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194349) (lf 855777391849848840) (lf 16175194349) (lf 16175194349)) (lf 1080962875944468532)) (node (node (lf 2214846491) (lf 918833285130829876) (lf 2214846491) (lf 2214846491)) (node (lf 5302214727) (lf 16441966600) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 720657306790133780) (lf 3318163) (lf 3318163)) (lf 1035940071326973963)) (node (node (lf 90068884532267570048622602) (lf 100062672142390) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16711885013) (lf 137999044362266) (lf 16711885013) (lf 16711885013)) (node (lf 3457357) (lf 7305793463174249873470) (lf 3457357) (lf 3457357)) (lf 8412526029114077249560)))) (node (node (node (node (lf 1335429) (lf 864774698452910104) (lf 1335429) (lf 1335429)) (node (lf 1433771) (lf 981884781439172662) (lf 1433771) (lf 1433771)) (node (lf 9224371956382669815962) (lf 1130514567882424352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539297)) (node (node (lf 1302663) (lf 864776897476165660) (lf 1302663) (lf 1302663)) (node (lf 532509) (lf 981890277923422272) (lf 532509) (lf 532509)) (node (lf 130857387704518) (lf 1130534363252768862) (lf 130857387704518) (lf 130857387704518)) (lf 1026906486276390940)) (node (node (lf 48930482233353) (lf 7527136367765052981292) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736546106338197510) (lf 9150593983432754987092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859795) (lf 118754235842568) (lf 1859795) (lf 1859795)) (lf 116557561364538)) (node (node (lf 8191210140627843104918) (lf 1008905279020531764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698569875) (lf 1103469879031496716) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773)) (lf 1035953267681312868))) (node (node (node (lf 2483101701) (lf 954846692342661144) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1008911876090232890) (lf 1466419) (lf 1466419)) (node (lf 12913288357382577569822) (lf 134703462531110) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3375481)) (node (node (lf 1220629) (lf 8486421093999130017820) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 9150539929242110165056) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545429098570) (lf 909808493555515400) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981879286095626284)) (node (node (lf 85232590957989897410068490) (lf 1116987273641525292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 50032947060803) (lf 9150666047623862812768) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655)) (lf 105562176553024)) (node (node (lf 123708011454617) (lf 8855392017465150701620) (lf 123708011454617) (lf 123708011454617)) (node (lf 9003002018649834406036) (lf 1130507970007253012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244321) (lf 7969714100451206758426) (lf 3244321) (lf 3244321)) (lf 1117024658312331376))) (node (node (node (lf 1630343) (lf 9150359765465805717532) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 8456306746) (lf 1499191) (lf 1499191)) (node (lf 15101272225) (lf 1130511271360757822) (lf 15101272225) (lf 15101272225)) (lf 810731504870522904)) (node (node (lf 99516339626117) (lf 9150620974244193681436) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161584323) (lf 9150666030031676768320) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574823) (lf 999887084514967560) (lf 69826572574823) (lf 69826572574823)) (lf 98965106786356)) (node (node (lf 88521223397525) (lf 1080958476085968940) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758980293) (lf 131949851967594) (lf 13758980293) (lf 13758980293)) (node (lf 137455329968348) (lf 5682272796012252938260) (lf 137455329968348) (lf 137455329968348)) (lf 123154362794056)) (node (node (lf 10773132750418740527108) (lf 1080962874132480052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777753) (lf 1103490770423824406) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 104460584468516) (lf 3547567) (lf 3547567)) (lf 7084324427007554584600))) (node (node (node (lf 42334217805837) (lf 819740901202378780) (lf 42334217805837) (lf 42334217805837)) (node (lf 2039989) (lf 1035953265466703930) (lf 2039989) (lf 2039989)) (node (lf 1603338648727339044) (lf 1130514570432561222) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 1080947482513244184)) (node (node (lf 10268893331) (lf 819749694074175532) (lf 10268893331) (lf 10268893331)) (node (lf 125908377247941) (lf 1035953265466703944) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 882809985133166600) (lf 974931) (lf 974931)) (lf 98964502642699)) (node (node (lf 2080595991) (lf 1026919677798334516) (lf 2080595991) (lf 2080595991)) (node (lf 7449731143) (lf 138000118136840) (lf 7449731143) (lf 7449731143)) (node (lf 3383707) (lf 7453205263087864905748) (lf 3383707) (lf 3383707)) (lf 1035944471588290644)) (node (node (lf 94569476931722) (lf 864791188845625398) (lf 94569476931722) (lf 94569476931722)) (node (lf 16711884953) (lf 1103490770692259866) (lf 16711884953) (lf 16711884953)) (node (lf 3424597) (lf 909831585313407038) (lf 3424597) (lf 3424597)) (lf 810731504266543128)))) (node (node (node (node (lf 1335431) (lf 1026904284635660312) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 8855464076158700388406) (lf 16040452267) (lf 16040452267)) (node (lf 14832853149) (lf 1103512761327796256) (lf 14832853149) (lf 14832853149)) (lf 3359083)) (node (node (lf 1140957193) (lf 918820090991411228) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 105560230395968) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 693631310173929480) (lf 62129454243941) (lf 62129454243941)) (lf 1080949681804935196)) (node (node (lf 10805780629) (lf 8486367059599694495788) (lf 10805780629) (lf 10805780629)) (node (lf 57729259987013) (lf 8855473099850629562452) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 666609713080860684) (lf 2040053) (lf 2040053)) (lf 125351036928011)) (node (node (lf 53330676293661) (lf 1080962874132201524) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933972254741) (lf 1130507969470382092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 7305793441184017317910) (lf 3211543) (lf 3211543)) (lf 1117018061242564708))) (node (node (node (lf 4630618117) (lf 8855464059666025971736) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 1080969471201902650) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373598) (lf 138003608223782) (lf 123160269373598) (lf 123160269373598)) (lf 3473785)) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 981890280339488832) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 882787994900283400) (lf 16175177957) (lf 16175177957)) (lf 1035922481624170540)) (node (node (lf 711654513434574986) (lf 8855355984270085161004) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99739700883462732043010058) (lf 1035953267077333092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1693419988264484952) (lf 7010483400919983849484) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1035933476472012864)) (node (node (lf 1008911880453079192) (lf 8412724202890844700724) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14564352199) (lf 1103500665894404116) (lf 14564352199) (lf 14564352199)) (node (lf 3162407) (lf 891800691847512096) (lf 3162407) (lf 3162407)) (lf 6715317487938654404632))) (node (node (node (lf 9740205138888510980100) (lf 7527082315773431414812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161174) (lf 112158642372666) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (lf 864774700667502616)) (node (node (lf 6641530511650192507012) (lf 6715425585324827770924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15235342531) (lf 112158642372680) (lf 15235342531) (lf 15235342531)) (node (lf 132507192058031) (lf 108856349065224) (lf 132507192058031) (lf 132507192058031)) (lf 954862086109429812)) (node (node (lf 88521223348365) (lf 1080958477025542188) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713566560397) (lf 137998104625160) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884563509310) (lf 675621314945531924) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 126450682888203)) (node (node (lf 10847144907794593103878) (lf 1080962875072053300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 66526426865737) (lf 1130525562327777302) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227975) (lf 972885277557686310) (lf 3227975) (lf 3227975)) (lf 774702705905336344))) (node (node (node (lf 112711552835717) (lf 918820090991296540) (lf 112711552835717) (lf 112711552835717)) (node (lf 2039961) (lf 125352782102586) (lf 2039961) (lf 2039961)) (node (lf 134155788370116) (lf 134703462809670) (lf 134155788370116) (lf 134155788370116)) (lf 810733703893778460)) (node (node (lf 12282224791) (lf 819749698637578284) (lf 12282224791) (lf 12282224791)) (node (lf 1026937276964839618) (lf 125352782102600) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023669) (lf 891820483057057800) (lf 2023669) (lf 2023669)) (lf 1026920777309929483)) (node (node (lf 6375596055) (lf 1116991671687921716) (lf 6375596055) (lf 6375596055)) (node (lf 1835212) (lf 138001997414408) (lf 1835212) (lf 1835212)) (node (lf 3260681) (lf 7231979442191768993812) (lf 3260681) (lf 3260681)) (lf 1035947770123173978)) (node (node (lf 24741897609229) (lf 8412580088802280210486) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867454554264) (lf 134700510019610) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391835) (lf 8191246189211708604484) (lf 3391835) (lf 3391835)) (lf 7822239225953552613400))))))
set_option maxRecDepth 524288 in
private def p23070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3460cc2931479173e32385ce980301340518171034603b475485b697bb04445e44b578c12162a2b6c6090ad92a2e5458bc9022e2d9a545c10f021a2db24adcbdd1832042c5c2495989e213924abc38907c639722bac5750bf5111672084448c7b14a42a045ff8c8e17fa31dc63d0c7517d632385f4929b0d2462d48fd83f2311a422c2bf12b23c24546483d80a239b40ee8eb917e11f7e2e181dc8a0330ac47e82191e0a30ac47e8e85185623f41618c2b11fa39cc5f582190a0214442a682b903222f1c76a826d16d2300423e810b107a1f7c423822f0956211247eca8b12ae2fcc47e822f045a25644a682a316ae1404288854d04da300423e8b5909562d124a6c957129a300247ec95717e62a2c4ad82a30552248413288fc92af2a2c28a85091cd6097c4ab8959045a256c15488fc92b3256415082a915a9256651582a31401255e5458c630516253628885010a9a11f44a6850912422b2c117822315a6127c7838ad0929b08b413d823312ae2534255895895172434117822d04462a2451e8e83151639ac5448a8d0a02145428885090a9a097c23e89ef14f20a9c631849f15023c1e272849495172a3428085110a9a2fcc15389ef04da300423e8a8b095629e2741c2b9031a39cc5f582191daa3a0c783880a98570a3c6154f09854e27ba615c5010a22153423e8a79052a28f413d826f04662a2c4bd8c2b15113c1e5e3810b16d13c160c68e969e07316c1b98c649e0301bc0fb81f50052026c72f4c2b83aa12ac6154eff8306050a735c18b1cd5394e037854b1ca53bf6037854b006600d45cf8bb71ca702bc0ad81448c93192c3248e529df72fc425a8bfa9c5738ac5b44ef98a96389277bc49909cd3b761ba83711db93a0e0c88e829deb02bc7474ef3857a099c15c4ef180aa064412e81009da33b445e3816f17913bbe22583d09ddb152c71e8ed717b200cc085805a9dd7152c6268e3d18953ba62a583471dae0d2c773c03300f53b9631a85c29dc7041c0764ee18b6e15f631a857c9dbf152c1b983771dbb30ec71e8c388ad3013c2b44edb88ae06fa76cc1f9005a0d2276bc54b00e638f41a3835b17453b5613c8ed384d60ad22b4c0910b2215a42d080f49da305c40bb8bea9d9f30ec2468c769d9b19142c24ecb9d022e6a764c54b17de2fec2468e3d17f10a161428a6e9d8f1704762c6450b913a9e75385c29d87014475b4ec182de0534048807b1d7f1634321858291b3134446c4ebd950e1344540495592aa13444a94ebb86e60ddc63b45638b220242002c0910b1a16442b185690af2177c002805e9d73070c0fc4eb78392077a75ac48d1d693a06036854b1d013ad616883169d6700a40fc4eb188ae0f3a735c06f1cd53abe24683149d5b38f463e4eab80b600040764ea98c6a1682753c6350b21001600283129d47019c0348bf09d2b190c2ce4e75809e00dc051810b1cd3016c0488e690af139c673a8c4504323a8c74b8e951ce2080462a820b00d201440ca8c971cca02442c885690b8639b4752c2571d093a8e7398c2101462e3a742c2c3056916fe74285be828705640a14ea18c8616fa738ce7101263a7a738ce950a9a39c41034e9f84323a5a74ec6450b5539c65d68e951ce630840508e71043201940fd854b03f230b4014802d007a3a3c601814d00f2160c2b185a905860ae40ca81910692325c5f38c8b015610140994e9b8c86176a74cc5ab0c8a163a739c1871ce5050e2a5806f0285399e733814d00da2eb274bc2c305713a5673c8c5504320b1c61082c3056a095c12e8be7188a013c0e4820b03ba30b45c785bf006e028c08585630af2016a163c187058d3a4e04885911d2315a42d080ee9d1f063472f4e8d815a0402745c5a30c4e1712744c0ed00b63a1e2ce8e858c8615e22ccc6450b3139e60388e789d07097415e4e8186b60d1a73fc073069115be2d281c903ba15bc2e34e7d9c7a0f52310c6470c4139ee2e380910ade1652735c54b1cd539e610e81f49cef0b1415a4e759ce230840b68e7384320b1e16382b89ce305b42a5816f02e2300c5f38e6f80de39aa736c1c903b939ae05981469cd3190c2c64e678292052c0a68bc5175a01140414e658a960dd41b8862d990638f4645462b876203922b9c5730c5915c631d85710c5613a2731c5290aba385c29f4e618862110a72fc54b1c3701bc0a342b78a52386a15ac2b701360ad2722c3e50962391272ec3a31cb717ec2a185758aea190272cce4b0aef15dc3244e579c86150a72ac52b095214fa729c5290abd173632385cc8aef15dc31b85429ca3247414589088c1b19242bb860d0885152628f85489c9f14a42a14e4d8bee0e8a725c5310abd3926291838d07e210a406883b69c8f10742ab45f78c7a17da2fec64b0bf9391629f8e438886390631d863d0c2138fe00a802b060138f603982db069138ee02b8537063538e631385a2879b14dc1e68e3780ae0c6a71ac5350a9138ce26485569c63113c1c2450d813606f21a1c07306850f4e1e9850d079938be22a85569c5b11242ab4e2b970210145c34e298a4a120a711c07305aa388a713c05705a60c6a712c189089e10fa711c3570685388628985051c3f10ac2ab4e1d8c72186632386189c37150470cc55d1c2f18dc70ac64b0c912266296854289ab135414582971111135644c8291147d134e26984d50121) (ReplayFast.packedGroup 6 0x1c21681971e2e05b403380ab029e0a8c0968879035206b44008a1b085e15a402c8a12829f02ac033816d13ea10cc218856913d206bc3fc805913c5017600180eb000e026c2a585150a12144c5f78c07058e062412f8c31187e01740a782a58a963c5c15082a714e101760018c07031230fc04d80eb058e30c428a850904be001c5f780930a96017462284e5054a30bc0fc81f5005a0d2461d840504620aae2a589fb157e0aa451a42a58006301c0c48c3f013603ac1638c31000e2fbc2a585090a260a1c152814f14690a9600182c9180d01760018c07031230fc04d80eb058e30c4284800717de152c289855900ba30bc1438a71029f101473e8c3a80bb000c6038189187e026c1638c310ab2001c5f780930a9607e40168349187610141648abe80070174752800280c70134152405d80c6042c051800702da01340a782ab17e602ac7848c010b3a05243218bb70af2017401b8c24855705b40a782ab0216028c10880f28557053c0038063021605b404d804d17de30c47848bb30b422e6c31a85d11e1a30bc10682870555053e003806317622fbc618814f17662e6c0038bef021605b404d804d0b5a0a1c7868c2e9767001c5f7806700c6042c051816d0136024c026814d034616b42dc82870c4e30bc2c481f503f600cc03c45ad8156019c2d64bb1800e042c051816d009a09645f980ab176205245d981a2976309645ee4063857e000c12b82b5176209640318bdd976e001c5f980ab0216028c0b6804d17ba01742bc86430b3a03ba5eec093006200cc01c8b9f17ba315a47ec09b0126070c0e488fc976f06640758007032e2edc62b8321065631641e08c5c976f001c5f980ab00ce042c051816d009a03bc2ce86430b0616cc5db81a508820dfc1a583651dce2e7a5dbc093029605345db8b9f008a2f761b2808480c7001c12b82b504b22fcc055810b014605b4026814900c606945d9ce910b6d018e2a78199000e059c12b82b504b22fcc05580eb032e042c0b6804d088203bc2ce86430af2018c5ee8c5d078231641908bb297bb11041958bb386fe0d9462b40638216028c026806297630afc0018257056a042c003816d009a2fbc618806701560a84153880d176205242d6c1311d2216b25d8c00717de024c446814b029a2ecc5cd80450242021461e8365186a0cac52b40038216028c003816d009a000c5f78f090b3a190c2bc8c23054b00dc02d41e180660a92001c00700062fb408580a3000e05b404d804d038a03cc5d882130c12300c2e381e080070134085816d1e12168c31385c50b3a190c2bc80a3013603cc02d8213000600dc61681e183c2121427342a5829a01e2003c09b0126152c0c78183000e3a241528eff187e301c7298eab185e3c040fc81fb005200b40a28349029230ec0358bdd1e1a189c5cd858900f10a96003818f054a30fa2c2c4b5190d0a967448007030606340b6809b012601342a58eff1862301c0858e8b1ca63aac6178f0103f207ec014802d028a0d240a48c3b00d60a94322858500f23c345cd42a58b1e16d404882a503453aae0038e531d163a240c18c07021606346188eff02da0134034820d1cd1394e01980351736394c5d94e8b8a963b72744c0071e1502361908312800f060c0c7818d1cd605b404d804d011a001c5e48bd117be028c1088e851e2a02442c886350b86026c0498e6d03ba3ae45e744d38136024c73681dd1d723022079c04d176218242e381dd0012000c7444007811a060c0c7816d0136024c02680f30422134c0038c1b02162ec430485c71cda077475c8c50976301342c085a51d55134e0798211011a060c0b6809b009a028c04f8b991ca63c345d88c09020e029c7368e8b01d9001e0798211011a05b404d804d09a6189c2c985c503ba078c00384850122139c753c3791cc9134e0798211011a39ac0c685150a12097c0938501030605b404d804d17ba3bf43838f19045e13945168c21099e134c75381e29e3327d478088ff03d2302277ec183013615644ac8c2081e702340c6818302da013477e8c0b0146042c02d85790c8616740794f178a96286415189e697bb168c0b6804d021603ca046c08d1cd6063c5ef8e85031a2f4410881831792028c093850102da026c049804d0a963c54048858d0c86160c78b8b9100663c645ee8baf015e05140a4807b00f20d2c0fd83471e022f6c5e784b51e3725645f34f199cd63c5c5c88033031e2f7c742818d17a208440c18bc9014605b4026809b1e2a39a278bce6b031e2f7c742818d17a208440c18bc9014605b4026809b1e2a02442c686430af2394c5d780350222016a78ac06900ca2f3c789cf0d17213a162a5837106ea2f6c71e8bd8811b060c0c6809b012601342a582591dfa302c051810b00b615e42bd86430c8a16342ce85851d0a02341058c471e023c340fc81fb173e00a403c814902893a160c681831816042c0b6804d1d0a2edc05380ee9d0b06340c18c0b0146063c62f816d012601342a58e53015e2e7c0a28065029202441b883751dd2316a12ec25d1d093c46601828718a93c3e10b8c2e8bc717542f14f0d80da08040fa4ebf9d7e024274cc28701223a640984eff8146027c6038eff17353c2e7358bcc97bb041c5ee495b9516256a784c0ab01d93c1e14381ea9e0b063410c82b89dab0a4c741c28b12f5397610b81f89857)) (q (ReplayFast.packedGroup 6 0x142428983d483b3053443e4009896a07c40f78009053a04c209bc20d050e002c0068137067a07c2002c04d000903ae71e8c8680bb042c60040599d76320c1b78c8a806f163404840039d02316a000c4d3000606440008007800e084c10a8c30800f31141088c64800303ac001818503220164003816d0136024c026805d188a300c6108c65192e399403380910b1a190c2bc85bb000231540fc81f5038607ec616803703c6017c0ec84a3193500060038c0300ce05b40268e650122163c32285c90b56024c2a58287039207ac0fd8e67026204d4000840519160d1c1a58ec1011b3a045d6405d81d6000c0c88059000e152c02e8c3f18be2ff40f08c51050e02341b983771d5a321a046c1e118a207240038bfd00ce05b4049804d0a9602442c785910c8a18d42e485df03e212d46438e3d069231f416582d5091a023463741e1800e2ff4033816d0136025c049804d0a9607e401681c30692321c1b981e3090a123418d8c7c80bb0de4075800702da024c026854b00ba14045f781e11d462fc477d8091096a38f41a485911d922fe416582d50c6a2fd42ef808c83c3001c0b6809b012e024c02681f91e1a00b40e18b9500ca078c242848d06362fe202ec37901d6000c0c2819102da013403380910b22164c31a86270bbe181c02e828503c2302c60b8559080a10da0f0c37901d605b402680670122164431a85df00ba0a142c986270c0e163432185830006064404d8093055e15641558405189a07d478681fb03c22e9a157c0670136024c62381f51e1a07ec0f08b9e855705b421b42858136024c026854b066a0d2401682cb05aa07e46248c2f032e3baa02ec37901d605b402680670122164c31385d30b2218d42e185df0b1a190c2c18003030a0644049854b00ba38f41a3834906960b2c16a8e81050a0abc1558ba3029a3ba2157c067186a2e6c01c814d00f50aae026848d1d6d0a160268c071826303c0cbc48d011901760b6854b00ba0a140cb8c5a850b156414382c1055901762a5805d181503ae001818503220164003809b0a96028c04f8beb1816306c6108b991e1a3a04604805d982e0a1c25a840514dd000e02c8003000e05b404d8093009a2f1c5e68bdf00ce03ac742805d179e07e4016828517ce084c15581e3013e3c4a155c097090a123418d8bd8850b000c049809b00ba16945e741e39cf6077a02ec00301363c6c0018bcd041601645ef8e85000e2f1c2a5805d17b6065e202814f896a0a1202ec0eb000e2f1c033816d012601342a58e3d068e0d245ec834b0056006416582d5091a2f5401c83210626176c2ee85df0c86191431a85d90aca1644177800f01220e6405480a3013e2ebc5e48b91023e057c07040598006064c5e6819517a206245e485150a12097c04d8059108a0a9478d80eb000e2f1c0338211014605b4026805d0b8e18242ca858101220cec1bb8eed17b5017610881df09122f8a02cc00303262f340758007178e019c0ca8bd1042206245e480a302da026c026854b00ba077c24284e717ce12345ec8e3d17b60dcc048858d0b1e190c32285830b9201645e78287096a07c2075c09b0126070c0e481f9179d01760c9800303122f240518007178e019c5e6819517a208440b6804d0b8e18242ca80910b8618d42e885cb0b16026c02c8bcf03920a1c15681f109ba3c6a02cc00703262f1c03381891792028c04d809303ea3c340fd81e11721000e28a850901d6000c02e805903c60a7c12f8259055e084414f80eb000e10bc0cb814f053e001c0cb82c905561c1c4f0442f84b216b4157c211000e05b404d8093085e20f42e186350ba20abc2ac8c0309a7026c4ac414f829e0b241558a07025a10c443881ad13f9053e2a5814f13cd078e00384d317e6000c605805d01361f7c0f18059059223f4632809b09ca139c049854b0a22142424c8e3d18b6101451a8abd045e07d448d81e9188d23f60038bf300ce23f40b6809b009a152c109837913d2077c2e386090b2a17840488abf013e316c5cf84051e1a2af42d7c4b5188d134e04d8003000e0b1c5f582c309a501660018007013601643ef85af17e60b1c5f547df8312065460545af8136000c02c81e3057e017404984d30fbe23f4055804d13f6077c2e386090bc22afc62d84050b5d2afe049854b1c7a0d2462c82cb06ea0c5a4fdc09b090a139c63289e98912318a2d7c06702da16bc14b81328c67191c31984fc8fbf082c1098c4718ca16962d281f489a70174001809b058e0ad412b84d30416084c6048c211cf2169611784e481eb171c30485a501e9078e62f82c71835016615f805d000603ac00385150a120a7c12c825f1e2e211402c842f0b5a0a7c0758007032e0964108816d0136013438389f50fbe18242e381e3090a136c2738c968fbf02ac033804d0b4a16bc78481310206043c0a48c8d08ae0702383c0670422026c049804d050e04b462881f903ea3c340e181fb1752077404f803300f22d5c2e345ad84b208440c484d3815605b402680f50b46189c2e284d2885f2ff40c48bea80b3211412c8f1704220a7c07580070a12144c216819700b210bc15184311d6227a2217c707085a03ac003816d009a152c2848513079e0f5471e8bfb06e210bc04885690b220024219c6350fbd10be2a58e3d000e026c04f8b951e1a115c77d838509e2300a02cc29f01d6) (q (ReplayFast.packedGroup 6 0x15942c181c9001e04ac774400b809a0c441928321089631b2004c05d02f2000c004800b067631dc1e483c117b632140878bdb041a03cc61d433b80060174004800b050e0dcc19d87290e4e000414f85150a12022c02c8433188a0f2412c825f13dd022e10d809c80170c2c31680588013017410681790006019c02680910b1e164432286350b5617242d0800b0116002463b83c917b602ac1e080ef021e3212045c00b0115134e0268c8308660f0405580ef021e3242045c00300ba08340338179009a02442c886350b420a1c17781c9000a10cc10d808a8867320c1e48be6800b05e4033800481170a7c00085150a12022c64180570792027412f8be704b21be2045c04d0b59002e02e820d00ce05e402680910b2218d42ef858f0c8a17242d58287000600042a5808b001210fc006800b06210036192844b1909002e2e485ab00ce002c0068131085f0a740f54009850e08340bc80670011022e18585110a12022c645833784363bda045c05d041a019c0bc804d0122164431a85df0b1e19142e485ab000600042a58137011610fc10d83110896065e1928c9081170004026854b087e0c4418b8325090a139c2258c9080bb05e400180670a9601740398349005a022c72e8001066a3bac1bb870718a9022e2a58073069200b472e854b000201cc1a482cb066a0134775808b0bbe18d42c880910412176202ec0010c5a01740cb837700b210bc18dc05703e301c410b809c81170004026854b087e0c44192808a832f017400181f1032d0bbe0268c3907922f3405583c101de043c61e420f890a0c6a0fac44b187907c6038800103c7085c2194197842a019c0bc804d0122164431a85df189a30bc0f18c4b0792065a0f1c04d1d690176001862d053e152c28a8509191631140f1805906760f2412f8be71c4a21140558259184227bc096805c83c7311414f800702f2019c02680910b2218d42ef81e319060f240028be683c700042a582d103c60c94648844b087d078e02683108387164431a85c30b1a190c2bc8c5500e2311414f8007000201346168217038a018c0fc81dd0206007c014825704b204045f340f384b203ca0cbc005179d022e2258c4e800b02ac12c85688007152c3168003011638f463e80050386065c62f81f5192e30fc107837700ce01340e4848d03c5065e0e1806702f2065a0e1c09f0b49065e2a58e3d032e325c63e8377041e013404885910c6a177c64b8c7d06ee01347578c3e800b18b40018c970a96022c71e8c7d06ee019c6288c3f042612340f881c318be05e400241f180063144045821709a500160cb854b1c7a001463e41978a9638f463e83211c4631ba045c62d0006325c0338c87032e028c04f8c1b175239cc62f82ad18a212d4143809f17520ab4628808b192e30fc0e481f10b9618d42e182ef09123252177c08b009a3ada157c48d15010ab610b8f0c832f000c643819718be08760008e9e8387019c000804d00e2087461f81f9057a084c0e1825703ba171c3048595012207d60b78e731835065e3168003192e0dcc0338179009a0854048858f0c8a172461f819718a212d414381c903e1065e001862d192e0dcc0338179009a085404880710b1e19142b2858d0c86160c0018067009a085c78681f503f22ea40fd81c300660ac403c83370256003a001c2af055a18b42dd85d3032e027c10c8002832f18b415682af0b76174c039854b06920b5416582091d4e05ec033804d0122164431a85df043218b42c5804d05de30c40cb8c568ba701cc2a5834905aa0b2c10485091c7a144424e8ea702f6019c02682870ba6024404f8ed7011a1564543848d1d95174e2848511093a174c2ac8a87151a133c1158a908ba7164431a85df1d4e01346418c7506420c422ddc2ad0a9601cc00085ba855f0abc10b82af055a152c0398ed88ba3134426b8ebd025a234a2c5ce7118c90abe3168c55185e084c15680730a960d2416a82ae89a701cc000809f0b1610ce0fc801f01390ac6019807c855b101439888fd0c5a101464585590fbe3134143873104120264753817b00ce00040268c3b118e072415680910146305c158825704b2134c08e880d02020f1c0568c85022a2ef2158c04d056210cc2e842ad880a30ec0e48559050e05ec033858f0b26191431385c90ba60ab23efc2170e6318b42028c8b1d4e05ec0338001009a20f4626820f0e62316c48d80910b1e16442c986450c6a189c2e485c30ba61f7a48dc0a31ce6305a398cc4d050e156439a87310139231e64585110a12231a41ec62d080a322c753817b00ce20f404f8f0d174d23f610c8c5a918f12747678a868fbf083c0008c3b118e316c15e82570fbd231e61d81c9041e05ec03382870ab20ab60f58295055920f6026807103f230ec00f802d0386084c0f1848506363b3a3efc04d1cd91c1e10d85d88c5b086c4ac42af880a05ec033804d0b163bac624809f00660dd419082ae8bb3152c03985bb8692008404e4221844202722d6c4e7090a078a2d2ce811751000e62f8b9f080a000a2c5cc51173a10147408c4c8b0b304c02c814d1dad16062ac858489a72f7c2028bda886f2f9c1b98bda885f3bac1b98c54867b152c31642ef8a96316462f8e3d080a316a160c559086d0abe048858d0c8615e402f42ab809a042c07742858a023bec60141ef8a96156420288c683c3) (ReplayFast.packedGroup 6 0x2001c44d07a1000600185010002152c316805917e6162c03781470056002425a894c801301640048217188d016600180010a96016403b80731c7a0d245fc802b028d01de02c862d000e000c2808001009a152c087806f1cd6051c03b801d0056029405782170252024425a8c3b18ee2f6c5de81c904b2041c07885a30c4e171410781e4812339ac6268bcf02fa0242094c04d17ce3154622817d04b215bc09440918a9601bc0008147015e029473580030a0201340358373096a30bc5da8bcf020e096407685a30c4e164c04880a3013e30240a18b9c821f000c0008bf9063604aa02cc62d000e000c000804d0a96016419a8073069200b401582cb1cbe300c5f78ec906ee0c5c2f086090b8e3974001804d1d6e2fc202cc54b0002043c21f830b0c5a001c284851300b239ac777405986160164001804d18062fbc5fd848d05a20c5c5f685e1038a18242e381de821f14243168511061612740038003000201342a58005021e0cd4039834900560b2c16a8e5f17ea300c5fe8ec906420ddc2ac83130f66177c31a85910122027c7408b94821f1424316830b0a26043c284851106161274001800118062fbc5fe812b0ab2123403882170f62027203bc54b00ed04ae0018284825301345f38bc5188a0964771410f9cd60f52079c211185d01de0378147003a027202ece9b0af1002600180010a962fcc623806f1d66051a002c17d03022f7c7358bfc800708740048003000a027c316854b00ba2e7c2c58e8100ed0236618858b0a961444284849d18b21234595405d8a9600040018009050e1c6c38c809d044608a4483829514690026002809f0012001404f812901460234316805d0002000c2a585110a1203cc095805703e21564598878b013a08ac59984cf092a2cba079c54b0a221424185848d093a1dfc19b8b2e81d7152c143855914e101de0a78c5a80eb05e40bd8c5e800b000474f8004801b082c7364005800a000c000854b0c5a162c0068c5900ae38f462d8075013a085c0a78c4680eb152c03885af0f0900362c58c310a961444284830b091a12743bf8783165629b4597809d09a2085c5968c47044e07a44a34005800600042a585150a1205e4002800d087e18b4220807500ee38f41e483c104be10dc15280eb1dbe096450c84dd142d03ae2a584d3192238942ce8a8b1842190c08740778a96000421f8003024e153c02c8e811c463894225816718d2161463d832b114501d62a58001087e000c093830b06ee01642ec8e230896085c0798f11149100362a5862d1d4e325c1bb837301d604aa002c17900ce013403b862d000e02442c886350bbe168403a800d05de01dc0bc8067009a0004001862d000e02442c886350bbe168403a800d0b1a190c2d985790a9610fc22085150a120014712844b026a0f2412f8bc912b60a940d34135982631ec08b8063184d01d62a58001087e0134269844b032e01d203bc0030002152c3168077187e31142ac8a710f121e2c04e82871e1d01de0bc8067009a18b400380910b26189c30380030a960c541858e3d00ee04d41438a6f0b0229c209ac057000207c40bc8003058102260a681ee80ef05e4033804d0122163c32285e70b9216ac001854b03860cf414381c9026e0cfc38d813503d60d2c03b814903f602245d64315800e000c000854b0a22142424e812b062a12343bf8a6d165e0a1c19bc55903e307c462843158b1e19142e485ab02f2000c03381c3050e0724217813483eb177432285e683b301cc1a3412b8a9631f4641855914e21e2414381f1189504a661782ad173501d61858311062a0b2c16882091d9e322a004cb9f055a311a001c0010006002403a80a31d3e04a2087c5b3034d01d610e812b099a01d4004854b18b2043c71e8f0282570024316858a821f001c03a80030012019c0268c5907920f045e88c5d015605dc0878e928253152c7128c0a80eb0c2c004800300ce0004026800b0b160ddc0fa800d0bbe18d42c8809102de01d477c8c17181608642ec407580120c2c005858b06ee019c00081f5009a000c00685df0c6a16440488129025e05bc2ed86430b06049c2a7854b066a04ac0468075006601ec19c88871c4a059a006c3770616152c000843f009a076416582d104123b3c00683148413152c73f41f584123a5c00341d986ee152c000843f009a0c4418b8325091a07d2004c0030002152c28a8509053e0024051809f011a0a1c0ec806d066e3b5c7128c171826301c02b83c90116097c5e48c210677096425a89ee866f000c00480a3013e076404682871d0204aa0ecc54b1c4a2e62095c30b0a961444284800b093a389460b8c21180e12d4157408d8a96389460482ad1731017662a82ad1759002e2888509066d002602e82870012002c04680730a96000c1a48001087e008404580730a960d1c71e8335024e153c2888509067a127476b80751c4a0dec2c2816711121744446408d8016002402e828706ee0234039854b06920084000808a81e70c941908c6c811b01cc2a5800306920b541a381270a9e31d41ad808d06423894610816703b1002e2a580030002002421f807306920b54165805d041a05e4033804d0122164431a85df0b42002c177800900e6152c001834905aa38f4000843f05960174106806702f20134048858d0c86164431a85df001631a401c858f0c8a)))) (q (q (ReplayFast.packedGroup 6 0x1b9c2d0c5250aad12ee3d9806b00d21e8c26884bb0c4218a427484ab0b4117761aa829d05320bb434d86e701b61de22edc7a30977134425d4155816e05543bc83db00d601a42ed86390bea18841d185d189f217422edc7b302aa1de41ed8e4e8bb309542f445b38c1e110a0aac1550bb21a6c0ce85b2862b14ec07d83f1079d055605b87b30a52019c032831502aa1a6c068867507d2111c7208542862b0c5430b844707ca1d7a2ecc0db0b49175e233802e8b670a6c2d9440b8862102a2dcc06700d60e1c1c785b88bab019c03585890712174e72686008ba312f43d140eb8a4203aa2e4c1a1088d171e06c813e8b8b119c232802e8b870f6c1d180b70b7f05ac0cc84468b7b0e3c0bd45bb844e02722dcc40d0f0106b60d6809c8b2b16542ab45b581b607ba2d9c67501aa1b9a2d8c06700d6106421085ac8b5f019c0358429083e16b63c085ab8b121de22d4c69b05221c8a2d2c6e7051a1c8a1a9c603054a0d4a2cac4c30b29168e035806506a516863cc84c70b2916763d1859b80d601a42c745978992165635e8593851e1c8a2c8c06b00d212fc3cc87a30b1f117425e458d81b6070a2c5c23b05520a222c4c3890819017e20e818080bb011c042405385a20c9c029805d00bd1616212816a8b03086c27884e28afb062c05981348adf13241b6456d823604022b5c17d04b203b22b4c391083210e40bd456788a2155a249c4f10709124624884930a39159621385618a46155a16fc4290aad0b7616f82dd0a391566034820d1d3113f6000855689cf0b5c18044dd871a0502269c1c500c616fc0ee448383260402240c4f30aad11fe1b3855688fb130c103444d8982387a110c195044110de0d2807b1d9a16d2219c2d706090c6e18d8586885f3b840d24417884e070a20ac02d0605104620885968827109c2ab44119d2a03ba0d1c5250a3e0a020c8c191015a04020b7c0ab02de161c2c48ea9042203b40d18257057e0aca207c57d00b50f361698302877b0d9404343bb9d0e016a1dcc42303790b5e16c82d70a390ede072842902cd0ed629d825e80170194005434982e239d21a3c3cd079d0d160348f068683147c71a431380ae0272155c17105550ac603282b080bf013402f405b809a016a030c04d00c1077602881dc83db01a40f6405380a60c4a188c05306210c5e029831681df013c07740ed809e03b219fc06b067d01ee032807a867b01ac1a0433b8c8e17aa0fcc63503f10cde31a85bc863718d42cd40378c8600da0f9c64303e50c562eb85b085df185430942cb8c2a1812160c6150bf50abe30a85f0855b18bc31142a58c5e17ba142c62f0bc90976317861a841f192c10742558c96187a10ec5d50c15084631385b883ef19140fb420f8c6213f2007c56b001d07e62b3800e83ef159400741f38ac2003a006c051001902260b78088810f01b404341f18a4211f20f7c52504a907ae039834483cb01c40fc41e380e207ca0efc07103ed070e29183b6834f152c20841978a96104a0c0c54b082905ee2a5840e82030154080408580da0212041c06d010505ce2908482829f148423f41478a4212020a2c5230779050e29183b88283148c1da413f8a460eea09bc06f028104d6037813e826701bc0a241318a96105a004c335001104be0008b86825700045c2412980022dfa08cc00116e903d60008b6c81e700045b140f180022e2a075c4c50aad02a602a8185023a0402048c18500aa0464746408980ce02a40a5813080f301e40a6814b1a5101e66a181511aed00f621f8391082900260028009007a001410c82c305720654000854b1c562af41458a6e807b0244002821905860ae40ca8e7304ba3b440358089055a39e40fd800116d22db47158b7116be02ac01e814d014201e409985830c8616a2044c00101110246002825d011b00045b3407d801e15b42e34005800a01f4037854b0306051c0148e5d024e14040008b8101132ddc25a862d171d01f60008b79000a39ac28a850904be049c2808e6b00de00042a58b7517022db45b38051042201ac0b982590c5a2e3c1b984b516ee3c04156821703f207ec5b88b5f0052028401e800b1cbe0ce40c78a190ab22e1a03bc05103bd01d6147887a800b00045b48059000a001e0008b80800b18b400380050a9e1454284807704be01f40c48075055a059c03380010a962dd45b38b8f16da2dc45af805104b20dcc01e814d014221dc760833910e901d603b862d0a2a142412f807480fb1454284807704be18b4000854b16ea2d9c5c78e2b170e096407840778c5a00140c281930002153c5c78e2b170e2db40758b77055a059c0448b5e80eb00040798b7680b300045bc4005800a01c40f1400b9d7e01f2002c5110a120164002828502f205dc03a8c5b1862311c2c58bd1079212d424e8c59011a12340978a80800b01dc5f9817d000a002c5e3407782f205dc03a8bd100170f24005405980020244316828500ee2de428a850904be0164143812918762f6c6458051039202ac12c89f513de136c07a81e482531454284825f01e70a1c079410f90de0a9c43d40f380022dd45b3833b171d03c62ac8a18812301dc316809105090296115809c812300042a585110a122dd45bc8b81171e0a1c25a8a6f1c560f2424e82af16fd01de0008b7680b30164106820b186101660798c4680130b0c7824001843a) (q (ReplayFast.packedGroup 6 0x192e267845f096d192603680710c8f131c103464589621c42321c6f5017e1a8a0cbc07300de107c0cb4635851e18d231dc4bf0aad18d6148867c8c3718d430d822d04de0a3435346158c26181c14386148c3718d4302c6ad0c361a1c13786048c6b0a3c31a462780da01bc313463584de0a64368463188420fb415742b785520ada30ac06d00de1854303462f88ba11da309c0710c2618bc0a681511ae118be309806d00e234840a58d3c8c5b02540498073057a0012313c425036a059a1d1c3890745187e039806f0836187a312c6250c4e196405f86688c4f02ec05c86e08c4b195434080bd0d1d188e14786c6876f01b4011801300de0edc0b1461f871e060230dc06d00e201bc10382c90c2f15540b346158c2a09646ab8d9102a634b2054c0930046040413c80a88c2b01b40378dad1ac6054c698461380da01c40378d331b5e054c6b246118c221c2415186fa8c230a84154874a80a70dbc029460780da01bc300c6010bf717ec6b981511a7d18063008db08153181c054829105161a22305c07300de18261c881808c0f008c049810100da01bc08e811b02c5180e14587488153008c04981010236008c301868700da01bc05481628c07180c302c29b0da1180e011809304ea0402300cd6702a634d22fdc14b029a348a2fbc1511a89073e0e781d10a390cf61b782d1062e07d419e41f380a207140f945f18a5e15722f7c18701390d76211835d0aad17b60c4809c8bd712bc2558b008bd3129425484a115f5179e32486368bcb38742a045db852a2ada2d7c0550b5d176621283ed0b1b0e342c6447988ba11e22e8c5d10e9a0bac3b545d185da0b9c3ad45bf8ae618fa2dcc6390bea0e8a2d9c967052628022d8c2930fc516be02b83d28b531abc14986a68b3b103c2c3459b809e3a4a2cbc4690a72147227bc4430c1e18442fa863b07520e8c18f84f70a7d16560f484d11bd1164e1548e588b2310ac040816a8b1338542ad440b852626021aac9810532244a1a9c881052e28ca1a8c4210aad0c262108140855b14a44ab42738722069a074c0af0269038e074801501c50956268855c82ab16a413982550f0205543c887b308620f5c0358067081617fc2d9415582aa0fcc3d64255883e152c0aa87ad0a3e09542ca87a684ab107c2a581550f5a147c2ab82550b46165c3b742558f6601ac03485e904aa176a152c2db1c6d09ce3af87b300ce01ac03282730f220ab41528779084e106c3b783530f010ab615681550f5a0c243bc859b04f61d02184c2730b261af43af81550f5a147c1aa87810a96155c26484c306f909ce0aa87ad06121af414a82990e8209cc37343098ebe167418481550f5a147c1a88799098e155c2c4851302821de21a8c75f0b3a05543d6851f00d601942c8855709921dbc3d182e906a1167621082a50ef116460aa85b10f590c2618485910ef20ab41d985930d7a13242dc45918612164c35e84c90ebe162615281550f5a147c1aa87810a96155a1aac06700d616bc2c443098ede1644171806b00ca0d542f4825506120bd42ce879886130b8c3b782ad0b220ecc0248303061216e60aa87ad0a3e155c2d8c5090a91166e14b82930d36036c37345918ede0ab402482e3016e1d7c03580650ef20c0416a835500ce01ac2f685e90bee17f41d4858907b21e042b48790861301ac03285d10bb20d5217fc2ff00320c221a8c3510bb2166a1afc04706be0b5418042ad8ebe16e43bc82a502aa1eb428f806700d60ab42c487810a96155c3af85b90ef201ac03285970ede0b9c1aa85e904aa16441c042ad8b721de415285af0f02152c30182ad0b7e16c43d345bf82aa1eb428f85910aad16be30182ad02aa1eb42d782e305d61e642e885be8b63180c15687b300d601a42ed45af871218042fb81550f5a0e841f0827f0ce90a9615287910b62108c20c84250c021dbc3c0869b0bee0b9c1c485e5074d0a96033806b00ca0f6415285890b5e1e0434d841d0ede0b9c1a885ed0bee0ea42f2c297017e02ec3a086e704e219d2152c06b00ca180c15285e50f0210743b782e706a117962ff860f07b239843d945bf828e142c2a445b98f66019c035806509761e04157842708421dbc3c8835386a6102a25dc41b071e070a0aac1550c7212ea0aac1550f3218842ce45ab8bea186423a84f9074105560aa84bb0c7217fc2dc87910b6216fc3b785ab0c4217442d6c5210aad16ae033806b0a9616b43c082f70b5517861c7813e8b7f12ec31c86210b7e17463d9806b00d212fc2ed87a68b7f12ec31c85ff0b721e442d8833b0a420554035806506aa0b8c2ab85ad80ce01ac289854b027e16b22dcc4bb0c7217fc19d81550b721de42e885bf0ede0b9c3af45bf80d612ec31c85ff00ce055419d85b90ef216243c083db0c820bbc20e85930d7a16a404085be8ba301ac25d86390bfe055419d85b90ef20f6c31085f500d217441d045b98f66019c03580650b72102c3c0841b027e0b8c17b83510edd177e17b813e89771d7c3d9852909761e441f285428bbb03ec2eac53b07a9050e1c6814289771ecc294875f0976150a2d2c51703e112ee0aa83d707be1de421082af871a070a0aac5a90b4a05543c080b701b6033c3bc867507c617520aac06b00ca055425d87a7097e164426084c30f3218943b786bd055e17720aac1550f221c8c20c854b051a) (ReplayFast.packedGroup 6 0xc8c68245d181aa03ac097858906c607d4716458980ae0154289850907a107d601080110a461484182412f80ae343468a83231a3103ae06a81cd00ae008400880eb089604bc68681211a320c7c0fa4561876215820fac1f51a05158637883b1085d002600e80110a4a002224dc5a1003a00442b080e48013148c0724007804208240048006878717443b482e90ee903ae06a80eb06420cb402b844b1c1d03ae06a81cd0786112c075442f8042004418284c5060103ae0008021002203ac217812103eb0ec418281f5060110be22b8dca83eb131437840eb83ea015c02a801d0022028c0758dff1b4a0ec4090817101c205242178dd881d70c9c22883ed1c0e00040108011060a03ac180442f885e018a0fac00100420074008810303ea0ec4182830101c214842628e1e83eb015422584571b42042c6e540d581aa1e140e640d589360f0c0fa80d5064e0c942c4848f1bc903560fa83c3089a1e4c3c4878f0952035468b45898f121e3a247c44d0f26123c246853f0c6e16243ca41f589360f0c22687930ee60f7c34881f50d43340418f8d1683eb0f0c22687930ee60f7c3488d1509360084008830106960d5c6898ceb1a2e07d4245878e8d230f0c22687930ee60f7c24d8321064e1dcc350854489370f0c2268793039a015c24d86910ee60f7c3728d0b1bfa1e061968e0c8dcb113409083fe8d2307343c0849b06fe137621384dc89370f0c2268793039a1a443b983df0f5a11343c980571c1a126c254878e8d230f0c0e6844d0f260dfc02b83b105ee1e342578e0d01ab0f0c2268793039a0fac33680d101aa1a4414d86e48d4318e4209c5f5075107360e683c3082513de213838d027d104e02b8cb51b12362c1978d87089611343c984a90825073607981cd06420c9c19288a31b1a36146c7844b123507360e6844d080314d41f98548839b32bc65d83c3039a10043c98cbd0916104e257878f0fc61e32200c055089e0fd409241cd839a0c8c65e41cd9972112c65c80f30825072e0e681cb041d0f0e2208401089a1e7435088fd1972104c65c8caf1976015c65a8441089a008400883f1078632f418f848b19660c143b784f688270dfc32b8b6108251eae3cb87aa91fb1a84220879d089a100402b88fd0cae253468546a18882113404b805700aa0f5c1f283d90ef60f4c21f86a109751cfe2668057090e125c33981a104661cfa3c0c3af0f01279e68d831f1a0d13de3d584f70eed1a3633c85431caa15142938673095e1a3247ec40111f9256e23181f091fb195c1bf879d089a23f44a6c12107fe148c32e4797895212bc3cb48fd91fa155c5c48323170523f600e8011084e10ac47e86f0928f145c28583d08de3007400880e501c2149470f46a187ca0f641f3877b0cf2035406886f105361a823c4c5370f111ece19083251c0a384c1bf834b06ae07d47084785889a04841ff83af089a0ffc3c0c5230f3a1e0a24dc0571c1614dc3c2440188021e7402b849b0f660cbc196878118f237f448dc37f0cae1de23c0c79d089a015c3d6812118ce1e041ff48fd84ea039a3d9c44d012e015c00e8e0f06fe1ecc1f283d907ce0cac3bd86791c020eac0688357087e04d402f47b380ae195c63f879d089a3834090865d07fd126e200879d089a0c84193832509363814638812106fe195c209c41307fd126e192844d08021eb4193837f06c2195c64787b28803126c1908327114636141bf865706c21eca0fac2d106de025c242843f080207d418b449b8f3a015c5dd8d8b06fe195c19687791b05125e24d850b092d231e21382ae867f025c19f48a3804200442918521060a2ee243bc0331cd11676019859d00f50c6e0a9831a90eb21d46d981511a8121d60a9814b1a6d211602b80551b26041c6ba483d87760aaa2efc38d084e177a3f1c5370edd1f7e294855a8f671e742ab47b18042004426084bf06051eb609083b107fd0cfe09181be83eb07d419f47a7812e007470f81368f47106c2ab479d812e152c21f812e8d8b1b1437881d50f391e663cc8ca102a233223ccc1530296327a18dc07b0636030a3c8c41d0b411e2e36b828d0e1d113629a844d0a911e1604b805700aa1e1421f478980ae01541c683d08f0b0e441e8444d8f0a113234cce1f0d311e1604b843f0a3e152c1bf86571c8d1e0e32b8556889b0fbc22647818cae19761d785568caf0e14260837e889b195c081812f0a3e007400887830cba1e041c2837f089a038232ec27b02060074008865d0eae1e1232ec05700aa36ac6d28d97064e19723c2c107021635ea3c0c055198a1e0466b47838206025c13d81be8f03041465d475784ee039232bc3f70cad1836306855e8caf09dc13d86568cbb1d5c33081a10e6d195e32e82930cad1dfe26084128ef30d842ab468d8ede19c233fc67f0d191dbe02b876b88c612623afc1c5042601da3adc42902811d3602483028e97056c07447418a4a38ca398c1670b0a1ca60578e1a8e4f1c9c39487cb017a22fa394c0b9017e20ba393c7ef10ca02ec4d946df86f60c0a346c6530cce02fc32b467f8dbe19fc05e868c8dbf02ec05c86de8e4718e430c84748e3314ac29f44fb871a14ec28e425189f60942384c2eb0e0f117423a46fb85d212bc23a46e78a5214fa35ec2eb0b551a6e2aa816702ca0114043468f8a760f2a33ac243019a07ba334c431080d))) (q (ReplayFast.packedGroup 6 0x1e746a5832d1a9d010602b8ba1058d007e0a5814900ae04a404b801d002202142118365003e04dc0208c67007d0106008808506b6108c02b8129065601042828c79089605ea020c011010a108c01f401f80ae04a45fb803e8017015c094800900aa2df466080a70016342c0208cd3020a05c40778ea90b6e007c228808301420d62041c4510882015c02a8cc102e204145be8129034a054c1ac401f80ae015466080090082334c0b880a7020a03bc2cf805719a60dfc00f80830076010c652836519fd020e1a58ecd00ae015466080a719d2012c0ac8ca506ca33fc1ad80831a1233c4167816081070044100808282b3054c0ac401f86963b3402b80551982334c0538ce9016e0264025801f029216440ae8ca506ca0d6c67f8d0900860b3c0b081e319e1058603481c903ed057601d8159814201ea020c0570016342c5be8129008205641bf86571c3d056602b800b08ae342a020c123012e115c0dd400b80ae025c010801100820e641ec839f07be33fc180815902ba002c21181bd037609f43c9415d80ae0154660810907ae02dc04b801d024a10443368ccd07a610e409b400b885e002a0acc041073200840088057073e33fc180842f0856002e02b800a8083015c02a8cc102120f5c05b8097003a0ff40b08ca50082333409b815d02b2049415786668083015c02a8cc1021202dc1fe8161194a2df409480110082021404184c908fd104602b8055198204241eb80b719a604940a586528083015c02a8cc10212029c0bb80ef0b3e16640a480c30082337a0b0c05700aa33040538437199a05dc2088160886f025c00e8e1a87fb0f5c02b805509760f4c2168439089a0fe63b983e50ef5058601d815101850486010801108421dd2079c153086d03560a38517027d002e5be82c68013015c06a87b101e60024005837f0cae0fe40b08cb500ae0484094865c82c30fe432b838500ae07841fe8cb319ce3414090816109163344278849713ce1cfc3c743fd83c20fe41bf8657063e32f4090865c842313dc1ff400b801203cc3d88057001600e422b8cd2807300e422b8cd080730c7c22b8cd8801700e400480f30f62035402b83f908a2084467f80570252002c1accca5007f0f0c2ab400b80ae04a40ba80a1007e155c279809900ae012c00f8381069613241ac81e31a1233c41b8820b001607fc66f42118f620fb410843c386d21da41c042118f6203cc004845107fa126c659831f07860da41088c9c893700e407987b101aa10b400e80110242039424d848b04ee27ec0a787ab0de3015c29b8498893703cc0048d050f62048400e801101c2066422883fd012e0f0c1b4835902ce15a470d43c3870212fc1e143fd81aa07843d8800907f2155a0f0c42d00ae01540f043f9803a0044292852316c20484072421180121ec400e801104220ff41fc827701ca32f2108c0f30012341406a87b1001200e401f80a106ea05d404c804b003e2e2465e80f119c2048410884810aae0e041a584c903c633cc10581ff00150e9602a838b997e0c7c6634039801203cc02b8ce919ce0c7c676400987161ec401c800908a2000402b83a51776155a1d2c0010242126a004c039074a0cb41c587b100ae362c1bf80010242002432e4211803a00441d780e1084a0ffa01cc3a5065a0e2c01c80571b1500e61d28039065a0e2c3d880d500ae015400e80110242369c0bf86570cee11046e880a30216016c2bf8211034a05241f680e08cef115c32b43a580ae03cc1c587b11b0600041d2837f0cae015c0908c670cbb197437843a580ae03cc1c587b11b06048402a8d9f003a004422b8dc902160e942e8867907f21d5a2e8c4a9096212bc33986770ce2158625f8463028d0e96079838b00ae38021c5c327064203cc2b087b1064203cc19383a508ae0e2c0858dcc874b0e2c08183270642000407980551b0a0e940858da2874b002432b8dcd02c305842ab438b8f6203cc1908327071604846c2438b81e60c84193838b00ae378427884970ba238221c5c0d50f6203cc19083270ac20dd41c2817f07ae11041f983ed0cf2199c2a286390bea0e941c5838901de10d410e85a68ac301546d140f38f621584010801106020ec407983ad1299158606a842d00ae01540f087b10ac203cc4f441dd838a07724fdc05700aa145c28583d493eb135c15385f093d30d844a64561824215824a6c79d123707d42ab45758aea0e820b0c09702c2047c0dd47b181aa1e5621685ae8f032e0c09585568767015c163c1290aad073604c802104120b1c002412f825e37f41978e00825f0cac3c040eb86420c9c1928e0481ab073406a80eb025e1e5419083250766228c19380010f6238121d9c3b30892380a451c1f518d51e5606a80eb025e1e5400080570892228c63c8e0d065a1ec46fe48fd84163b0a451c12f065e0cac06a80eb0f2a112400080571c0231fc3d8c5570f3b0d8c3d883808f2b015c705832f1c1d1e362f3863c8767008400883b30eeb108c18045d1891a19ca097c0d501d604bc2c480570ba20e043ba879506460ca45be878d19fd1e563ba87850b1207d41c0878d8f6238b23c2c0571a1e0c746824775870216242248b8300ae342c2ab8d170f620c7c68047698022021c348c4c30aad174607580570ba21a44350c6a11a151a462e880570d2233fc1948d0e8dcb0acc67c4691863a) (q (ReplayFast.packedGroup 6 0x48403ec5090aad01ee0318041006e0f5c03e866d0d1a0514320404185c6018c01b83d70012029c05b810502e201ec220804107fe19e4346863f01de0a1471c857f0112177c33884af066600d4041408980f611041bf404180f611040048105033207d4031803700ae015401080110a8e113421681e107de0f54180842f07221e9c2ab80410112057203dc009020a018c01b866d07e6002408280630cda05c4171803707ae029c0058021002219e403e83050cce03bc2d3821d01e602642a1837500f610d2079c5270a561dbc339409980c600dc00481050cf2193c0b882e307ae029c00580570a8618fc31b82851c2a19ec2af855b099a0ddc10a84970b3619cc0518487066501f600480b70c6101de2bb855a80c700dc031809900fa03cc1b081f5090201da04cc03700c60d5c079408f8a0a13fc1ea407d8132025c779800480c7018c01b800b001205bc03b84f113ce015c24b84f304fe029c025822f04ea05cc0478ced1a0a338424682cd00860714328807d0ebd023e18f87970d8a337203bc381070a023c22884c900ed05be5c4831f16f5023e04c8279046901de003855680c700dc091800b00020c84193807700c6023c6e6406380ee002c19380370246370c03b800b001200d401b80a7064e048c0818d4700c636f2079c02100220dfc1fd830080ef002c19383210012040c01b807708a20dfc1a5836106ce05ba03bc00b064e0c840048001020600dc03b865701e6023c638855681e70dfc1a58327064203cc0b7c0a31a9a054c2ce40f383ea195c27e407782e2028c01a8103014e0084008844108960fec0b080ed06020d2c0798077003e3552076c171014e03b475485b7034a054c6a641618146000404783bb01db007c703408f83ea0aaa03bc0a30775018e0e28065013e018c2bc8e951d4207cc077830d011e01da044c009014e058203dc3890ae900de01b800901da041c0058321006a0c9405380b700aa012c0b781250c9e1e5403d86310872199c33d866b07120e842f985fd080e10241b782d102ee03bc2cf85a71d3a07dc2f183170a5e11840e5820f1b8208f404441b182a6052c69d416f82de00da03dc00b064e0c9470940378f2a002c01b80ed0012041c05b8055089a19e4092844d064a0c84451800106fe195c2ab807b06c20b141338ddf1be209643824037801600dc3ca80ed064a0c9c6f287b3091e1e3a01bc37f0696002c07683250642228c0048107064e000405b804b0a8a190417780eb1bca078c1558e111aa60dbc1688037088d051617784468213025c02b8055004200441e98145060212ec21f40ed801203b400580b7021205bc1bf814580ae01541e988c7085a11341fc83d907be1e4a084c109016e015c02a812507a610b42c481b10c6210e40a28021002207d4155879d02ba1e9c18041b18cda11341f2867882bb02dc3cc81630ca50516191878481db0024053800b016e0154076814519aa04940b8815d061e0dbc33980ef1a261e242cf81e30cce3b3468082e7008619940ac835b194d05760768009016e01540a2812519aa2e0c675812b0016012c68b831f1a02078c1558d13194e0b4401b81530696194c2c2837e828b2e0c675812b001205bc1bf8657028a0b1467d81db0aae096413382710362109c37e8683017e1b2a0a2c16f06fe01ec32b878081db2e0c0958009012e040c0828cd501da05140b781be828b02dc0ed8455028a05720edc09706fe195c70f81ba81db00240828cd5170604ac3ce8e2f0f3a1de41bf403780760194053817102b202842c385831d5207e401b81db01d90aae3ce836506fe09f6090855680830084008836b008100fe0b880a701dd007e0bf80ee8017007c005803f0011078e010801106ae388c25d830082df113c2d7415d836e06d4137867e8187025c091867708ae06ec70f837e807f057401f80c282bb19dc02b879d025d030e02b80b700420044061815d025e0dfc180830308aa16940e1415d85920cfc22983b281870b241d9807b812e10ac1dc403f80ae07d40ae401f8016002402b801f00f6030c6e88057182204a41978dcf007e0dfa061c05702de374203dc05700aa364c0538dbf016e211401a804b004200446a08065013e078c13e858700f60d2c6dd8063038a15ec0fb859905ca030c6e48399060109f602b8d41013e02dc422827c83c7015c0a48875003a025c09a416f865a0d946e44161814600d441e40838146016a020c3ad0601007e020817100aa015c0ba8da517ae002c0048111025202dc0418e2d0896112400f8125078605ac329408380aa015c08880a3006a0dfc1a58da7065a367c02d83650af634bc76681588083002c0048111014600d404b8057003a01041bf86570696020c0b081e3076610ac20e8361026e21d40b7832d0556161c0ac8d4e85570444051827d806a103a0b7c099012e015c02a8d4b1b3e36e40ac80a702de161c6f78ea90ad5078e05b805700aa14842a981f517ae319c5d0816b014e054c18d82eb0d29058632b837f00ae0d941b383b302bb319c1968c7e81070dfc00580570012020c6a483651bba0cb46f1408380aa015c6cd80a706fe0d2c01a81590b0e3aa415540418016002408880a3006a020c020403f88a200fa041c40f0b6d0106220800b0012044405181a5003f025c0a4801d00ae0024005801f10ea04dc20c81530082) (ReplayFast.packedGroup 6 0x270c1ec89b8839b17a40e683e5132917a64cb83df136117961f28a948bc720e42ebc82707b220d20edc1db052610d22e9c5290a5a14ac51345d187ca1fa22c4c4290b11171e04b843f13f5170e258899a8b6f275c258899c8b5f024c0df83b68b4f01bc03681688b4b39fc1b6459f8a4218ea2cec2d503d5166e14c895c8b3314e423184948b27118c71b4387870e05022c4c38d07de05022c3c4d7094a13a22c1c5710c791036093840c86870b541a1457f8afe12ac2588af88aff2d042578b0489030a4c24040d581a203522bbce1d0a7d15d623381f089f714dc28e4461897e118225dc5e50e0d126e27d88ee88ff11fc149829b097511fe23f849a8adb0bb41758ada8ad70a644a7455f85da16aa2adc37b03b1156605d87f688db11b430e454782e607c417d85d687ef0fdc1a0452f88c6149e29c849889fb0a6448e44fb852a262a27bc29511d513ce257870889770a64428449b909a0a5442d4337836e11620ebc33703ad11fe14b847e891f0a7447744818532248223fc29d11c511e6257898288db0b041d442c78b560b1a170c2e108d90eee1dd89da85b70b6c0f5446185c20b540a3445398560c6a228c29110b90ece25584af133d0eb61d983ac889312ac2568b06836311240d8444d884e0be42e3444985260a345184441851a294221bc0090ec910d60048736885f00ac73f433f851a0cfa18bc28b12e50c3e187828d062d1046149828d1469103e1c9802e880f02f44ab44038a620a9c2ae43fd885618e432085f505de170a0e8c1d103e10fee252871887f312c429f43c389ae12947314137816604da1ddc2a712cd0ee64e084311c8a26721d9c29b0526226a1d6c86b052e263a1d2c6390a810d9e1b3838907b6174a155c6390a8907ce0f982aa874318a427443999646135c58e438b89a2136c58f4377817e02f43e8437589a2136c4e84367871219a21b0c3d5079603dc1ff4359872a03f42ea43538b5618e21a2ce5b07510cfe1498a40863b0f6c1d4431b9d06262a18bc29314650c3e4b8828b13090c362238e410a890b962678b2083ef179c2a141cb83ee072a167c4d11cc50b3626b85f0858f18e437342b785262a8a0fac6390a7d07160fa81c4856300243a842ab90ce0a5c4c5427d92fa0a44434425b851a1f0210ac215053608f61468882843b134415b421592ea0a44431420d851a0a6c44041f990c20a444b841f785360a3444341f585260a6c146887a83e70a4c14d889683c7087c27241e18a5214b44b441c5838a0a5c145885883b7002436b41cd87b20f6c4d041cb92f60a4443341c590b60a444b541b193060a2c4b641a590ba0a444b64199884a1cc20bcc5310b2504be0bc85588017128400540eb81d604ba0bfc52309f505f625085ea82ef08642f74171841a0d120acc03b02b105be04f82b082c307640f5838f05aa04fa0aec293051a1c2a0a2c2990d61048614c86c082330a3c3674109815a00540158305118e0c0a07ac195087d03ce146828b0fcd03be1a9828b05222242076c2ed08f1030e05f87e907be1fd2053c7c70f8a0f7c3e74099836217dc6db408d8842070a044c4ad094e12c459e4083904e1294410407b93322b8c05f88a680c7127c25684ab1605012e57e85e915ed00e61c781a6806f063c074402188d600ba008c4250d21003e056825b0ad9002e295845b0e461502004c0550012002c007801100420c941938da88043015404680b716ca330c18e8cbf0f3a09f408440118042003c005801106420c9c01b837f007201540468782807301541b08da2802300841bf800f00aa0084005865700220d841c5401180aa2d940084021801e002c0108321064e00dc2288055011a155c3ce8da2806f01540fa8bd280430154007808d00162d942b3879d074900460468556801f003c0008063006e004406184570a46147c1ff401180c6002400781070c9e002c1938321004200dc05380b700220e141bf84f707fe11346e68de102fe0dd4051859b042613c4704401f884e04fa008c009001e041c0058327064200d40108037014e11042258dcd01460584076400f8042018c01b80090016003c0828039016e00441ff838d027e109c1bf40118112147c1f7844d085a195c1bf89fb0de2020a007c02100c600dc004800f00220ffc226801f085a27ea008c0b7012e0074008838d027e10a4213841b0376194c09b80850f31007e1f786f10cce195c33981470ce20bac2518d04801f018c01b800f07e619e2007c03707ae018c01085d10a8a18fc1428637001202dc31886670c9e029c005804b06660b3402182e7073a0bac33286710a42131433d8529001e04642b3400f9c2a072c0078e39003e15ac2af404187120e82010c03700160024020807b0f3a041c01083ad0112246a010c08903ea00840088305060210bc3f180828113073407a40838106022424580c3199d02263bb80bb0d31020e0618cd880f700dc03d83ef006e01ec2a3804105c6018c1eb805700aa199c1f9866d089a10b41ea8387074217d4307844680f7018c327804105c600dc1eb8009014e002c01080110cf201ec182830107fe03cc2a1863f0c6e0a1433d80830ede19cc186830f09520ccc01a808902fe05f43c6408981e211040fa804b01de167c2d3821d03ee030c1ab844b1b8637546e981cb080610d2041c06300f600dc0fa83ff085e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec1e847738a46152c3d146c588621f7a350c20905aa001218ac38d062919ce27983df0aed19a6318842107da179e02481408bbb13140b945c7885204fa2dfc55302c916e629b8669072a00ba10fc21f03c9054617484748297052c5f481531725052e0a8814b172d15be2b78d268aeb34ac6b6814d1af115be6ba814d1ad10bce17984ec8ac31e7c36381d50de9142e29183508933009c18144059a1a101468443a7802a0e9a234c8f108c30a3448744379aae042c65543a780560c0a0cfc19f158e20640ce889c833f067c464819b1075067e0d0819f0fa10e5e1d3839712810f7614d88e6874f09ec48b8673072e09dc4a04397872e24f42548928872f0e5c307893f096224a21cbc93b095e24a21cac469063212621b0c3610fba0f6c3ed436f928a25241ee87e086c30fa41f18942847b224c137823d10c50c462a58790849f18642fa847b049e0e9a168c36f05a20c4201cc41b00710d7e12f829f03ed0bee2b984ea85e716fc2a042b1820e041466c42258b7214fa0edc1cf03c900fe082803e832f02042b7413d8832177209cc4c70ae9030e05d80c2823f0dec0f540d5844a0272062c049060102d625f81f0815f179c37340978862392a00ec521097e007471481f104ea098c28b85110a32142c23286c103de1eb40648593090500763bd837b0ef60bec21584bf0aea08cc00e82f70eb2051c28b813f0196017c0ed802e80bf01b4039836c803b017c3bd823305f60ffc05a801d00aa025c07281bf056210dc00485ef015d02d602f877b04660bec21584bf0aea02d42b0814708ca38dc06283ff0c16251c06a802e818b12fc3bd842b016a158402f823305f60312075c0eb0d4103162ba814708ca1694036802f1c6e0ffc08f8280816b017c3bd823305f612fc2ba82f3018a118c05a411f81fa251a05ac50b0a2e02d41ff828101fa1dca062c05f018a1dec21584bf0aea0bec11982f3016a0e5c09e83570301031625f85750ef60bec119805f05e602d41ff8521018a14dc06a8395004639fc1e780f5000a147438c8280818b12fc2ba877b05f608cc02f82f3016a0ffc06280d581fa0a02062c395050214ec3b940b5805e171c037806d01261b1202fc77b085612fc02f82f701a9017e11981db0ef60bec21584bf0aea017c0a385170a22146423280b5023e00bc0378073012600f40cb40b5897e017c0a384650a32145c2ba877b05f610ac2d2806d005e031405a84bf028e0bec09c84650ac238dc21f8360823f031409e80b480bf1dec215811f00bd06a614384050e35047e03780730c1201b401181a9023e059a02fc77b05f612fc2ba82f3005e03142158461072e04f402f835f02d111863bd84bf04661484230826b08560ad4002855685f712fc17d81728eb3119417a81468e930a4c3a4466f8cde0f941f486628cdf19bc1f587588f0706d42c2478185461fe23bdc37f097e14840f885110d811dde0ca82b88caf0a4c2f245af85fa195a068c4290b4e03442d741d183a207923b7c1831c35171e02480e481ef171c56c40b581ee02d2113c207044e0792233c16b02ce0324233468f851623822eec43904e5119e037802e86c3145c28584670bba0f54054836088c3118473f4661854e0a8c47b45dd8bba1a3a059c18b01660402057c7770cc1001e003816702d601bc3b780af1dea012400282d5005d1d7e3af8a4b07be29823afc3db0ebd1de6147828d11e91dde3ba8d791972042c6ae47758eea330c0888d948eeb04140838cd48ee738dc1e8476f805a00a47478209841200122e3ca93054228ba1b0c50b0a2e0d842e3802e834f07ac0c0413b8276069a36bc5390e3214722f4c6d70bd11da615189e28ecb0b4c398475f87ca291a3a8c1f10a32119423381ef0e7f03240174737925a0f6c49547318482090c017465785ea195a38cc2450e310ef602383bc8e4724dc4a483d912891b2e1c886ca8e33091c01747098e12206c1f48ae08e130f8c1ed881c8a8714a42a140778a5201da32bc0db0df917a652082a91409178e2f485e30cae2c5a382ca43051a264237ec67503de090401741a982d605a40d48e1a8bbb17741ff45e58bca2a8c55b83d9158917962f283df07b62a6237dc2a110191bc651982a913f11b5e15382a313e5175607f85d48adf10ac2b746cb883e05ea362c1bf02c50b3615182cc8d8310942ab46b18fd61a661f589948d2b1a541ef83e30fb11a5649583eb0fb51a4634883df07c6208a348cae707d620c2338c0230ce11a3629b849489070f4424183ca8d07117437d467f8a5214b4516467b83ce0cd425e466d8cda277225bc45d096d19e62518b508cef174c29f46738526239a338c01301ca169a1d0c619074119b625689a08cd714dc28e802188d20082334c46b09310e1e171838688db0bc409f41f78a5207da076c2ed08da03b2333c4af153119961f782ae8973117425c44fd86ea133c4ea44f7853224ba24dc49b052613da24dc4fd13111206240849a8cbb02dc1d445439c32150a32bc3e715d5194e26885828ca30a54496464f81ae07ba043c0870c97011c0b4463b8672192a1fdc5870b7e0fea30ec463029d183e25f895a8bfb12fc0b94087810e05a21dac0fb076917de26884e88be7005c01683008bd317a42f145ef87b60f7c1f1881c8bd70a6449b45e987ba0f8457a45e58bca2aba0e6c1cd1342) (q (ReplayFast.packedGroup 6 0x3e4082826d0239041613687ae807b03e401e81050916186c3a1828b0e49041604a809300e201bc6718ccb057a339430d82870e1a1be4153873481f302544ac84968187186c3a440c18e421cac2568710807b0304061803d0f6903ae1438cf8807b01c467880731a1212d4688879f012a00f4272837b0ee203e43b382e919fd030e13d826d090a01c46788ce911fa17047628cdf00e233c40e4806f199a01b46528095012607fc0b886e48183024c01380230026030c08e80eb02260304251827b04fe09dc13681011982198c0828cd30dbe06fa082c023002604140868cb50c56342a060c0950126008c13d827f04da04043808cc1018233a2089c1130eba127c3b140eb99fe03ac2398cde81d703ac3ae81138946129c3cd40eb80e601b46528d0919fe0d34094806f199a024c260805f083a10ac0898329094603ac34b827b04fe053476d8cd2822701bc666875502261a2a094c76d09461d3a08ec79f09461d9a07cc02700261dc418383390c3e1e1a01ec79f0252024c0398027002601bc07c803d087e107430f8771060e1df41768cfe81f301bc6668073080a1e1c1c8813081871ebc04a8093004609b43818ce904f609fc0808cc10183096437240bf898a151a05ec5770e0d01ee257867280b7131c2d6403f810a081a01dc2ed0e0d00d601f8521006a00ec1cf839b00b602f403d83df103e00ec01f8035073e0e6c02d80bd00f60f7c414803b007e00d41cf839b00b602f403d8529049e0e9203dc51f0a46175c28f883900f61484291837b05fe31c203dc51f10961484420805b1092093c31484e909a2211a030c35b0701016e0c4852500870f7c1f187e8807700d428f85230a4a00ec3f58699137100ee01d80350a3e148c021883507ca206a021c51f0076148c1f383e915d500ee01d8523006a147c58b882d07d61c2201dc043006a00fc05b803b0a460a643ed805b0f060a4c408405b8a46206c290882f010220ac17f82e918e100ee08a803a80ab06d422c4043806a148c28f804300aa016c05f80a680b70154292851f01861ef202ac51f0a4a0f8c05e80bb10d5010e01a85230a4a1e54021829b0d61010e3ca85230f8e0fac450403584f200ec01a803f00860cac6384043807600d401f85230a4a31c41cf8042806b015401a83d709fe141402d811d1c620f3a02dc5230a420bfc1b2834b05c6040c030832500f6016c6088ba10af63b340ac407b816e154c1eb8125079211641c240618a46148417f8365016e154c0b583d7024a0d5c1a581030a3e14942828061018215e42bd8e9b1d9a01ec1e4879108b205ec0e6813701f2052c1ed88a080f706b40ac807a835b2e841688ba481f32b8405f88a480b71484291806100b60c9404f8c6701f22e82021c99505262a5201dc03f171100d62908523006a00ec0218b7b16ba03e61b282fe80bb0d9402e407b98220b4460a405584f201ec01f83d71da6015407c80a5030b154c0d7843b08b103e6290852300de01c40098027060a31c45ff8c5318c20e7c14387168183147c291852515d6268405f88ac8153061402a809c80f7149428f8523039a09e432b403f807e0adc292851f0a460734146875e807f00fc03d83d701520c8c19480f8815300fc03d83d700aa154c29180a9073e1d4c0d680c108b106b60d780a4815302a407c4113825a1c4207cc52109fe148c282837b05fe319c07c844f023a0f3a07cc0b70aa611641e481248153015427f850506160f4407d80f90152029201fc2b700f60f5c02a84ff0a4614143c982cb0e1200fc18583cb018310ec052403f856e0b2c3c9807b07ae148c292803f073e206c4ca8113022a02e44508b6b00aa08ac0d6403f8f2601ec1eb85210a460dec17f8c67007e044c1978c0c807f0adc291852100f60dec17f82cb0f260f5c2a985250fd2206c0608b7b00c215e474a832f08b230341e4803f17a50cbe02a818501490b2e290852307be1e8a15bc07b0a42147c29182b7065e0ca41ec82cb0bc50f6632183d7016e01543c880a485970dec17f8b7a856f147c291852515d6268405e882704f20ada03dc0b70a3e14943cb807b05960f644d080bf115a0e1428f8525134206cc2c2838106b60d940cb85ea87b301ec1658797016e148428f852507b210244e58b35017e23440d9858507020d6c1b281970ad5102616580b70a3e149425689dd166e02fc46e81b30b0a0e041ad8365032e166a165c5210a3e148c3ce407b8a42148c03d8799095e12c458c407b8f2e0f5c05b85210a4614941cd83df07b60b2c578807b133206cc2c2838106b60d940cb84f6859702dc2a985030a4a0ecc255817d017e22ac57981b308b216fc585842d0872049c577840905961a3432684cd0fbd1e5e29087970f4e0f7c1f188250956207a3d3c5210a461e643d1c3eb095e20ba3ccc5210a462b8c2558ae88f2f148428f85230f2e1e643cecb1b164e12b45754799817a06223cbc5210a3e210442484ad104d062628f85250fea0f844d0418589fe14140c48185079d1e5628f85230a4a26e441a80b911811e4e05b85530a4614942d386248f2313fc28280f9079e06240924643816e154c28f85230a4a169c321877c80ab13fc282805500ae0f423c7c4cf09d10b7e29182de806f00dc0bd4415802e10523c4c4c703e10b1e17384af058d1e16476897903d2273a3bdc38d0a76) (ReplayFast.packedGroup 6 0x9d4029803d006614f400e861b045e11fa029c0790066014c257861b0e7101e603c828b052a1ab2027c0db009d01e6117803c80a71c8401e80e5051e1aea01ec03d00a6192405586c280a7192401984b100a60a3c3884053806612c4359404f8852169a01ec03d006612bc258879a807b00cc3b184ab0eb9006e01e801b00661914395403d809e01b4037805302c600f4324863480a700f400d80530c920a3c3614053852200f405c804f006601b4011801300de12c4252805301c2185c324895b051e1afa029c6db01b61a2a01ec01b0066030401e84ab00a60a4434f405380360304027806d00de014a01ec01b0182013c036806f007a1a5c029c61702960a3c029403d80360a44060401b8132006c07c80e505161ab200dc099003609bc14a8744803701e4009804f00da009400d80270132119c215806f02c6036c01e80b7006603ac076828f01d601e40278099006603e4036806f02c602dc01e80db0026009400d802708ce10ac14580ec81f3039408240ed8026009c183807300e21c5c32d871b0e2a1c841f182ed01da0ce46f581fd01ca1ab2075c0790026013c03680250036009c04c846708561094037816301b600f405b803301d61c5c38d871d0e2a0ce41b3873481d701e4009804f00da009400d80270132119c2158649084a01bc0b180db007a02dc019828f0d6e0e5c35c86b506720d9c3644099809e0edc03cc04f017201e404c868101d61b54118829d0d4d03ae30f86e10cb21b440cd82bf007a04343094099809e01e401e861b01d6026413180f8821b00f404a809300da01bc05d8d61050e0ae430040f9807a025404982b30c0e045439a803d012a024c15986110c0d02660278079007a0264075c61b0d12184c38680e5020a07a43a2407980f203e4072810501d60a3c343410584de1aba07cc0eb01330a2c3434079813202e402780230026037c37186810dba1bac19c807881d70a5c14e82910c0a1c3204cc0990d160a44388409980660dec337804f0a7a12a425780990d2e0a44390409989820dec0368023002601bc08280e107fe0264307869c813302642ba40b9853602e203cc07300da01bc03c80f91b6a054c69c40b98172013c036806f01d6058c08640eb8496013c011801301d5043614982990d1208c433e40f980e601b403780791ad502e601980b9096203e414d868a820b109c17b805e81f3092c02783b681d70edc06f40b9809e092c14d83b70d3d013e019804f017203ac07c81050ec612a43d484630f120a643614105817203e4019879b095e1d8a07cc04f017203ac01984ab096212943ae876108c61e2414c86b281d700cc37784b10db502e630d804f01720396036807108f902e62d48299052a1b52027c04f0126186c0dc81bf084a169c06d80eb016e02e4072828f045e1aba075c04f0c36024c0df81b9084a169c05b80db017203ac14580330e7a12ac3a340eb809e024c30d81b9037e10942d380db0c9202dc05c811d01cb013c30d8093037e06e421285a7016e036c14580b980661cd438b865b055a1c6a055c28f0e55014e01986c309561aea027c093009e01bc09e81ba809f107c305403d8c3e006c03680270046004c01280e101ca107c2334033807a00cc0138e3700a6013c009809304f609fc0df806d00de058c011834107de1d5a027c27f0a66013c050c3ef0a91013e136827b012a024c15d805304f6004c01180e10a6609dc31281130126040431681bd004e00cc28f807300da0094037824906820efc1e0851d0262013c055859301420c14082810c815701cc0378d731af635840d48d768143025404982b9037a01bc0cf80a11ace02e409482a30cb5028607580f8809f01cc036806f196e32ac6568c9d195232ec65883710142053402780ab025d044e04981bd00e2184c6b886550d12068434940f9829a1a1a029c40100a5030e2648e1e80a703e431386a305221cba019c03304ee00f6397803d045a180a01ec6230e5d00ce01e803301861bd2019c27b006609b413f81130126008c080806d002601bc06f81b900a604a609481070222364205cc65f0daa024c011801300de037c0dc8689017204a621b8d60822b0a8c15386f880670fdc0198113876e09ec0498401037d00ce13d80930372004c01180df012600cc312811304da0402089c3ef022604543ba411380da01bc029c655026e0c9c33140338026008c06f807300da01bc089813700f200cc14d8658806709ec193873900da066c68e809f0066014c2458d6e82271a0413d82930d1103ae0758287022503ae03886131ae203ac6ac411380da17ec6b98d5b01d7042c32a403d822603ac04a8071007a09a4119822d0f6a1ebc39784e30f6e1b1c0f484cf19e900f608980eb007a09b43da87af025208bc363872f03d201c467884870b0233d2094c09500da01c43238234822703ac297803c81d700f4075861b08c61e2404a860f046903ae036807102b2186c0898171025206240d681ff0d521ab407586ae835b337c2458cda831333c42458ce282e3044c03887250e061d0c3d286bf03d20a8467741598c9200f20a5c06d00e2081a09bc8750add04a6652848b194503ae07582a109163392075c07100de33c40758ccc823b0a3c3574113812a024c30d82b2821b01b403781630e021a5c30a8720820b347c2398d2481f3180c397403d807a))) (q (ReplayFast.packedGroup 6 0x29342558a52880b23ec0618872880709c440243fb8992020410343f985162a842558aa28557157c15543f7851a26621faca53051e24d21f9c3f3051e0a2c48a43f392060a5451843e787ce291a1ecc3d914990f9e1458a9487b30a2c54d43c38ede05aa1ddc00901ae1cfa1d0c3f9096215c2004c3a1001209bc3c543b9885a01521d9c0db0b6a146c2e343a588361782096c4a50a56133c09643a1886a0024145870e873f130c2d0439b8092192a1cbc09f1bf50e566fd8df7096a379a1bbca8f095a29521b8c57f168611245aa436f898a256a1b3c28d15050a8e148828d10d5082e14d89c88393072410581ec821f043c151888c86c3226470b840285a30f7c1ed892c826704cc445828f10ad027e168809e86b7146c2da43538a1e146424a4351810213242d241518946116c0a8434d8142295a1a5c01309310d0621d810486732a5c2578aba866738dc4a3410f821e0a8e151889d055221c2197c38d06110ca61d9866c85470a8c1508878834335f41588d98833706840cd8882864b2b341458a7a82630f142be8272825f04bc098431b94720a5c442427d84fa0a3414d8888862312ac2588a4d0522229a10fc5190a1e145428d81cf043e125205fc0bf03010c2e291877e818f031c069802e81a3013c06841fb89920c4209bc1fb026d0c1e213846c830b0fd40c242d987e21dea163c537072909fe20d85bc844f0e34334418b831639ba0d4c4c3044d032e06c80cb0041058e1a985448003000418d40f387de003a06ac4c305bd000616c827b13b2058c0d4886704fe275c4ed8001137a0e4407986e90dd60352000c52900020ee2112c2a9078506a60a481ca82c710b44ed8529000227040b187f107ee27640d480011382276c7218e4e82c7058c112827f84620b62112c0011382262c4ed822513b214d4136854907760f5c306422583420fa42228e4e83530f944ce416393ae00044e0899d1c8a276413d898b000227044ed826d04fe0eec3f883e70c190006000840113b1000600089da825b15c42a04001800216dc096842d0dd21bac3c6897b0546262c14788ef08760352096c9db0002275c0b189d9025a0f5c0d486e703e718fc0dbc57309d906a600082c702c70fcc096ce831316058c0db87f10002275c4ed812d139e0c1c1fd412d836e3a0c4c5805510ce06a44ed81f30fe2219c294830b138e0894291812d071a05040468049064706ec18142258a52219c3f889b501c60f8c05d86e7177e0894096863909f226ac30c82588617108420c89b5137a0f8c1c480bb044906a600089d704f606a44ec41f3823a123a02ac42500a906de0f983f5036e1162163c5b713b107ce0f98279131507ce212829710cd04b60968867053a155c26488ee835312ac0d4829d03e506de0d981b683e723bc08e89c6836f06dc0f9400192f60a2c4c5800102c709ec4ec4001800210940e540018396276c29e899d02c600740da89c708b212bc1eb86e70c7e0a14185853d133a00744e3837b13560ba41638333136a0004285430b89860b62183c3eb133904b6433854b0a0225ec09689bc82c710ec37586e90b760dec4d58163136a0c1c20088ef133a27644ed82c7053a271c00e886682c7148c183844b02c604ac1a84307933a10044ec83eb07be1fc44da8e490395058e18389db097e271c26188ef098226ac2aa84390876267420089d906160a744338163064626d41ef82c686471ca4157430b87ae0fb416389b4860f130c24084c311de06d414e886685b323bc147897a85a30b445a884db16a90b4626884d71699027e5a98b5b099e2d62026c065009a027c43b42cb887a03ca15ec4d107421c1a15dc42702810ae6135826301c5064e14688e482370f4405684828203116c12c400f871a0abc0a08049060600ac16c82d505a60f2c1e8819302363bc4080800f000a05fa15bc28d1221063e277855680eb01d4428828b109d01d614a807482670a74148891080af015c3b240bf826a04cc0c7817a805b00a401685f3017e0c12159c99305da2652156c0d701920082143c049086509a626884b8837b0a841548aa48127024c0de40b18162103a044c4c30ee500de01b8608810b0114042404b8096022413484af09522cea134c089168e11bc044867882c7130c0b142518c321734128847684b30bb423a424985f2007a0feca4905162a5a0ddc02b0032037a0dcc35b03b106be0c78e1a835b130c26483808353273c25289d6833f133c25384e882fb131c0a3407d89fe01f208ec4c712b502e605c811d054e0aa44014063843613c411a404b809605f40318b0883130e04719838108460e120b8c3570b39000e00183d482c7130434d41598bc6054e38485ef07d60f94416414d8f8e1f241ed87ce827b1c14145840a827724941458910826f03b4147829512d504c65108acf054229fa097c12f13fe0aa451c412f854e0a8c4f54129825223e448082a9124d04a633088ff0542244a08ec0b90df6206208ac7e705361f0a05cc0b9100103de2f480f682270a2c482410d86c20dba082c0ff01f314ec1e740f3883e04ea076c29305320a3448040eb81e6200c14987e481830304244848b190103066218487186d02e63c087fa81570ddc2ac886c81430a9c3b44099942a29ac1508ab880f314d40504053852e0a2c43e403d852a0a5c4294033953a0a2c527401b8036) (q (ReplayFast.packedGroup 6 0xa24294813501d201dc1a98497059e047c2b48339080e0c440c64077852603a40fd826b026a0a2472786371c2a14a41638539003613342ae8077053e10b410481050672101c0c68523071a089c1f6832f093e13e408483ce831b2a542578ab0820b047c2b440e9851209ac29c853d00360a84082868d06a6125c167818f07fe0f1c12f829f03ee10c419c803904fe063416d83570422032c074418f8a7207ec0828353092e0b3c15740978a52025a09ac815095e203a082c2a103f609ac72786371c2a14f426680770d8a10b419c810507fe063c09a41058722137c00d810501390c461f682ae85f70c0c19742cf885a0f241af42af8d1a145c00d8105014904d61c68523058e006c2a5803904fe12440f583590baa138c2268134831f1454291841b031d0aae23c8988854b25b425789768543199c5604289954a12bc56741fb84ca07ec25584af0a7a2a84145840884e70a4c55042718536235212cc25905260a2c4be4259947e0a344c6425193320a34526424b819a00ba0fec1fd10ca0a3444241fb84c6092c0fd89c88497098c258853d07ee102211dc293051625da11cc977051e23aa105c20b147108de5658255159d082e146898883fb0a4414d897683f70a3453d41ed8416233a0ebc9f7052625920dec1bd13ed071e05884fa837b0a5c439419d818e2954093826f086d049e23380c7833a031c1488126833b00c4063887d04de103a0bcc2e302930fb41974127853609bc4b640c78062014a04bc4311cad00c604b82330061025e01880c7012d023606d835b0119031e0d8852f0a2a16d204bc097018e049c0ce828b0362179454c8179085a10c454b841f04e60e4436582750291067601882b5084a0fcc0d8839f0a96156c002412780620ad405080c7024e10f452581f7085a10c4524841f072209cc365814904ea06c20a4c3ff01660f4c1a383190549049e0d8842507e6130c02c85a0818f295c1458aa4815f02042158166812f27dc14589e2806300c402aca5505160a3422c8aa2806300c402a840a80c306742234055806209bc02940318062064c11681b0806301542148061018e05240de828b051e00c41eb858c806300c41378aa080630aa411d804f01b6092c25586e71cc602bc16786390c6e136421686190b9e385404b81fb071e00e413f85c7024e0b54171828908f607bc0e381ed096a172c01881d683f709bc54b4097812e17641378a98837b01540638a53081214141eb840304de02820a4c0db08522bec52682a9055e0f5c2a184d115f1031e52b828b04de2a92030c9e305160a344fb826f12c9015603080c700c206c402a840f051a268c4cc899f12ca0ca41548149059e00020a4c3d7069a073202ac061032606c45268a4714a6278c4b68a57081214c414d82390c7a21f431c8637029229240de83d700aa1d7a0dec62103ea16ac52282e3032e0cd452884d1096d05262ff8389041e093c23882e305da094412c8a4480c3018421d8061062201841ec83b900a607f40a48291114222ac0de83d707b60f8c45280a7083210e419b41bd85520b3c454414980a629345238a5310fa0fe4155829d148a07ec48140cf89a20bea030c06114aa0a2c1378aa280ab10e402a406180c209bc0de406183fa103414580cf07ae0524030839d05520d3413a815880c31794030823682932bb455283e304e220a2067c28f019e10740a48a0b15d20aa41678ae6829314a4147854b0a4a07d40a482a1126a030c56e42a185521b9c31c85ab051e152c29282cf0ada030c49941498292152c20282a0883b2bec50682a9059e2be2067caff16162bb449c82ab03f62b7a030c1b3019e15a40308584881b295c529865314a1100e1678a5086231024188843287f3291c1f1840287cf108c3a043d994ae0a4445743b9883a278a1d1ca0b07c61ff212cc0b704b10e7650583e304e21ff21a6c3b90f1907f613781fc84b310ac20641fd80a606f40fe8275046f0f9c11b83e308cd08de285880e83fb0fcc05082b51bf209d41ff84251bae0f641f384670a8a07f431c80b70c3216ac0f78471073a08dc12186330786020412c41fd8a8a18e42fa83a303f90a865058a11055628220dec40907f20f62050c0a113ee02840de8a3081430d3415080a1142514ce0e781de887710ec52a441d852221ca0c9c193083914be1f980d500a5142e14588048817103c205446d84460272029c05308da28c21e1c3c302d11416214858c883b1074481446788ce2952204c40914a9031e21b8a548013002406340cb8012032a052c0090149140600486fc805b002401640b1801202c2010c009004113e6004866a855b0024156408b8012022a27bc0090dad13be00485c489c700242dc44b980121d4225ac0090e61128e00485ae893f002438c4499801217b20bbc00902ed123e00485ba84430024110409d80120272017c009005d121e14b88a8807b00f4447829d12291216242888f0536260a242c293052e2172240caa308fb0a5c456447785da227a236c28b0522223a233c28b1545096627a852d04b2282222cc26f13410aae25582aa88a3033c2c8444989f209620fac55f03e911161f182aa8817102c43e443d8ebe295221dc291115910de14689a0881b02040cb8169066a103221ac293133110ce14888aa83270a3c0c9441d853225b2207c28d08a1102e14d896c8813) (ReplayFast.packedGroup 6 0x20441f58a94829f00c403a4003806201d42ec81b70106098c09b852d0a7e18e40ef81fb08c6000c0a741df84c611bc15341b78542044e14a8112806300c40cdc22f0709054e117837c82530a2c0ff870714e61724404411f8c7e06dc11784d4818f07dc1f582970516066c18688828063098c08e853d045e0c04063811f025200c4145808303be054c4fc821d157104a629e812900630f7c01841298a7a201c1f58030823f031c180822f04c6047408f812913fe2b3429688990c6e385411b41298106098c183811d02510c1e31c853f0dce14b4503411f818e0c041178263023a020c14585450c7218dc70a830714f227ac53d852d023d0c1e131811d010604a609482a78a7a0a9a094c08303be04a40a940c7860203bc06383e303ef07dc14b828b0f81031e077811d0422098c041853d0a8a031c31c430184c6047429b8631071a19d406e83ed02360ad4197831906061a84264814b00ad0b6e3e1829d0fad0a9e35e803083ff0a2c53a85c91015031e35e80c683ef1f0c148880283d7013c25141e583ca24841478a3c83cb0a54145890c83bf29941458ab28213042451e8291112d054e533828b156904a60948ab906aa27e2094c28b14d60d1c4f2411f825e08dc12a81f682130a5c1458886818b006403f80490b4902ce6fa8cfd064237ca043c20704460792037c51b04a6047a01bc1eb006d000e4ad84c50aaa15342928537010e01bc059800305a61daa001c5f303be38fc04180c5060207bc023851b07860424094800305b615a2094c2b50a7a054c1ff8ddb1bf237b46a981ff02510a1e1ef83eb106d089e17582e914b10336292838d0c62089c06684f88133026437882a705162792124c525050e07ba120c54b0c160e4427c40578a4a015c27c411f860e090408f824909690d56296853f069b033c31f4237825e08da18dc9b7051a299a108c31b051608421a3c4d106c10cde5a08b3b16920cce26d83608653134459f4311937e0f6c4d942af855e25da17dc28d052628ea13fc52d0a56287203bc07704fd0bde3bc835485530d34147828d11bd08e61998238826f04dc14a828b11ed04de4f0828f11f103b607681370d1e238a150c919051e28ca11dc3e3117906761768aac810714f400d819d04760bdc02582a105f614b418884c702721e2471482750a321194171808303de02dc08f82a907c60d12188c19d05ee0a8418884a507e90c46498828f06210a860ce82f70a7a012c11d8033003612c42548a250542131c09c87891c5209d428c846505c6210c0f783eb113202dc08f863908262c7a150c2f7033a12c42548953051e0a8217bc32905ee0d1a194c23b05ee08bc137803c85ef08ec117801b05ee0ca425f84b9016a14643274329895e0674254822f12960a3c53b42f784760a96137807484e70bdc2ee423b833a0a941af8337065208b411d84a504e508ee0ce823a868f14f400e834686bf067425884a9066e274414682a0866f08bc152c2a503250c4615084a5149d0bee0198a0f094a2842154cae5094a2ba2152c19d09520bec188419d833a047419b419d854a0aa4019853d033a0d7c1ce836686bf0e6c1af439d8036128c30e439b84de0d9e152819286bf0a9401e4337854a0d1a192c4c90ac90a96192811d066e0a941cd433784de12c415282ca864b0a9425884af064a0a9425884af14f60a9425884af066d0a96117860f0549041631881050632046a152c36704de0a92154c2a9023a0d7c1ce83f286bf0e741af839b89620ee2043c39b010e094c27343b987720a2c14a890e8773248c1478a3e873b09bc1ce439f854e09521cec19306be12c416540bf883202fa1afc60f05510d4e1a9828f05220a34426435386a6238414d884e86a70a7414c8858869b258414c88f6866f09bc14689c885530e7c15480330a7a0d7c0ce8275066d0aa61a682a906be2bfc258822f16910aa6019853d033a0d7c1cf853709620e740198a1f003629ec1548543099a0d4c24a81ef04de0ab426a439f869a00cc29e835f045e067425889c9052608b4566439d845e0d320fdc1fb1ca10d361a6826f006614f40638367895e3944019853d018e12bc0fdc29503f50d7e01983598a7a12bc0ce434d806614f4152819c868f00cc19cc53d018d0cde1f583df105d0a96257833311d60a3c1524333851a0a6448442af85162622150ca830952294a041c08310490a2613280ec80670a24150803304c60abc194c329094a170a144c333096212941508033055e0a22199c33309520a841468a5286670a841b382a1055e00ca194c9d10952267a188c8ed051e25e217dc299051a242a165c2cb059f23c4147897c85970a6423042af8b32086c27242ab823e1402150c22f006614f400e826304ca11fa14fc46506650a261468a4e84770a4c54e420b8476082a13fc91f051e28ea125c2970f950846148889484130a6c44241fb851e28e20fbc28b14fd00ce01981f705260a2c131897683ef099451c828d04c6262203bc28b052a242a019c077095e12841328032831f0e341ea418d87220b2a01bc38f083600da09ac5230a960e3c28e407580ea0a5c14e82911201047e06e824a82130eec0b54105844e0bea074c5e7038501de132826300ee0aac14582a480ef07ec13582c700ee0f5c149813507d20f8c150818d044e1b7c197407783f609ac16385390526)))) (q (q (ReplayFast.packedGroup 6 0xc07b41bd896212bc41f41b7813608d20d9c4cf065103d60c880f507a906360c6809c821304244ae41a785ba0f420d0c94f051e29f20c0c94f095a25720b8c37714f9053e71e842f090501be3d683ff00de07ba09bc1a10222042c6af412d928a0f843f041298562331a08fc46b092e078c0e94113909212b442040e180920c1200cc02b00320382084c28f151d03be26788d8818f13bc24f817e816b05240b88568807b0e3c01e82d5030100862cb802109ed02861fd821703b5010e14680008007010c00180b505160a4c4b04003818e07940638109000609d405080c71da902860638003022603bc050845281df031c56a80ef15a614b4041811f0a8218fc2b9811d0b0e2b4208fc0c7000639245598aa9159609d417680c70a5a020c00085410c72186408ac449049d044e063808301de2b4c0018e4915662b0c1ed852d03e614fa077c0c70a5a000c041853d1c922acc077837b003a2aa45658a9f07be07d2077c0c70006392455987450a5a020c56183db0a7e03bc554808107fa0e2455e818d091d03be29680c70a7a020c0018e4915662b0c1ed81f5003a2b2a063c00304ea02dc041852d018e1502072c3f109b9031e12c834d027902f622e8237097502de11780ec814f0634072848e814306cc228408d8a7a007203bc0950469014e22e8475070e083a021c275000500f61c781a6800700f40018691007a014c40b800307ae010c14b87cc80a701dc00183eb007a121c0294077807a000c1f1807707d62b9a03bc00307d600f41eb850500020a4c029c03d153d010e2828ed4807b010c01e800300a61ffc1ef87fc80a700f402187fb00a60a5c3df4053808600f400187fb07ae14142d840438086000c1f5803d0379010e00183eb007a0e8c00183d7007a0fac28281d6807b010c01e81f7000500f601e80430006014c10e83d70a0a0a5414987d280a7010c01e87d700060f5c14c87e70a0a0b6a01ec04300060f5c1f583e900a60a2c3288293007a02344b6405380060fac0218915051e28c2021c0030a7a010c029807701420a5c05340a18006077c03bc07703fe028402980430a5a020c05b85410c7218640a482e30e0e092a05bc0a100a614b404180c68143014c0218003017a0a5c3e483e50f89014e00183eb0086014a03bc0770086045414b82930f7901de00183eb090a010e296800307ae020c29e80430a0a01dc2a086371c2a0284077801d016e0f7c412839f105103be05080770a5a020c2a086371c2a000c1eb80430a0a08bc19c83df016f20dc1cf8832814301dc29680830a8218dc70a853d00060f5c021850507d60f8c05b801d15d20e7c576407780060f5c021850503bd010e00180a101de01dc08980430fd5044e14980a080ef14b404185410c6e385429e8113052601dc3f7801d0fe60e7c3fb4077810601da089c2930ba21fb2077c00307d606c2050c0a101d5031e03b8814817b204c1f2880e8143000c1f5853d0a5a020c05b801d0a8214b431b8e151542028412a8aa4816f000c1f5833880ef05e425d400380ee02f405b80830a8a18dc70a80c70006288c5148a0114560b344f740c780ee16cc05ec0b7054e000c03b80830ba619dc31f8573017a0a8414589ed13e2133c1d040bd940617dc50340b780ee08bc09b40b592c60a344f04077817a01dc05a80830a5a14fc31b8e15016e000c1458a8d151227d454040bd816a01dc56980b700062b4456a8225147902de03b800100ee30aa05ac077045e079203bc0b500ee01d205ac0b5017a131c153852d00ee1e24714851905c607bc05b834501dd02d605e81ff054d01de05a80bd054e000c0f883b9025a01da05ac0bd097e031c44c86390bea047c71480b505c6146432e81ee818f02f429e80c70252047c0a78112825302f425f811f029e02d439d821e823f14f405e80ed018f07c414040bd818e02f40fd40c78106031c44c863f0ae602f408f8003045e0cdc1a3878f167d047e05e80c705260aba063c0bd0416000c56480830a5a14fc31b8e15159e136c09785f080f701ec19c40bd817a14b4041853f0c7218642798338817b031c0db80c701de0a9c06380030106047c09480bd0516298a05ec8990c72188429680bd053e0a2c113412995ca0ccc576411f8a5a2ac422e853f0c721864310870705c60aaa063c2a7018e01d4041852d018e14fc31c861907660b8c38381fa818f031c108811f010614b429f864105de18e430c83b30bb20b8c09440c78106047c296853f0c72186438382e302920ecc0638338823f020c296853f0c7e15cc001811f159208bc3c78acc823f020c29f86390c321c1c17183b3023d0aae0868aa70d062a52082c537071a0fb408242a78a7a0a02150ca0f025a28420f8c649098e07c410fc519043d0a7e22e80bd046f0b8c086421f8c9e12e210ec297052a1eea0ffc649098e1d6409c817305fa0aaa0f5c463053d00b6283821e804b0094016414f83d60eca003c54f000d03ce29a80f2805b005c016403180621c8a086c3fb0cf6065a018c73705a20f944a1400384ea14f40188003029e0f5c03a8505021a06dc14a828f07b628da0a7c263006204dc29680310006053c04181e503fe06dc1f9867303f60dbc307837c83ff098c06d835b026e171c29682e3017a07ac0fd40038062000c0a785d903ef1a5414a81df83be0f8c1ef880e83bf) (q (ReplayFast.packedGroup 6 0x20c016800b057e0a6c11e853d00e6006404a85450c7217d401b8727117e22d418e82e701c100de29e800b053601cc2a28639057e08f401b80990212230a01bc0950536151432082ef0c7e0a1431c833b0c3200dc458810f114100de2a2863902c61af4070402d810600640f08019001602542a0864105de00b44df83110fde0184432402d8032013a005c265003200dc1198095001604ac01689c8806f002c04a8358801709e401b800b012a041201bc279006d013e08f81f903ea044a01bc019012a07f401b828d053602e4097820d009e21fa01bc0190226045422281f88017044413c8019012a015c0a880370ba6150431c8621020e0a6c00588cd119622d431d88c480170a6c2e985410c72186431b842107ae002c029862e8017234c0bc800a820f006400080570466174c2a0863f0ae6041a0a8c11104f2006408f812f841a0f8c096411f822a0f8c0fc4057803208cc04a867f0a8218e402b81ec822300641198095022209fc29f863f0ae607b408f829b11961e3c466411f8a7e18fc2b989c50f1e0002088c233012a00642a2863900ae151431f85730c72186400c811f0536044419c4053849a014a088c111033e1a0c45b411191b60444469411f8a8a18fc2b986390c3200042fb812e820f047c08340578c32054414d88d500ae22e20a8c9d100ae26b20a6c2290c36027209dc1c301d20c8c0a04137804e063201ec41b007904ce2a58e3d000a08641618776825f26bc4ea8151134503de14d828d1119017e1468a60806f10841c7803700be03da084c619021104b614d825a82570a341044129812e269a093c61900021a0c2fb899e823f17dc13e41158f7a0a443f2411390be0a444b7410f82a2043a088c4d709d1043e1f2844305d21a0c218834f067a0cc2084c2ed022900c629e81cd053200c2083c78f13a9031e17e82f5018d02fe05f8000817702ec00040f7806e0e9206ec0190551036e00c80ec812b02541c040bf853202fa06bc28f12e5033600c82ca81930bdc2fb890c812b023404a40c3851a241a05fc28d121902ee4db8653137502e614d828d10dd00de0dd8036812b025411680b08167006413e40a18142217a058c01906a502b62fb800081430a741ee4099853622ea04ac019038901d61438aed07c620a2020c3df008100360068ec7039101ce0a683e904750066131801880e310ac1a8406f808e021a02fc161074e02fa02ec02f016202b41e74059804e0c1402f405782a20ce2027c52d03e900b625883388033006413b826f000608bc05d402588420c2407483cc803309dc137800303ee09bc00c8277004a07c4016402584de0ad413b800301ee015c270809f004a013c23e84a71bf50096001802480af006413b826f023a04ca027c003052e235a016c0030175009652082911135006613b826f0172013c00c85d9004a09dc137800301ee0ad402c802d0a6e0922016c525009e0064012802d04de09dc00180f7056a016417f84250b4e090c02b82c70969015e212804707860d742b4402580321494012802d03de146c28a850f01420e02016c01904ee09bc292825301ae000c15a807301ee016415681c703a6078c346402580320ecc027827504ee09bc2928003004a0ad409380f700b2030c08981db08ae159c2c283690995009600c826f00060ecc13a82770a4a094c06b80c9056a049c04a80f700b2030c059811303b60efc27c4019804a01740378099003200b40f74019804a0174037809900e2006433a810904ee09bc12980dd07560ad407b807500b2015a04cc20706c60e0203ac11f0406021a037c04f00320424318827704de094c15a80f7012a01640664025809e052400cc26f00320bfc02e836300ea00940434019803209bc15a827704ea0424240809900b2013c29280b300de0c6471d811103b60efc1e3845701b6043c0de832d06e205c41f38cb100b214cc0c081e9020d044e09683e10bb501be089806f1be5006613782b504ee09d4084848101320164027852500320a94061811103b606b42b3411187c22adc1458a688187044c061410984de000a06dcd7f19ee04446e240c3908e2124420884b057a01be42082eb1069013e13b826f0a4a030c15a810901b6013c2148505000603dc02c855700de132c102816902d6060c236406f84ee09d4027806f0765041e6ce810719dd043e09b8129197904261be80c304ee09bc08740c384ee09bc13a852502b20ffc1be812b056a049c09780c30006068407b8109095a077a097c15907fe049c0ff82b5038202640ed8cfb1b8e00640888d80821f109c15a80750e82075c02c40bb841e04ea059c0bb016503864508477114d02ee05d8cf7064e37ba05dc32d063e33e200cc01901c102e62708003056a02ea04ac003012a07ea04cc10f013202e409741df87fe05646fc40bb81ee077a05cc0bb0171083e1478295148101ce04a800309ca01ca0ffc2b50172044c6fc41fb89ca07ea039c01b00e601c415a87b501ee0e520fdc071056a1ed4363872f0f721edc07b859483e707cc1c5839883ef2b5c1458a8e83e72ca41728b2483cb0dac04341df80960e5a097c12f01ee02640f284af05d60ea42fc82c104ba190429f84f508e906f60de81df1635079607b83df0131077e17382eb161d06f617482eb1619044e0de81128267000c09941db9be233ec1968df883af) (ReplayFast.packedGroup 6 0x24405c40158a9638f40cb837e8023152c284811b029e00140c88133079d001e214801502b6055c00b8589000e004200bce49001208b40af4015845a002421486651c92057a008c32500b603ca007c0d506f9002600b8015001e0fc472480fb002214ec1c685230286050406985550a9e052c01f8151039e002200bc015001e0b641f880fb0052004420a834b05a600241da81770249005600783f101f60e3426480e5082e0be400a400f84ca005c014826d0022003c0f78631071a148c010854d0aaa13242cb813f0606011c05980568043003c3188021084e054a010c00f002e18c429185570a22124c346401780420c94014826d002d0086007863106fd005e02e80f0801f00a400b853b0992130c2aa800f07da0df200bc017004a00541178149070900560a580110a760e341d883d101f20b4c71b8133071a148c0bf802101960052012c14b0052004429d838d0a4603f4012804900560b5c181802f039e0fec00c80268057152c7118058804b00a4136838d004a153c0a083c70a2203c4293805c804b00e407e853b071a148c0128427057604c40158110804b0094016403981fa0e343ad83c50072011402c82de80bb08bc02540599de20012022c149037210a407f818b02ce0b240df403981b210a407f80fd0052004429d838d0a46152c09a824102f600e4170874b0259005e00b8045010d015e00583ac8057109c0624029898e04140a5802901fa031c0b94029802204140bf81eb07da00a42ef815280530044082817f03d60ebc02d4027802a037a012c01700b1004628c801102fa09b41358027005203641228247047e00941db802f045e08b41118137005214541c68429004e03641228247047e00941db802f0056081416f402b847e059c01583190096026412c813d0256160c17d80568053009c11f8247048a037c02e8072804f004411f838d0b8e00a2008c24700de01b40088027048a00bc178837e8023009c122824700de01b401782d305b20bc428a80c7047e0e3429183ed084204ec008838080df009c0128247047e0e3403783ed068218c405a819904d6037a037c24500fe01bc1be407f848a06a2037c4c9010d009e0128245047e0174024804700de009c2aa83ef02d601ca02ec4c900fe021a013c38d01d21554214806f005a050a012c5150a76148c01383ed084200942ab4027804e130c28a83250705009e13280270a2a0b7c0e0850d09320c52013c515064a009c04982310705009e0138515064a18c40a4842100b61d32015c247035e175470d402984ca071200ac26b0032038c1d88247003203f429d802b04ca008c00a802900ba097c0ca846d08fd057e00c828081d700cc2a0401d8032007414c80eb045a1f520acc01f13b905461c981a6820f041c04a412f825e2a6c1378250825f006421a412d839e081a095c4d7094a160a094c4fd09d504561468019003b04ac3fa87e9003a04a43f9401d825a04543fa801d025e1fba0a3c0d1000104e61328030825f04bc01880ea825f0994075412d8fca0a2c13d87e6825709ec0754129825618fc2b98128825712c431e87f6825312c400085f70fed049e07b8094803f049c04a801e824f09f400f80f7059d047e00080830975007e4e4801f04ca096200fc01f04b1017e00c805f1361044e10d84948223006406f402588aa113c0a4838d06c60f2c1c0859f0049043e5e18bc10aad041e29084c7020a177409c81e50aad0416288878881ef131c1fd821703a10386542828d0032274a06bc521028e153428e40d18106194a049c0d10125033e4d1828d14ad02fe0418540816705ac059816880e7002c03940bb8626127205cc393087e0f52059c183037d026604c833f12fd028626b8b4481330a2c146898e80fb0bac4d24073854625fc14d888a80c30184479828f12fd018614c82b680b3073c01f405786ea0002029c01300b1013e00180318032007e02b803700e600c4291801f099208c40298384803f00c401b80730856013c03084c106161dcc03e8e21003e0b14350401f898210ac00f815f01220db47128e3d031d018601b804f036a0e12027c0310a4600dc039804f00c2025e1b18365000e1b02030c0310292013a029c0f10d81013e018807300c2013c029406181e20c2a027c0bf05ee013c1a6846880a718f42a285410a5a0182018c22d00a600c41198089859602fc2a2857109a20bda03dc0d711d1014e116808900f60a64146890d00a6244a03dc46f01120784000807b017502261bd8072810b14a4179407384660e02030ca1b07ca284a01bc019038a00dc02bc4af08de0ce201bc019006e015c07b4037806e015e00c80570c7a18fc067827d046202c202bc0190395014e31e863f0ae617dc487404f8532000432982ce80830bac020402d810a021a005c019038a002c00c809503f9002e016800b07ca025402782670671013e016800b07d204b4027400b809e002c15f829b0479013e0168019009e0f940d2404f8032002c10a402d810600b407b802d003200de4368291130100b601686e70c7e15cc27680b2805b002c15f8037053608f414c802d009e21540448097116500de00c8113006e1b9c31f85730c7200640934037805a0064005804f014200dc4d4404f8dce1904177863f050a18e419d86190032002c04a8265042a043c19c4037811204a2016c27904ca))) (q (ReplayFast.packedGroup 6 0xbb40848019023d004e008801305162b52009c011000200cc01486390c3211bc383828b0041004600882610085004600580290c72186427980168017006400380290c7e15cc019831b002600a431f85730066001c00c831b051a29ac2fb8a64800f099401486390bea005c00580110082001a005c0150002029c005400180020054011828d0035008e000829b009e00a431c862108ba005401986190e0e0b8c086801709e6008c004888080470a34000401b845a3062000c1390032013c01486390c321884000801508ba00cc38382e3021a071200ac13901b5004e05689ba801b003400c808301ba14b41468541053218fc2b980c8801b00540664003802602541398013012a006c07b8083002a006400b800300560222001c00d0006025426286c1036a144c28485110a2a025c06b401b8032000c1168352802b08cc0014013809e00b41378031045a08e2008c0130022006418b898680271044008c22d00320052007c0191399003600680110299003629280b7001e00340db80770a0613fc0458494801f003c0d1802508da06141c2400f801e004604d800d0a062564346400f801a140c27f8113001e154c29185510a4a09ac05280130046006c3c9867101ce043a007c00d0aa614842918551001e014c1c0400f8a0613fc04580ba801b003400780110a3e138404f8c988023003c290851f00950036291800f0a42149404184e1193207cc00682171852009c008804f04ae00a431c86190c420404017800103aa09946208b89042607742e08ecd02de2eac1008234805f116c0f385530aa2149426d84cf097a1c1c4ef8b15066a0b8c0ea836d0402257a008c01109b6133c5a440278106138464c8521004e00d459c4027810630a410b81e70a46138464c81f30aa6154402780290c72186431080270e0e00ec2c782e3005e0cd41b6820104ca08d2013c525000207544a8822d05262b42006c00f0a46020c2708c9903e6314c0068027169e02145a540278a42009c01ac1b31675009e29181f30106147c292804f005218e431f86190ae600ec0178035004e04a40ac4035810612cc02780290c72186438382e30c4204344aa82990f0900be58980d11621009e138829b01dd003604185230aa614842a88525001a136c22f84cf1692277c02780290c72186431082990e0e00ec4af82e3162a043413582b90156043a006c5210022013c041852500020a6412b8c53001a3102008c0a11681003e27f85070a3e009c119800f005e038400881a3006a31045c4803901fe2f8412f810b02ee307201cc22b045e0c4c63f848d00c6326201ac233004e147c007802f01c200440d1822b006a2dcc01c831309fe141c07f825f179605dc0858c04807308bc03180c0806b08cc013851f001e00bc07081a3045608bc2458489006a03fc1898063190100d628f800f01c212242458027046600bc0d1822f09fe141c12f8039006a018c5c64039990208840474035846608bc01a806317c900d628384ff0466009c007802f0022068c12f822b021600d460f8187062500d6119822f00c5003e28f80270466003c614803302bd003e01382330456154c29185510a4a068c12b803318822e240078c8f006a043c0718671191e13c40548c99183a084c051811709a5003e11980270a3e068c0198c4100a22e2412b852309e2326410981dd1dca0ffc2258457192630741bc81750146003a013c23304d600e4278822f0456009a01cc003005d009e00b8103007231045c48c991852084c01e8c7106420cac63f8c8f07820f1c0918c9317c230741bc8026807b148429182ff06ae0d9404e8c89175605b41b9804c8073005c28f803f007a389c0608038807f1484292832d16de11cc24d403d8a3e31cc61984890073000c070402f845e148428f85250036158461440258aa2052c03b4017804a09ec00b4025803206c200bc019004a005c20540258032033a00bc025005e015402780290c72186404180390e0e14a43108019032602f40028016804b00bc02a804f005218e404180390a52188400c828d032602f40028024807300642208000805f006420580550032064c093812e805b0064105402b87be00aa014c029006618f400c800905ed00ae1f2805e805300cc2a2863d04d601d2007c00f0ac5009e0078348804b29140848a4680432b3c0ce8ab8802f0acc174807c802b01ec14c80c28023045400e400f8022006400a800e80230a4c007c025001e004401080310dfe14b400b80be804b006401280270dda003c0838120804f003c083800f00d6019404180950bfa0d5c1de8d50804b003c00b802501d615042588339001e005c0128541096212940aa80190db204740a24025801e14a401280190ded0096146800f0a521cca00bc011004218e400780310b9e005c37f87a10e3e019c034858a802f009431c85cf002e006403380690d9a1bdc2c586ce802f18e419d828d002e0a6c3424025804a0064352828d0d55009614c8019023100861328010802f03dc2d18712801f003c00c815d0da6005614586ce80231c2c14680190da5003e13d872d04f60a3400c86f2800f00641874005800e10a4008816901020e342e381650c62002401e83431cee00140074011802a00442918188802b0354008c079000e3924004838d00220fb41d8815f0a96142400a80f5000a076405780710356) (q (ReplayFast.packedGroup 3 0xe13d80018032000c00c822d00020262001c061000300040838003001500060028257001a0002002c00105120372000c005000e006400081fc800f041c058800580320014004812705ed00160028006801700040164009800a000400780078032051c00f4005800a000e1328002800b00640008005011a25da002c01900020a2c4c48127051e238a000c001002a001401b800100120052000c04f0066002c0088001088a09ac00e40018022001c00080290c7e15cc0198a5b14ba17dc52f40118016001c01486371c2a18e431080010022004c294801700360a2c5558255050609a200dc28b1551005e01486390066) (ReplayFast.packedGroup 0 0x40cd8019000603b2000c4010001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23070 : (runProg 6 (evenMask 217) (s23070,get4 s23070 0) p23070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h84 h88 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s23070 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4812 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1105 88),(R Z5439 u117 117),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2295,(R Z6288 u116 116),Z2295,Z2295⟩,⟨Z3737,(R Z7801 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z293,(R Z4969 u93 93),Z293,Z293⟩,⟨(R u92 Z1443 92),(R (R Z5577 u93 93) u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2611 u82 82),Z6650,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z4060⟩,⟨⟨Z540,(R Z5222 u93 93),Z540,Z540⟩,⟨(R Z1760 u100 100),(R Z5699 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2950 121),(R Z6859 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4348⟩,⟨⟨(R u7 Z725 7),(R (R Z5339 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R Z6008 u68 68),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨Z3357,Z7141,Z3357,Z3357⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4844 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),(R Z5498 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2386 126),Z6348,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3803⟩,⟨⟨(R u7 Z336 7),(R Z4992 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,(R Z5595 u100 100),Z1554,Z1554⟩,⟨Z2668,(R Z6716 u68 68),Z2668,Z2668⟩,Z4114⟩,⟨⟨(R u92 Z588 92),(R Z5243 u117 117),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1822,(R Z5782 u127 127),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4400 u93 93)⟩,⟨⟨Z777,(R Z5361 u100 100),Z777,Z777⟩,⟨(R (R Z2157 u46 46) u58 58),Z6074,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z7269,Z3425,Z3425⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4892,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1270 121),(R Z5519 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,(R (R Z6442 u83 83) u116 116),Z2454,Z2454⟩,Z3863⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨(R u30 Z1609 30),Z5632,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2812 126),(R Z6757 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4243⟩,⟨⟨Z647,Z5266,Z647,Z647⟩,⟨Z1897,(R Z5857 u117 117),Z1897,Z1897⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6939,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4451⟩,⟨⟨(R Z810 u72 72),(R Z5399 u117 117),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u107 Z2220 107),(R Z6162 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3500,(R Z7419 u83 83),Z3500,Z3500⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4942,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 Z1421 92),(R Z5544 u93 93),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u57 Z2522 57),(R Z6594 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4002 u100 100)⟩,⟨⟨Z488,(R Z5194 u93 93),Z488,Z488⟩,⟨(R u65 Z1704 65),(R Z5665 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z6804 u68 68) u82 82) u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4276⟩,⟨⟨Z691,(R Z5313 u93 93),Z691,Z691⟩,⟨(R u104 Z1961 104),(R Z5958 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3317,Z7053,Z3317,Z3317⟩,(R Z4496 u100 100)⟩,⟨⟨(R Z941 u20 20),(R Z5418 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2257,(R Z6226 u116 116),Z2257,Z2257⟩,⟨Z3649,(R (R Z7610 u83 83) u116 116),Z3649,Z3649⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4820 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z5443 u100 100),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),Z6304,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3756,(R Z7817 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z297 u72 72),(R Z4976 u93 93),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1473 u61 61),(R (R Z5581 u93 93) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2620,(R Z6666 u116 116),Z2620,Z2620⟩,Z4072⟩,⟨⟨Z550,(R Z5229 u93 93),Z550,Z550⟩,⟨(R Z1764 u100 100),(R Z5705 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2954 121),(R Z6863 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u71 Z740 71),Z5346,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z2089 57),(R (R Z6022 u68 68) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z7155,Z3376,Z3376⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4848 u100 100) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5503 u117 117),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u126 Z2393 126),(R (R Z6394 u82 82) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3827⟩,⟨⟨(R u1 Z392 1),(R (R Z4998 u100 100) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z5604 u117 117),Z1566,Z1566⟩,⟨Z2674,(R Z6731 u68 68),Z2674,Z2674⟩,Z4196⟩,⟨⟨Z603,(R Z5247 u100 100),Z603,Z603⟩,⟨Z1832,(R Z5787 u127 127),Z1832,Z1832⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z785,Z5366,Z785,Z785⟩,⟨(R (R Z2162 u46 46) u58 58),Z6092,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3441,(R Z7288 u116 116),Z3441,Z3441⟩,Z4700⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4901,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1282 u93 93),(R (R Z5524 u93 93) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u104 Z2482 104),Z6464,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3880⟩,⟨⟨Z472,(R Z5041 u127 127),Z472,Z472⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5638,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u126 Z2818 126),(R Z6764 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4252 u127 127)⟩,⟨⟨Z652,Z5296,Z652,Z652⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5861 u127 127),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6964 u83 83),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4464⟩,⟨⟨(R u1 Z823 1),Z5405,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z2233 107),Z6176,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩,Z4744⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4949,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1427 92),(R Z5549 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u121 Z2547 121),Z6604,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4012⟩,⟨⟨Z492,Z5200,Z492,Z492⟩,⟨Z1724,(R Z5669 u100 100),Z1724,Z1724⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z6811 u68 68) u83 83),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4298 u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z5326 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 Z1966 104),(R Z5968 u68 68),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3322,Z7061,Z3322,Z3322⟩,Z4514⟩,⟨⟨Z1032,(R Z5424 u93 93),Z1032,Z1032⟩,⟨Z2261,Z6234,Z2261,Z2261⟩,⟨Z3671,Z7659,Z3671,Z3671⟩,(R Z4787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R Z5451 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3760,(R Z7838 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z317 7),Z4981,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5585 u93 93) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2651,Z6700,Z2651,Z2651⟩,Z4094⟩,⟨⟨Z557,(R Z5233 u93 93),Z557,Z557⟩,⟨(R Z1787 u43 43),Z5744,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2958 121),(R Z6868 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5351 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6036,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩,Z4655⟩⟩,⟨⟨⟨Z35,(R Z4864 u117 117),Z35,Z35⟩,⟨(R u88 Z1223 88),(R (R Z5509 u93 93) u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2404,(R Z6416 u83 83),Z2404,Z2404⟩,Z3833⟩,⟨⟨(R u65 Z422 65),Z5002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1579,Z5611,Z1579,Z1579⟩,⟨Z2683,(R Z6739 u68 68),Z2683,Z2683⟩,(R Z4207 u100 100)⟩,⟨⟨Z620,(R Z5253 u100 100),Z620,Z620⟩,⟨(R Z1839 u40 40),(R (R Z5834 u117 117) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z3031 57),(R Z6919 u83 83),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z796,Z5375,Z796,Z796⟩,⟨Z2177,Z6112,Z2177,Z2177⟩,⟨Z3458,Z7298,Z3458,Z3458⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4924,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u104 Z2491 104),Z6484,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3955⟩,⟨⟨Z479,Z5045,Z479,Z479⟩,⟨(R u1 Z1672 1),(R Z5643 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,(R Z6785 u68 68),Z2827,Z2827⟩,(R Z4260 u93 93)⟩,⟨⟨Z657,(R Z5303 u117 117),Z657,Z657⟩,⟨(R (R Z1946 u40 40) u46 46),Z5866,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u126 Z3204 126),(R Z7025 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5409,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z2239 107),Z6200,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3609,(R Z7472 u116 116),Z3609,Z3609⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4953,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1432 92),(R (R Z5565 u93 93) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2570,(R Z6622 u116 116),Z2570,Z2570⟩,Z4026⟩,⟨⟨(R Z517 u43 43),Z5205,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1743,(R Z5687 u100 100),Z1743,Z1743⟩,⟨(R u104 (R u88 Z2914 88) 104),(R Z6822 u68 68),(R u104 (R u88 Z2914 88) 104),(R u104 (R u88 Z2914 88) 104)⟩,Z4306⟩,⟨⟨(R u7 Z710 7),(R Z5330 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1992 7),(R (R Z5976 u68 68) u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3333,Z7070,Z3333,Z3333⟩,Z4548⟩,⟨⟨Z1049,(R Z5428 u93 93),Z1049,Z1049⟩,⟨(R u107 Z2272 107),Z6248,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3677,Z7772,Z3677,Z3677⟩,(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4837 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5487 u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u126 Z2377 126),Z6336,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3776⟩,⟨⟨(R u71 Z328 71),Z4988,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5591 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2663 u83 83) u116 116),(R Z6710 u116 116),(R (R Z2663 u83 83) u116 116),(R (R Z2663 u83 83) u116 116)⟩,Z4102⟩,⟨⟨Z573,Z5237,Z573,Z573⟩,⟨(R u107 Z1805 107),Z5776,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2962 121),(R (R Z6881 u68 68) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4390 u93 93)⟩,⟨⟨Z758,(R Z5357 u100 100),Z758,Z758⟩,⟨Z2136,Z6044,Z2136,Z2136⟩,⟨Z3413,(R Z7200 u116 116),Z3413,Z3413⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4887,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1239 57),(R Z5515 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2428 107),(R Z6424 u83 83),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3859⟩,⟨⟨Z452,Z5009,Z452,Z452⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5616 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6744 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4228⟩,⟨⟨Z626,(R (R Z5257 u100 100) u127 127),Z626,Z626⟩,⟨Z1879,(R Z5853 u117 117),Z1879,Z1879⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4424 u100 100)⟩,⟨⟨(R Z805 u72 72),Z5380,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨Z3472,Z7370,Z3472,Z3472⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z159,(R Z4938 u93 93),Z159,Z159⟩,⟨Z1358,(R Z5532 u93 93),Z1358,Z1358⟩,⟨(R Z2503 u128 128),Z6576,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3988⟩,⟨⟨Z484,(R Z5050 u127 127),Z484,Z484⟩,⟨(R u65 Z1695 65),(R Z5652 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2834,(R (R Z6791 u68 68) u116 116),Z2834,Z2834⟩,(R Z4267 u100 100)⟩,⟨⟨Z680,(R Z5308 u117 117),Z680,Z680⟩,⟨(R u104 Z1953 104),(R (R Z5871 u117 117) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3231,Z7041,Z3231,Z3231⟩,(R Z4488 u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z5413 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2253,Z6208,Z2253,Z2253⟩,⟨Z3632,(R Z7549 u82 82),Z3632,Z3632⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z4965 u127 127),Z268,Z268⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5573 u93 93) u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6638,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4042⟩,⟨⟨(R u107 Z526 107),Z5209,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1756,(R (R Z5694 u100 100) u117 117),Z1756,Z1756⟩,⟨(R u57 Z2945 57),(R Z6849 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5335 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1997 7),(R Z5996 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩,Z4571⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5433,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2280,Z6268,Z2280,Z2280⟩,⟨Z3712,(R Z7792 u116 116),Z3712,Z3712⟩,(R Z4799 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4813 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1106 88),Z5440,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2306,Z6292,Z2306,Z2306⟩,⟨Z3738,Z7812,Z3738,Z3738⟩⟩,⟨⟨(R Z294 u72 72),(R Z4972 u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u30 Z1449 30),(R Z5578 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6652,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z4062⟩,⟨⟨Z546,(R (R Z5223 u93 93) u100 100),Z546,Z546⟩,⟨(R Z1761 u100 100),(R Z5700 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2951 121),(R Z6860 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4352⟩,⟨⟨(R u71 Z733 71),(R Z5340 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z6014 u68 68),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨Z3372,Z7145,Z3372,Z3372⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4845 u100 100) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1209 84) 88),(R Z5499 u117 117),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u126 Z2388 126),(R (R Z6352 u82 82) u83 83),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3806⟩,⟨⟨(R u7 Z339 7),(R Z4994 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,(R Z5596 u100 100),Z1557,Z1557⟩,⟨Z2669,(R (R Z6718 u68 68) u83 83),Z2669,Z2669⟩,Z4116⟩,⟨⟨(R u92 Z591 92),Z5244,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1826,(R Z5783 u117 117),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4403 u93 93)⟩,⟨⟨Z779,(R (R Z5362 u100 100) u127 127),Z779,Z779⟩,⟨(R (R Z2159 u46 46) u58 58),Z6076,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,(R Z7270 u116 116),Z3427,Z3427⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4895,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),(R (R Z5520 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6446 u83 83),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3866⟩,⟨⟨Z462,(R Z5020 u127 127),Z462,Z462⟩,⟨(R u92 (R u88 Z1637 88) 92),(R Z5634 u117 117),(R u92 (R u88 Z1637 88) 92),(R u92 (R u88 Z1637 88) 92)⟩,⟨(R u126 Z2813 126),(R Z6760 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4244⟩,⟨⟨(R Z649 u93 93),Z5270,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1919 u103 103),(R Z5858 u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6940,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4452⟩,⟨⟨Z811,Z5401,Z811,Z811⟩,⟨(R u107 Z2221 107),(R Z6164 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3501,(R (R Z7421 u83 83) u116 116),Z3501,Z3501⟩,Z4738⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4945,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5545 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2535 121),(R Z6596 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4004 u100 100)⟩,⟨⟨Z489,Z5195,Z489,Z489⟩,⟨Z1712,(R Z5666 u100 100),Z1712,Z1712⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z6806 u68 68) u83 83),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4284⟩,⟨⟨(R Z699 u94 94),Z5314,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 Z1962 104),(R Z5960 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3318,(R Z7055 u83 83),Z3318,Z3318⟩,(R Z4504 u100 100)⟩,⟨⟨(R Z942 u20 20),(R (R Z5419 u93 93) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2258,(R Z6228 u116 116),Z2258,Z2258⟩,⟨Z3651,(R (R Z7616 u83 83) u116 116),Z3651,Z3651⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4822 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z5444 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6316,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3757,Z7827,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z305 7),(R Z4977 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5582 u93 93) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2623,Z6672,Z2623,Z2623⟩,(R Z4076 u100 100)⟩,⟨⟨Z551,(R Z5230 u93 93),Z551,Z551⟩,⟨Z1765,(R (R Z5706 u100 100) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z6865 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5348 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2093 57),(R (R Z6024 u68 68) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3378,(R Z7156 u116 116),Z3378,Z3378⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5505 u117 117) u127 127),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u126 Z2394 126),(R (R Z6396 u82 82) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3828⟩,⟨⟨(R u1 Z398 1),(R Z4999 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1574,Z5605,Z1574,Z1574⟩,⟨Z2677,(R Z6732 u68 68),Z2677,Z2677⟩,(R Z4199 u93 93)⟩,⟨⟨Z606,(R Z5248 u100 100),Z606,Z606⟩,⟨Z1833,(R Z5828 u117 117),Z1833,Z1833⟩,⟨(R u57 Z3020 57),Z6897,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4412 u93 93)⟩,⟨⟨Z787,(R Z5369 u117 117),Z787,Z787⟩,⟨Z2171,(R Z6094 u116 116),Z2171,Z2171⟩,⟨Z3443,(R Z7290 u116 116),Z3443,Z3443⟩,Z4702⟩⟩,⟨⟨⟨Z88,(R Z4903 u127 127),Z88,Z88⟩,⟨Z1288,(R (R Z5525 u93 93) u100 100),Z1288,Z1288⟩,⟨(R u104 Z2485 104),Z6468,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3881⟩,⟨⟨Z473,Z5042,Z473,Z473⟩,⟨Z1659,(R Z5639 u117 117),Z1659,Z1659⟩,⟨(R Z2821 u117 117),(R (R Z6766 u68 68) u83 83),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4254⟩,⟨⟨Z653,Z5298,Z653,Z653⟩,⟨Z1924,(R Z5863 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7009,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4468 u127 127)⟩,⟨⟨(R u1 Z825 1),Z5406,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z2236 107),(R Z6182 u83 83),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3521,Z7465,Z3521,Z3521⟩,Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4950,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5550 u93 93) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2548 121),Z6614,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4018⟩,⟨⟨Z493,Z5202,Z493,Z493⟩,⟨Z1726,(R Z5670 u100 100),Z1726,Z1726⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z6814 u68 68) u83 83),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z5327 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1968,(R Z5970 u68 68),Z1968,Z1968⟩,⟨Z3323,Z7062,Z3323,Z3323⟩,Z4530⟩,⟨⟨Z1044,(R Z5425 u93 93),Z1044,Z1044⟩,⟨Z2262,Z6236,Z2262,Z2262⟩,⟨Z3672,Z7661,Z3672,Z3672⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2345,Z6324,Z2345,Z2345⟩,⟨Z3762,(R Z7849 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z324 71),Z4984,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5586 u93 93) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2656,(R Z6702 u116 116),Z2656,Z2656⟩,Z4096⟩,⟨⟨Z559,(R (R Z5234 u93 93) u127 127),Z559,Z559⟩,⟨Z1788,(R Z5746 u127 127),Z1788,Z1788⟩,⟨(R u121 Z2959 121),(R Z6870 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4379 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5352 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6038,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3386,Z7195,Z3386,Z3386⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4865,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5511 u93 93),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2415,(R Z6418 u83 83),Z2415,Z2415⟩,Z3835⟩,⟨⟨(R u65 Z424 65),Z5004,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u93 93),(R Z5613 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2732,(R Z6740 u68 68),Z2732,Z2732⟩,(R Z4208 u100 100)⟩,⟨⟨Z621,(R (R Z5254 u100 100) u117 117),Z621,Z621⟩,⟨(R Z1844 u40 40),(R Z5836 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z797,Z5376,Z797,Z797⟩,⟨Z2180,(R Z6120 u83 83),Z2180,Z2180⟩,⟨Z3469,Z7300,Z3469,Z3469⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z1317 92),(R (R Z5529 u93 93) u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2493,(R Z6486 u116 116),Z2493,Z2493⟩,Z3974⟩,⟨⟨Z481,(R Z5047 u117 117),Z481,Z481⟩,⟨(R u65 Z1689 65),(R Z5647 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2828,(R Z6786 u68 68),Z2828,Z2828⟩,Z4263⟩,⟨⟨Z663,Z5304,Z663,Z663⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5868 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3205 126),(R Z7032 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4476 u100 100)⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5410,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u107 Z2240 107),Z6202,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3610,(R Z7477 u116 116),Z3610,Z3610⟩,Z4768⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1433 92),(R Z5566 u93 93),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2576,Z6626,Z2576,Z2576⟩,Z4030⟩,⟨⟨(R Z518 u43 43),Z5206,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1744,(R Z5690 u100 100),Z1744,Z1744⟩,⟨(R u104 (R u88 Z2920 88) 104),(R (R Z6827 u68 68) u116 116),(R u104 (R u88 Z2920 88) 104),(R u104 (R u88 Z2920 88) 104)⟩,Z4307⟩,⟨⟨(R u7 Z713 7),(R Z5332 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1993 7),(R (R Z5978 u68 68) u83 83),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3335,Z7073,Z3335,Z3335⟩,Z4562⟩,⟨⟨(R Z1072 u117 117),(R Z5429 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2274 107),Z6260,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3707,(R Z7774 u116 116),Z3707,Z3707⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4839 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5493 u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u126 Z2380 126),Z6340,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3780⟩,⟨⟨(R u71 Z330 71),Z4989,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5592 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2664 u83 83) u116 116),(R Z6712 u116 116),(R (R Z2664 u83 83) u116 116),(R (R Z2664 u83 83) u116 116)⟩,Z4103⟩,⟨⟨(R u92 Z575 92),Z5239,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5777,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R (R Z6883 u68 68) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4392 u93 93)⟩,⟨⟨Z770,(R Z5358 u100 100),Z770,Z770⟩,⟨Z2140,(R Z6052 u83 83),Z2140,Z2140⟩,⟨Z3415,(R Z7220 u83 83),Z3415,Z3415⟩,Z4684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4888 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R Z5516 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2434 107),(R Z6428 u83 83),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3860⟩,⟨⟨Z453,(R Z5011 u127 127),Z453,Z453⟩,⟨(R Z1604 u127 127),Z5626,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6745 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4232⟩,⟨⟨Z629,Z5262,Z629,Z629⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6928,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4432⟩,⟨⟨(R Z806 u72 72),(R Z5381 u127 127),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨Z3488,(R Z7404 u82 82),Z3488,Z3488⟩,Z4734⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4939,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1370 92),(R (R Z5538 u93 93) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3996 u93 93)⟩,⟨⟨Z485,(R (R Z5053 u117 117) u127 127),Z485,Z485⟩,⟨(R u65 Z1698 65),(R (R Z5659 u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,(R (R (R Z6793 u68 68) u82 82) u83 83),Z2836,Z2836⟩,(R Z4268 u100 100)⟩,⟨⟨Z683,(R (R Z5309 u117 117) u127 127),Z683,Z683⟩,⟨(R u104 Z1954 104),(R Z5872 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7044,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4490 u100 100)⟩,⟨⟨Z928,(R (R Z5414 u117 117) u127 127),Z928,Z928⟩,⟨Z2254,Z6212,Z2254,Z2254⟩,⟨Z3642,(R (R Z7562 u82 82) u116 116),Z3642,Z3642⟩,Z4774⟩⟩,⟨⟨⟨Z269,(R Z4966 u93 93),Z269,Z269⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5574 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6640,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u107 Z529 107),(R Z5210 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1757,(R Z5695 u100 100),Z1757,Z1757⟩,⟨(R u57 Z2946 57),(R Z6852 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4320⟩,⟨⟨(R u7 Z720 7),(R (R Z5336 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z2070 104),(R Z5998 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3352,Z7079,Z3352,Z3352⟩,Z4582⟩,⟨⟨Z1076,Z5435,Z1076,Z1076⟩,⟨Z2281,Z6272,Z2281,Z2281⟩,⟨Z3713,(R Z7796 u116 116),Z3713,Z3713⟩,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4814 u93 93) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1118 88),Z5441,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2310,(R Z6298 u83 83),Z2310,Z2310⟩,⟨Z3739,(R Z7813 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z295 u72 72),(R Z4973 u93 93),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u30 Z1455 30),(R Z5579 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2613,Z6660,Z2613,Z2613⟩,(R Z4067 u93 93)⟩,⟨⟨Z547,(R Z5225 u93 93),Z547,Z547⟩,⟨(R Z1762 u100 100),(R (R Z5702 u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2952 121),(R (R Z6861 u68 68) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4362⟩,⟨⟨(R u71 Z736 71),Z5342,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R Z6016 u68 68),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨Z3373,(R Z7150 u116 116),Z3373,Z3373⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4846 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1210 88),Z5500,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u126 Z2390 126),(R Z6368 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3808⟩,⟨⟨Z387,(R Z4995 u100 100),Z387,Z387⟩,⟨Z1558,(R (R Z5597 u100 100) u127 127),Z1558,Z1558⟩,⟨Z2671,(R Z6724 u68 68),Z2671,Z2671⟩,Z4191⟩,⟨⟨(R Z594 u68 68),Z5245,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1827,(R (R Z5785 u117 117) u127 127),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4404 u93 93)⟩,⟨⟨Z780,Z5363,Z780,Z780⟩,⟨(R Z2160 u58 58),Z6078,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,Z7275,Z3428,Z3428⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4898 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R (R Z5521 u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6448 u83 83),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3868⟩,⟨⟨Z467,Z5030,Z467,Z467⟩,⟨(R u92 Z1638 92),Z5636,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2815 126),(R Z6761 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4246⟩,⟨⟨(R Z650 u93 93),Z5275,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5859 u117 117) u127 127),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6942,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5403,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z2222 107),Z6168,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3503,Z7453,Z3503,Z3503⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4946,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5547 u93 93) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4006⟩,⟨⟨Z490,(R Z5196 u100 100),Z490,Z490⟩,⟨Z1713,(R Z5667 u100 100),Z1713,Z1713⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R Z6809 u68 68) u83 83),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4286⟩,⟨⟨(R Z701 u94 94),(R Z5315 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u104 Z1963 104),(R Z5962 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩,(R Z4506 u100 100)⟩,⟨⟨Z943,(R Z5421 u93 93),Z943,Z943⟩,⟨Z2259,Z6230,Z2259,Z2259⟩,⟨Z3656,(R (R Z7628 u83 83) u116 116),Z3656,Z3656⟩,(R Z4785 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4825 u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z5448 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6318,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3758,(R Z7828 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4978 u93 93) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2632,Z6692,Z2632,Z2632⟩,Z4082⟩,⟨⟨Z553,(R (R Z5231 u93 93) u117 117),Z553,Z553⟩,⟨Z1768,Z5715,Z1768,Z1768⟩,⟨(R u121 Z2956 121),(R Z6866 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u71 Z745 71),Z5349,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6026 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3382,(R Z7168 u116 116),Z3382,Z3382⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R Z5507 u127 127),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2401,(R Z6400 u82 82),Z2401,Z2401⟩,Z3829⟩,⟨⟨(R u65 Z415 65),(R Z5000 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1577,(R Z5607 u127 127),Z1577,Z1577⟩,⟨Z2678,(R Z6733 u68 68),Z2678,Z2678⟩,(R Z4200 u93 93)⟩,⟨⟨Z609,(R Z5251 u100 100),Z609,Z609⟩,⟨Z1834,Z5829,Z1834,Z1834⟩,⟨(R u57 Z3022 57),Z6901,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4415 u93 93)⟩,⟨⟨Z788,Z5370,Z788,Z788⟩,⟨Z2173,Z6100,Z2173,Z2173⟩,⟨Z3445,(R Z7294 u83 83),Z3445,Z3445⟩,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1293 30),(R (R Z5526 u93 93) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2487,Z6472,Z2487,Z2487⟩,Z3885⟩,⟨⟨Z476,(R Z5043 u117 117),Z476,Z476⟩,⟨(R u1 Z1663 1),Z5640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R Z6772 u68 68),Z2825,Z2825⟩,Z4255⟩,⟨⟨Z654,(R Z5299 u117 117),Z654,Z654⟩,⟨Z1931,(R Z5864 u117 117),Z1931,Z1931⟩,⟨(R u126 Z3197 126),(R Z7014 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4470 u100 100)⟩,⟨⟨(R u1 Z827 1),(R Z5407 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z2237 107),(R Z6184 u83 83),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3564,(R Z7466 u116 116),Z3564,Z3564⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5561 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2556 u117 117),Z6616,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4022⟩,⟨⟨Z514,Z5203,Z514,Z514⟩,⟨Z1729,(R (R Z5671 u100 100) u127 127),Z1729,Z1729⟩,⟨(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R (R (R Z6816 u68 68) u83 83) u116 116),(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64)⟩,Z4303⟩,⟨⟨Z705,(R (R Z5328 u93 93) u100 100),Z705,Z705⟩,⟨Z1975,(R Z5972 u68 68),Z1975,Z1975⟩,⟨Z3325,Z7064,Z3325,Z3325⟩,Z4532⟩,⟨⟨Z1046,(R Z5426 u93 93),Z1046,Z1046⟩,⟨(R u107 Z2269 107),(R Z6240 u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3674,(R Z7683 u116 116),Z3674,Z3674⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R Z5472 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2346,Z6326,Z2346,Z2346⟩,Z3763⟩,⟨⟨(R u71 Z325 71),Z4985,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5588 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2661 u83 83) u116 116),(R Z6704 u116 116),(R (R Z2661 u83 83) u116 116),(R (R Z2661 u83 83) u116 116)⟩,Z4098⟩,⟨⟨Z561,(R Z5235 u100 100),Z561,Z561⟩,⟨(R Z1790 u43 43),(R Z5751 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2960 121),(R Z6878 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4380 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5353 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6040,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3388,Z7198,Z3388,Z3388⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z5513 u93 93),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨(R Z2423 u43 43),(R Z6420 u83 83),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3854⟩,⟨⟨Z436,Z5006,Z436,Z436⟩,⟨(R (R Z1601 u93 93) u127 127),Z5614,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2735,(R Z6741 u68 68),Z2735,Z2735⟩,Z4216⟩,⟨⟨Z623,(R Z5255 u100 100),Z623,Z623⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6923,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z800,(R Z5378 u117 117),Z800,Z800⟩,⟨Z2183,Z6124,Z2183,Z2183⟩,⟨Z3470,Z7301,Z3470,Z3470⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5530 u93 93) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u104 Z2495 104),Z6492,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3976⟩,⟨⟨Z482,Z5048,Z482,Z482⟩,⟨(R u65 Z1692 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2829,(R Z6789 u68 68),Z2829,Z2829⟩,Z4264⟩,⟨⟨(R Z674 u46 46),(R Z5306 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5869 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3207 126),(R Z7034 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4484 u100 100)⟩,⟨⟨Z882,(R Z5411 u127 127),Z882,Z882⟩,⟨(R u107 Z2241 107),Z6204,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3613,(R Z7486 u116 116),Z3613,Z3613⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨Z247,Z4958,Z247,Z247⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5568 u93 93) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6628,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4031⟩,⟨⟨(R Z519 u43 43),(R Z5207 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1746,(R Z5691 u100 100),Z1746,Z1746⟩,⟨(R u57 Z2939 57),(R Z6828 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4308⟩,⟨⟨(R u7 Z714 7),(R Z5333 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1995 7),(R (R Z5980 u68 68) u83 83),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3337,Z7075,Z3337,Z3337⟩,Z4566⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5430 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2275 107),Z6264,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3708,(R Z7780 u116 116),Z3708,Z3708⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4842 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1169 71),Z5494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2382 126),(R Z6342 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3782⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4990 u127 127),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5593 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2665 u83 83),(R Z6713 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z4104⟩,⟨⟨(R u92 Z578 92),Z5241,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1820,(R Z5779 u117 117),Z1820,Z1820⟩,⟨(R u121 Z2964 121),Z6886,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4396 u93 93)⟩,⟨⟨Z771,(R (R Z5359 u100 100) u117 117),Z771,Z771⟩,⟨Z2145,Z6056,Z2145,Z2145⟩,⟨Z3422,Z7229,Z3422,Z3422⟩,Z4686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4890 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1253 57),(R (R Z5517 u93 93) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2440 107),(R Z6436 u83 83),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3861⟩,⟨⟨Z456,Z5014,Z456,Z456⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5628 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6746 u68 68) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4235⟩,⟨⟨Z632,Z5263,Z632,Z632⟩,⟨Z1888,Z5855,Z1888,Z1888⟩,⟨Z3071,Z6934,Z3071,Z3071⟩,Z4448⟩,⟨⟨(R Z808 u72 72),(R Z5393 u117 117),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨Z3491,(R (R Z7409 u82 82) u116 116),Z3491,Z3491⟩,Z4735⟩⟩,⟨⟨⟨Z163,(R Z4940 u100 100),Z163,Z163⟩,⟨(R u92 Z1373 92),(R Z5539 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2512 57),Z6588,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3998⟩,⟨⟨Z486,Z5054,Z486,Z486⟩,⟨(R u65 Z1700 65),(R Z5660 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2839,(R (R Z6798 u68 68) u82 82),Z2839,Z2839⟩,Z4272⟩,⟨⟨Z687,Z5310,Z687,Z687⟩,⟨Z1956,(R Z5954 u68 68),Z1956,Z1956⟩,⟨(R (R Z3233 u61 61) u64 64),Z7049,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4492 u100 100)⟩,⟨⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2255,Z6220,Z2255,Z2255⟩,⟨Z3644,(R Z7605 u83 83),Z3644,Z3644⟩,Z4777⟩⟩,⟨⟨⟨Z270,(R (R Z4967 u93 93) u100 100),Z270,Z270⟩,⟨(R u92 Z1439 92),(R Z5575 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2608 u82 82) u116 116),Z6644,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z4056⟩,⟨⟨(R u107 Z535 107),(R Z5218 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1758,(R Z5696 u100 100),Z1758,Z1758⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6854 u68 68) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4330⟩,⟨⟨(R u7 Z722 7),(R Z5337 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6002 u68 68),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3353,(R Z7080 u116 116),Z3353,Z3353⟩,Z4584⟩,⟨⟨(R u30 Z1081 30),Z5436,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2287,Z6284,Z2287,Z2287⟩,⟨Z3733,Z7799,Z3733,Z3733⟩,(R Z4801 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4816 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5442 u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6300 u83 83),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3754,(R Z7815 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4975 u93 93) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1461,(R (R Z5580 u93 93) u127 127),Z1461,Z1461⟩,⟨Z2619,Z6664,Z2619,Z2619⟩,(R Z4068 u93 93)⟩,⟨⟨Z548,(R Z5227 u93 93),Z548,Z548⟩,⟨Z1763,(R (R Z5703 u100 100) u117 117),Z1763,Z1763⟩,⟨(R u121 Z2953 121),(R Z6862 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u71 Z739 71),Z5344,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2083,(R Z6020 u68 68),Z2083,Z2083⟩,⟨Z3375,Z7154,Z3375,Z3375⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4847 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1212 88),(R Z5502 u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u126 Z2391 126),(R Z6376 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3823⟩,⟨⟨(R u1 Z389 1),(R Z4996 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,Z5598,Z1560,Z1560⟩,⟨Z2672,(R Z6727 u68 68),Z2672,Z2672⟩,Z4192⟩,⟨⟨Z599,(R Z5246 u127 127),Z599,Z599⟩,⟨Z1828,Z5786,Z1828,Z1828⟩,⟨Z3018,Z6894,Z3018,Z3018⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z783,Z5365,Z783,Z783⟩,⟨(R (R Z2161 u46 46) u58 58),Z6080,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R Z7276 u116 116),Z3430,Z3430⟩,Z4699⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4899 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),(R (R Z5522 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6460,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3875⟩,⟨⟨Z470,(R Z5035 u127 127),Z470,Z470⟩,⟨(R u88 Z1640 88),(R Z5637 u127 127),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u126 Z2816 126),(R (R Z6762 u68 68) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4248⟩,⟨⟨(R Z651 u93 93),Z5287,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5860,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u92 Z3107 92),(R Z6944 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4460⟩,⟨⟨(R u1 Z817 1),(R Z5404 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z2224 107),Z6172,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3505,Z7457,Z3505,Z3505⟩,Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 Z1426 92),(R Z5548 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u121 Z2542 121),Z6602,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4010⟩,⟨⟨Z491,Z5197,Z491,Z491⟩,⟨Z1723,(R (R Z5668 u100 100) u117 117),Z1723,Z1723⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z6810 u68 68) u83 83),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4295⟩,⟨⟨(R Z702 u94 94),(R Z5323 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 Z1965 104),(R Z5964 u68 68),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3321,Z7059,Z3321,Z3321⟩,(R Z4508 u100 100)⟩,⟨⟨Z1023,(R Z5423 u93 93),Z1023,Z1023⟩,⟨Z2260,Z6232,Z2260,Z2260⟩,⟨Z3663,(R Z7658 u116 116),Z3663,Z3663⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4826 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),(R Z5449 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2342,Z6320,Z2342,Z2342⟩,⟨Z3759,(R Z7830 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z314 7),(R Z4979 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2633,(R Z6694 u116 116),Z2633,Z2633⟩,Z4084⟩,⟨⟨Z555,(R Z5232 u93 93),Z555,Z555⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨(R u121 Z2957 121),(R (R Z6867 u68 68) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z746 71),Z5350,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2115 121),(R Z6028 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,(R Z7170 u116 116),Z3384,Z3384⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R Z5508 u127 127),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2403,(R Z6404 u83 83),Z2403,Z2403⟩,Z3830⟩,⟨⟨(R u65 Z418 65),(R (R Z5001 u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1578,Z5610,Z1578,Z1578⟩,⟨Z2680,(R (R Z6735 u68 68) u83 83),Z2680,Z2680⟩,Z4204⟩,⟨⟨Z615,(R Z5252 u100 100),Z615,Z615⟩,⟨Z1838,(R Z5831 u127 127),Z1838,Z1838⟩,⟨(R u57 Z3029 57),Z6910,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4416 u93 93)⟩,⟨⟨Z791,(R Z5372 u127 127),Z791,Z791⟩,⟨Z2175,Z6104,Z2175,Z2175⟩,⟨Z3447,Z7295,Z3447,Z3447⟩,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4923 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1305 30),(R (R Z5527 u93 93) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u104 Z2489 104),Z6480,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3895⟩,⟨⟨Z478,Z5044,Z478,Z478⟩,⟨(R u1 Z1666 1),(R Z5642 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,(R (R Z6780 u68 68) u83 83),Z2826,Z2826⟩,(R Z4259 u93 93)⟩,⟨⟨(R u30 Z655 30),Z5301,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5865 u117 117) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3198 126),(R Z7020 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4472 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5408 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z2238 107),Z6188,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3591,Z7470,Z3591,Z3591⟩,Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5562 u93 93) u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2560,Z6620,Z2560,Z2560⟩,Z4024⟩,⟨⟨(R Z515 u43 43),(R Z5204 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1734,(R Z5684 u100 100),Z1734,Z1734⟩,⟨(R u88 Z2908 88),(R Z6820 u68 68),(R u88 Z2908 88),(R u88 Z2908 88)⟩,Z4304⟩,⟨⟨(R u7 Z707 7),(R Z5329 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1990 7),(R (R Z5974 u68 68) u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,(R Z7069 u83 83),Z3326,Z3326⟩,Z4535⟩,⟨⟨Z1047,(R (R Z5427 u93 93) u117 117),Z1047,Z1047⟩,⟨(R u107 Z2271 107),(R Z6244 u83 83),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3675,Z7769,Z3675,Z3675⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4834 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5484 u117 117),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2347,Z6328,Z2347,Z2347⟩,Z3764⟩,⟨⟨(R u71 Z327 71),(R Z4987 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5590 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2662 u83 83) u116 116),Z6708,(R (R Z2662 u83 83) u116 116),(R (R Z2662 u83 83) u116 116)⟩,Z4100⟩,⟨⟨Z564,Z5236,Z564,Z564⟩,⟨(R Z1791 u43 43),Z5772,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2961 121),(R (R Z6879 u68 68) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4384 u93 93)⟩,⟨⟨Z754,(R Z5356 u100 100),Z754,Z754⟩,⟨(R u121 Z2128 121),Z6042,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,Z7199,Z3412,Z3412⟩,Z4674⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4867 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z5514 u93 93),Z1235,Z1235⟩,⟨(R Z2427 u43 43),(R Z6422 u83 83),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3858⟩,⟨⟨Z440,Z5007,Z440,Z440⟩,⟨(R (R Z1602 u93 93) u127 127),Z5615,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6742 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4224⟩,⟨⟨Z625,(R Z5256 u100 100),Z625,Z625⟩,⟨Z1876,Z5850,Z1876,Z1876⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6925,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4422 u100 100)⟩,⟨⟨Z803,Z5379,Z803,Z803⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨Z3471,Z7303,Z3471,Z3471⟩,Z4724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1341,Z1341⟩,⟨(R u104 Z2498 104),Z6572,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3986⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨(R u65 Z1694 65),Z5650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2830,(R Z6790 u68 68),Z2830,Z2830⟩,(R Z4266 u100 100)⟩,⟨⟨Z679,(R Z5307 u117 117),Z679,Z679⟩,⟨(R u104 Z1951 104),(R (R Z5870 u117 117) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7037,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4486 u100 100)⟩,⟨⟨(R Z885 u20 20),(R Z5412 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3620,(R (R Z7537 u82 82) u116 116),Z3620,Z3620⟩,Z4771⟩⟩,⟨⟨⟨Z267,(R Z4962 u117 117),Z267,Z267⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5572 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6632,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4038⟩,⟨⟨(R u107 Z523 107),(R Z5208 u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1755,(R Z5693 u100 100),Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z6848 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5334 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1996 7),(R Z5984 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3341,Z7076,Z3341,Z3341⟩,Z4570⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5431 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2278 107),Z6266,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3710,(R Z7785 u116 116),Z3710,Z3710⟩,(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4843 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1171 71),Z5496,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2384 126),Z6346,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3801⟩,⟨⟨(R u7 Z335 7),(R Z4991 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z5594 u100 100) u117 117),Z1553,Z1553⟩,⟨Z2667,(R Z6715 u68 68),Z2667,Z2667⟩,Z4112⟩,⟨⟨(R u92 Z584 92),Z5242,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1821,Z5780,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6887 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4399 u93 93)⟩,⟨⟨Z774,(R Z5360 u100 100),Z774,Z774⟩,⟨Z2151,Z6068,Z2151,Z2151⟩,⟨Z3424,Z7265,Z3424,Z3424⟩,Z4688⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4891,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1265 121),(R Z5518 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6440 u83 83),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3862⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1606,(R Z5631 u127 127),Z1606,Z1606⟩,⟨(R u126 Z2809 126),(R Z6756 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4236⟩,⟨⟨(R Z646 u93 93),Z5265,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1893,(R Z5856 u127 127),Z1893,Z1893⟩,⟨(R (R Z3092 u58 58) u64 64),Z6937,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4450⟩,⟨⟨(R Z809 u72 72),Z5397,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u107 Z2217 107),Z6154,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3498,(R Z7416 u83 83),Z3498,Z3498⟩,Z4736⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4941,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1393 u83 83),(R (R Z5541 u93 93) u127 127),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4000⟩,⟨⟨Z487,Z5193,Z487,Z487⟩,⟨(R u65 Z1701 65),(R (R Z5662 u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2858,(R (R Z6799 u68 68) u82 82),Z2858,Z2858⟩,Z4274⟩,⟨⟨Z689,(R Z5311 u127 127),Z689,Z689⟩,⟨Z1957,(R Z5956 u68 68),Z1957,Z1957⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7051 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4495 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z5416 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2256,Z6224,Z2256,Z2256⟩,⟨Z3645,(R Z7608 u83 83),Z3645,Z3645⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨Z292,(R Z4968 u93 93),Z292,Z292⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5576 u93 93) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2610 u82 82) u116 116),(R Z6646 u116 116),(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z4058⟩,⟨⟨(R u107 Z538 107),(R Z5221 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1759 u100 100),(R (R Z5697 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2949 121),(R Z6856 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4347⟩,⟨⟨(R u7 Z723 7),(R Z5338 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z6004 u68 68),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨Z3355,Z7137,Z3355,Z3355⟩,Z4630⟩,⟨⟨Z1082,Z5437,Z1082,Z1082⟩,⟨(R Z2294 u100 100),(R Z6286 u116 116),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3735,Z7800,Z3735,Z3735⟩,Z4803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23070 ok23070)
