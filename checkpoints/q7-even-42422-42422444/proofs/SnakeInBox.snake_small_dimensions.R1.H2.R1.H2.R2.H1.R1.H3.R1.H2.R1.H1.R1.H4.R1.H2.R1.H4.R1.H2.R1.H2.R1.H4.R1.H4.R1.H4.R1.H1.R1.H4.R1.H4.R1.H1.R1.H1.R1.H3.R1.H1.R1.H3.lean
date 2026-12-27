import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 1477237857281671176) (lf 1130514567077117972) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040960177) (lf 6789149506826970382372) (lf 16040960177) (lf 16040960177))) (node (node (lf 1155211) (lf 13691347020) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 15301640246) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1130525565012131902) (lf 5839151171) (lf 5839151171)) (lf 2007229)) (node (node (lf 10403111059) (lf 1035926877187244056) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869924) (lf 126457528238156) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1810651) (lf 7010429357724455305228) (lf 1810651) (lf 1810651)) (lf 3326235)) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 12819316910) (lf 8486529206778466173004) (lf 12819316910) (lf 12819316910)) (node (lf 16040911075) (lf 8781370836397368541204) (lf 16040911075) (lf 16040911075)) (lf 3211601))) (node (node (node (lf 1204363) (lf 10469212171) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 117659824472116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 1130525562596212762) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007251) (lf 7453250308979743342630) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 17046683659) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1035947767908483126) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 630578719991365640) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148555360443678910)) (node (node (lf 117108525670547) (lf 1116994970222805016) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 139652339056726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105785658223678075989245982) (lf 6272613637970259607564) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260711)) (node (node (lf 103914654638221) (lf 9150485866255372320796) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 9371981933915436531796) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 855765300040679444) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 12080734260) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 9150503893848021368884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 1130534359360454692) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007221) (lf 7453367404769078444074) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (node (lf 1827031) (lf 6789122469836043321352) (lf 1827031) (lf 1827031)) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 1117002666804314136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423445291032) (lf 7896125307828606435400) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6778806339) (lf 7010555458514021908492) (lf 6778806339) (lf 6778806339)) (lf 3473717)) (node (node (lf 4228112407) (lf 9372062967922403770396) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 9372063007504822370404) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726061) (lf 7453313350578433622038) (lf 15906726061) (lf 15906726061)) (lf 3408231))) (node (node (node (lf 1122313) (lf 442379) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 8634103146174271488052) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 138000118644778) (lf 7449731147) (lf 7449731147)) (node (lf 17114783959) (lf 882809987549134910) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715085) (lf 1053928081825431576) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 9150639005135377612858) (lf 1450129) (lf 1450129)) (node (lf 136353804878024) (lf 8781505937789120135176) (lf 136353804878024) (lf 136353804878024)) (lf 3260687)) (node (node (lf 1269787) (lf 1026940568519524376) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 8486529204579442917448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1603338648727339076) (lf 7010438369321756573716) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195205)) (node (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 1130484879725854732) (lf 15503843529) (lf 15503843529)) (node (lf 16040943847) (lf 7010555466210603302938) (lf 16040943847) (lf 16040943847)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 85771235328024) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 12080037940) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 1130496975025029142) (lf 13490495625) (lf 13490495625)) (node (lf 1949872) (lf 6789194542823244169252) (lf 1949872) (lf 1949872))) (node (node (lf 1155085) (lf 14362435670) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 17046683702) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 138002265931850) (lf 14295916739) (lf 14295916739)) (lf 1126034063100707004)) (node (node (lf 14161240211) (lf 109955995058200) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 117661971955796) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1810645) (lf 8191020978444014092300) (lf 1810645) (lf 1810645)) (lf 3178785)) (node (node (lf 18143888187405) (lf 102265050841116) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 9150621000632472748108) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805726941351) (lf 7010501419716539875348) (lf 135805726941351) (lf 135805726941351)) (lf 3342673))) (node (node (node (lf 1597587) (lf 1035913685531148316) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 128654940913716) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 1103483074513403936) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 7453313359374526644262) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 981894679258415176) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1053967664244621366) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 7010429355525432049672) (lf 14295916693) (lf 14295916693)) (lf 25770836088)) (node (node (lf 117110136348821) (lf 14227767320) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930775) (lf 136354072559706) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967038159) (lf 6789140486433576091660) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 8117288054694580748428) (lf 8486457122796149047324) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530505183301) (lf 9150566962934502342742) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307900137643) (lf 909808493958610964) (lf 130307900137643) (lf 130307900137643)) (lf 3244383))) (node (node (node (lf 11074084997) (lf 954862082686615563) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 8412670159695316156468) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886822541) (lf 1130507971215212582) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 7231979461982978293816) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1144039658134208523) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 7822320309438543102010) (lf 16040583343) (lf 16040583343)) (node (lf 14430134423) (lf 738665111048454152) (lf 14430134423) (lf 14430134423)) (lf 3260681)) (node (node (lf 1753239) (lf 1026932871938015256) (lf 1753239) (lf 1753239)) (node (lf 34638576050203) (lf 9150503904843137646664) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 828739304229896204) (lf 15772459235) (lf 15772459235)) (lf 3408183)) (node (node (lf 10625473221738958618640) (lf 7822230229749414133804) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907571875973) (lf 1130488177992351752) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 8191210135125922136086) (lf 15906676941) (lf 15906676941)) (lf 3228009))) (node (node (node (lf 9740205138888510980100) (lf 128652189450294) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 9150639001836842729524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1827023) (lf 138000521101360) (lf 1827023) (lf 1827023)) (node (lf 8121032761) (lf 104460584615998) (lf 8121032761) (lf 8121032761))) (node (node (lf 11879587985) (lf 900814488306286616) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 909801896888844296) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 1053968763756265496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 9371981927318366765128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1603338648727093284) (lf 6272586620770541846548) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457353)) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 15503909071) (lf 1130514566540247052) (lf 15503909071) (lf 15503909071)) (node (lf 17114718439) (lf 882790194729222170) (lf 17114718439) (lf 17114718439)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 196615) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 1053941275965177908) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 7231952429390097743908) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1053952271081603126) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 138003608223824) (lf 14430134419) (lf 14430134419)) (lf 8523604031)) (node (node (lf 29138736029715) (lf 119852807667736) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 128657088397396) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803997) (lf 6789077436038792790028) (lf 14832803997) (lf 14832803997)) (lf 3293473)) (node (node (lf 88521223397525) (lf 117658213859356) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8634040113371674230868) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 6494019607249497178132) (lf 66527500755045) (lf 66527500755045)) (lf 3473749))) (node (node (node (lf 872488965) (lf 11543863340) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 7822320306140008218676) (lf 11208532105) (lf 11208532105)) (node (lf 8634058123378647646346) (lf 1130496975964553252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056371) (lf 8781478932684030279718) (lf 2056371) (lf 2056371))) (node (node (lf 647179) (lf 981896878281670732) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 1144042956669141046) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 6789077433839769534472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 954862087519248530) (lf 15435874328) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 136354743648356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140202699612367) (lf 8191093036038052151308) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)) (node (node (lf 8117414157133615890572) (lf 9371909845535072895004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 9372062999808240975958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234498250) (lf 8191048005539336503318) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 9371900851529957670964) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097464460) (lf 137999850209318) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800631) (lf 7453367412465659838520) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 10469212184) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 8486403096093294919738) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761493) (lf 7231952413996934955016) (lf 1761493) (lf 1761493)) (lf 3195149)) (node (node (lf 18143619768329) (lf 1144026463994478616) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 8412670170690432434248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 855760901994168332) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 10805805200) (lf 918828887084285996) (lf 10805805200) (lf 10805805200)) (node (lf 125908377182341) (lf 1103483072902791176) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 882787997316579350) (lf 69826438324327) (lf 69826438324327)) (lf 3441003))) (node (node (node (lf 13490004101) (lf 918836587893719098) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 1035930175722176566) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 134702523088952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056427) (lf 909834882237677636) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 1026915279751708696) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 126457259802696) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 120407060603027) (lf 1144042956669141016) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 8486457149184428113996) (lf 12685058221) (lf 12685058221)) (node (lf 1099004218327990436) (lf 8781343814799604269076) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342667)) (node (node (lf 55528894275619) (lf 7822338316140471222316) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200178888) (lf 137998105378828) (lf 126458200178888) (lf 126458200178888)) (node (lf 17114718383) (lf 6789149504627947126816) (lf 17114718383) (lf 17114718383)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 116557561364504) (lf 1138821) (lf 1138821)) (node (lf 56628540137507) (lf 9150422829054728552500) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 1130496975293464602) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 7231979450987862016036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479126669) (lf 15704612970) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 1117009263874179126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (lf 140204310388927)) (node (node (lf 46732801187861) (lf 139646432886808) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 125358687682646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 675616916899020812) (lf 69825364418591) (lf 69825364418591)) (lf 3227941)) (node (node (lf 86322065875085) (lf 128653330300956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 9371927890719907987540) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760200) (lf 828743700665794580) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 7822338320538517733428) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 137999715794980) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 7453313361573549899818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (node (lf 1540295949585891350) (lf 7010456377123196321800) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3416479)) (node (node (lf 47830433718291) (lf 918844280247222296) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (node (lf 14899970208) (lf 7231889365801174908940) (lf 14899970208) (lf 14899970208)) (lf 3309873)) (node (node (lf 6375612447) (lf 9371972895929856196636) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 9371999951612480929882) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444022773874507946) (lf 6789140491931134230550) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 1116991672963498036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 9371909858729212428340) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1130514568553513002) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 909828286778523704) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 963856087935844376) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 9150539925943575281722) (lf 1450159) (lf 1450159)) (node (lf 16711868617) (lf 7453340364479616499720) (lf 16711868617) (lf 16711868617)) (lf 3326221)) (node (node (lf 31338296188949) (lf 1053958868151468056) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015911276715) (lf 8412679177889687191624) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 8781559983183671934988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506491)) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 137997836746760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538450182190) (lf 7010483408616565243930) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3285391))) (node (node (node (lf 106507) (lf 13422362631) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 13690830902) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 1103512762938409016) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 111057654382666) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 1144008871808172056) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 6124985642184786214924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 981870491076804746) (lf 98966515908636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 9371909871923351961676) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7010483405318030360596) (lf 61029942616103) (lf 61029942616103)) (lf 3457357)) (node (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485263) (lf 828750299346173984) (lf 140203773485263) (lf 140203773485263)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 137998642053140) (lf 1646789) (lf 1646789)) (node (lf 1949932) (lf 6789167521225479897124) (lf 1949932) (lf 1949932))) (node (node (lf 1269899) (lf 14227767303) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 15435874358) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151123) (lf 138001460822078) (lf 5839151123) (lf 5839151123)) (lf 1941725)) (node (node (lf 12013723795) (lf 1116991671687872536) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869908) (lf 128656551526476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 18143888236565) (lf 10469425180) (lf 18143888236565) (lf 18143888236565)) (node (lf 17047216314) (lf 8634103159368411021388) (lf 17047216314) (lf 17047216314)) (node (lf 131407143526567) (lf 6272631656766815633428) (lf 131407143526567) (lf 131407143526567)) (lf 3244369))) (node (node (node (lf 1335435) (lf 10470121500) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 119858847760436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1130534358689366042) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 6789194543922755797030) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 17046790270) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1053962166686400566) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 5534689829625983565832) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148555360443547838)) (node (node (lf 117110136283283) (lf 1144016568389681176) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 125358956118106) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967070935) (lf 7010483400919983849484) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 121506840682637) (lf 9150503880653881835548) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530236715075) (lf 9150639019429028773972) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098538) (lf 7453367392674450538516) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 900818886352863243) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275492) (lf 9371864822732938641460) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 1130496976098770982) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7453340386469849055280) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1144034161448697946) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (node (lf 14967038103) (lf 7010483398720960593928) (lf 14967038103) (lf 14967038103)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 954875276826345496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 8043699260418551283784) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 7231952416195958210572) (lf 7181492323) (lf 7181492323)) (lf 3506485)) (node (node (lf 6375596055) (lf 810742494550982700) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 9150639029324633423974) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 828744801788035094) (lf 1941733) (lf 1941733)) (lf 3457383))) (node (node (node (lf 40133852209157) (lf 1138742) (lf 40133852209157) (lf 40133852209157)) (node (lf 6862972516324592599178) (lf 9150611980239078457396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 1130534359763107882) (lf 1695947) (lf 1695947)) (node (lf 16577781975) (lf 8781532989073698357310) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 1116978477548142616) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9371999934020294885434) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 32437539397651) (lf 1117012562409111576) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 8634103157169387765832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1603338648727339044) (lf 7231799298206673846292) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227973)) (node (node (lf 12013854883) (lf 125355869110316) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 1130488178260787212) (lf 15503909065) (lf 15503909065)) (node (lf 17114718443) (lf 828747000811290650) (lf 17114718443) (lf 17114718443)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 94560952975371) (lf 548871) (lf 548871)) (node (lf 12148056197) (lf 954862082686631988) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 1103483073842315286) (lf 1663051) (lf 1663051)) (node (lf 1933488) (lf 7010555471708161441828) (lf 1933488) (lf 1933488))) (node (node (lf 24740152582149) (lf 14630469643) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 918844280247222326) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130525565817438282) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 112155286749208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 119860995244116) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810637) (lf 666609717644263436) (lf 1810637) (lf 1810637)) (lf 3211553)) (node (node (lf 1279039888305635348) (lf 109961632350236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 9150639015030982262860) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 7231862348601457147924) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 126455515504802) (lf 136351522422836) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 1130507970812559392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 828753596270444582) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 1026930675532202056) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1117018059967332406) (lf 3154468903) (lf 3154468903)) (node (lf 14832803989) (lf 7453151213295266594824) (lf 14832803989) (lf 14832803989)) (lf 3162371)) (node (node (lf 117110136283269) (lf 14362001432) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 7010501415318493364236) (lf 17114587351) (lf 17114587351)) (lf 3260715)) (node (node (lf 8117414157133615939732) (lf 9150539909450900865052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 9371927891819419615318) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962059) (lf 909808495569223700) (lf 131407411962059) (lf 131407411962059)) (lf 3277151))) (node (node (node (lf 13221568645) (lf 954862086377865268) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 8486457135990288580660) (lf 101166882259080) (lf 101166882259080)) (node (lf 1062970472097464516) (lf 1130514568285077542) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 855785089639366712) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1144039659006836836) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 7896107285733515526202) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 6789149491433807593480) (lf 16577716439) (lf 16577716439)) (lf 3293449)) (node (node (lf 18143619768341) (lf 1035940071326973976) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 9371864833728054919240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 7231979437793722482700) (lf 15369789635) (lf 15369789635)) (lf 3424567)) (node (node (lf 10625473221738958618640) (lf 8633886968994110799916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 1130491476527284232) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 855766399552307222) (lf 15906676909) (lf 15906676909)) (lf 3342697))) (node (node (node (lf 9740205143286557491204) (lf 136348770959414) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 9372062981116543303732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1958095) (lf 1130525564072607792) (lf 1958095) (lf 1958095)) (node (lf 1693419988264484920) (lf 1071961172301447230) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 792721505079361672) (lf 954857684640038936) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (node (lf 1558295504352788506) (lf 909801898499457032) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195157)) (node (node (lf 85232590957989897477251082) (lf 1117019159478976536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107381) (lf 9150639012831959007304) (lf 12685107381) (lf 12685107381)) (node (lf 125909316706469) (lf 7010456383720266088468) (lf 125909316706469) (lf 125909316706469)) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 139649520484396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117661570236610) (lf 137998105182220) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040911055) (lf 882790196339834906) (lf 16040911055) (lf 16040911055)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 196619) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1116991671687888948) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1130525562327777302) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 7453313358275015016484) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 15301959780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1117004865827602486) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 138004682096720) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 29139004497941) (lf 125351036895256) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832738461) (lf 7231799293808627335180) (lf 14832738461) (lf 14832738461)) (lf 3326241)) (node (node (lf 88521223397517) (lf 119857237147676) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 9150548947436481200212) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 7453250299084138692628) (lf 57731273498697) (lf 57731273498697)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 8486403092794760036404) (lf 12416589991) (lf 12416589991)) (node (lf 8634058124478159274122) (lf 1103483074781839396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 7231979452087373643814) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1026932871938015243) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7010438362724686807048) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 954862087049461892) (lf 15704342552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 139653278580836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1144036915530088654) (lf 738667311682322444) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3522861)) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 9150612001129799385178) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224444023324234498218) (lf 6789122477532624715798) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 1035926879670681652) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 8043744285419708792884) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1130534359494672422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 882806687403638840) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 900805692213133336) (lf 2214731785) (lf 2214731785)) (node (lf 167129056133136) (lf 8633977048683239768122) (lf 167129056133136) (lf 167129056133136)) (node (lf 16711868629) (lf 828737103596027912) (lf 16711868629) (lf 16711868629)) (lf 3244301)) (node (node (lf 31338296188951) (lf 981901273039798296) (lf 31338296188951) (lf 31338296188951)) (node (lf 105016045559987) (lf 8486457146985404858440) (lf 105016045559987) (lf 105016045559987)) (node (lf 15504007331) (lf 882782499758440460) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 1335331) (lf 1116987273641377836) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1130504670667014152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076833871) (lf 909809593470238742) (lf 61030076833871) (lf 61030076833871)) (lf 3457387))) (node (node (node (lf 13490069641) (lf 981886982677020730) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 1053944574500094006) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525584) (lf 138001057972280) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056411) (lf 909834883848290372) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 1035922479140667416) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 128656283091016) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 120409073885339) (lf 1144050653250650136) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 9150539935839179931724) (lf 12685058205) (lf 12685058205)) (node (lf 9003074083391570215076) (lf 6125039689778361270292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375437)) (node (node (lf 55528894341157) (lf 7896125292435443646508) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178882) (lf 1130534357749841932) (lf 126458200178882) (lf 126458200178882)) (node (lf 140203773485287) (lf 747685504442744864) (lf 140203773485287) (lf 140203773485287)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 125351036649483) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1130507970409906202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 855774096133701668) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 16643981323) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1035945568885194806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 7010393326728413020168) (lf 46734814781461) (lf 46734814781461)) (lf 140204310257855)) (node (node (lf 83417800140907063963435012) (lf 12482723864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 126458199326806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913148743045081579550) (lf 6272586616372495335436) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407)) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 1859779) (lf 8486529211176512684116) (lf 1859779) (lf 1859779)) (node (lf 1621361843598295112) (lf 8191183112428646236180) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 1144008871808172043) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 7896125296833490157620) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 1103503965503078436) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 7231979454286396899370) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 1035944471856726100) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (node (lf 1540295950055694358) (lf 7231817306008113594376) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3449251)) (node (node (lf 30238650343447) (lf 954873077803057176) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136309) (lf 136355146301546) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 2080595991) (lf 9150620974244193681436) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941739) (lf 6789149499130388987926) (lf 1941739) (lf 1941739)) (lf 3506533))) (node (node (node (lf 73735) (lf 102258474139655) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 8486484157588052852788) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 138000118448170) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 101162049732664) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 981870486713761816) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 8634058113476532584506) (lf 11879686289) (lf 11879686289)) (node (lf 1745097) (lf 855758701360300040) (lf 1745097) (lf 1745097)) (lf 3162383)) (node (node (lf 31337759285257) (lf 1117009263874179096) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276699) (lf 8412697192288196706376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 5682272796012252938260) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1130525561388253192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 7453205266386399789082) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309935))) (node (node (node (lf 221195) (lf 13422362635) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 14227767350) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 1130511271360757822) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 122052770775120) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 12080021528) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 117661435084876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029609626) (lf 6272559594774731063308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 981886983818403978) (lf 8412526031313100505116) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576148527) (lf 8486484170782192386124) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012188368994) (lf 7453205263087864905748) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3490125)) (node (node (lf 10773348923200854310916) (lf 9371900847131911159852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1103483073708097556) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 7231979448788838760480) (lf 140203773452495) (lf 140203773452495)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 9150620983040286703660) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 1130488178931875862) (lf 13490495625) (lf 13490495625)) (node (lf 15973843120) (lf 7010528450110397169700) (lf 15973843120) (lf 15973843120))) (node (node (lf 1400971) (lf 14227767307) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 15704342582) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430150867) (lf 1130534361105285182) (lf 14430150867) (lf 14430150867)) (lf 1941693)) (node (node (lf 14161207443) (lf 1144013269854748696) (lf 14161207443) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 136353133035596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853197) (lf 7453151215494289850380) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 18143888236557) (lf 1116978477548355612) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 9150611993433217990732) (lf 139650796044462) (lf 139650796044462)) (node (lf 15504007335) (lf 6493992585651732906004) (lf 15504007335) (lf 15504007335)) (lf 3260753))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 125356405981236) (lf 11745419427) (lf 11745419427)) (node (lf 129207314784459) (lf 1130493677161185312) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056439) (lf 7010591501604692099110) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 918844284475113544) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1117012562409111606) (lf 3288719399) (lf 3288719399)) (node (lf 186922681532436) (lf 5903624711100845686792) (lf 186922681532436) (lf 186922681532436)) (lf 1148555359906676926)) (node (node (lf 99516339626117) (lf 13422362648) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 126458467762266) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967070927) (lf 7453205258689818394636) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 121506572181645) (lf 9371864809538799108124) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505150531) (lf 9371999948313946046548) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545428901930) (lf 882786896194338836) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 918833285130780683) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 7896161325630509187124) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793849485) (lf 1103483074916057126) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 8191210149419573297200) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 1053967666459263076) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (node (lf 2023639) (lf 720650714149552136) (lf 2023639) (lf 2023639)) (lf 3211529)) (node (node (lf 1237138) (lf 963882476215304216) (lf 1237138) (lf 1237138)) (node (lf 16644513972) (lf 8486421118188385828936) (lf 16644513972) (lf 16644513972)) (node (lf 7181459523) (lf 7453313345080875483148) (lf 7181459523) (lf 7181459523)) (lf 3522869)) (node (node (lf 6375858207) (lf 98967589650476) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 9372063010803357253738) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941709) (lf 7231979443291280621590) (lf 1941709) (lf 1941709)) (lf 3506535))) (node (node (node (lf 9739988966106397196292) (lf 112159514787894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 8634112153373526245428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1130507971886301232) (lf 14966972619) (lf 14966972619)) (node (lf 1144050661371723990) (lf 909831583702794302) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805715081) (lf 1144000075715018776) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9372062984415078187066) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 882780299124572168) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 50031738724379) (lf 1053967664244621336) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9371972920119112007752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134550210374361710628) (lf 675621314945531924) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342661)) (node (node (lf 15235080355) (lf 126455380754476) (lf 15235080355) (lf 15235080355)) (node (lf 15503843523) (lf 1130496974353940492) (lf 15503843523) (lf 15503843523)) (node (lf 16040943823) (lf 7231979445490303877146) (lf 16040943823) (lf 16040943823)) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 98965375057944) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 963869282075590708) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 1130504671606538262) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 7453277329477995986980) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 14630871130) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 954873077803057206) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 138002266128458) (lf 14698602707) (lf 14698602707)) (lf 8523735135)) (node (node (lf 1220629) (lf 116553870131224) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 125358553464916) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810589) (lf 8781316788803793485836) (lf 1810589) (lf 1810589)) (lf 3244321)) (node (node (lf 1279038238836817932) (lf 112160655638556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 9371999943915899535436) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 8191093040436098662420) (lf 16577781927) (lf 16577781927)) (lf 3391829))) (node (node (node (lf 873787397950750852) (lf 810742494416699403) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879637157) (lf 139650057355316) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 137999447359520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056419) (lf 8191183122324250886182) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 1053952273296474184) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1144039658134208566) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 666607518621007880) (lf 14295802005) (lf 14295802005)) (lf 3187075)) (node (node (lf 810733704834072708) (lf 14630469656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508503) (lf 126459138850916) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114587343) (lf 7231862344203410636812) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 9371900838335818137628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 9150611998930776129622) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411962027) (lf 6272586621870053474326) (lf 131407411962027) (lf 131407411962027)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 981883684142137396) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8634031088580233429044) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 137999850012710) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 8191210153817619808312) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1144040758518464614) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 8043681238323460374586) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14967038103) (lf 7453250292487068925960) (lf 14967038103) (lf 14967038103)) (lf 3326217)) (node (node (lf 13745439023113) (lf 1053954470104891416) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 7896161336625625464904) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 7453340366678639755276) (lf 15369789603) (lf 15369789603)) (lf 3522871)) (node (node (lf 1297054836638023696) (lf 9150395803058917769260) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 117111747289221) (lf 1130494775062216712) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 9740205143287027277830) (lf 12482723851) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 12482723894) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130507972423172152) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 999903577860980798) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1204243) (lf 963864884028997656) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 119860189937736) (lf 3691405331) (lf 3691405331)) (node (lf 121510733373595) (lf 999873890375827464) (lf 121510733373595) (lf 121510733373595)) (lf 3162391)) (node (node (lf 85232590957989897410068490) (lf 1144040757645852696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 7896161338824648720460) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820260036) (lf 7453178241490100633620) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211)) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 126457663258818) (lf 1130525561656688652) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911023) (lf 84669375315994) (lf 16040911023) (lf 16040911023)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 1138712) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 1144013269854765108) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1130534358420930582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 828752496758816804) (lf 811059) (lf 811059))) (node (node (lf 112709673787525) (lf 15435874315) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 1144026463994478646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1130534363252768862) (lf 14698569875) (lf 14698569875)) (lf 14093884494345342271550)) (node (node (lf 46731190542357) (lf 126450682740760) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 103914654638235) (lf 125354795368476) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 9371909876321398472788) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 7010591491709087449108) (lf 66527500755017) (lf 66527500755017)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8633977045384704884788) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 8191210143922015158310) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1026932874555457612) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 112162668904506) (lf 7449600047) (lf 7449600047)) (node (lf 1540295950055694418) (lf 7231799291609604079624) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 16643981336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 128658296356966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826977) (lf 6789149493632830849036) (lf 1826977) (lf 1826977)) (lf 3178801)) (node (node (lf 2214846487) (lf 9371927859933582409756) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 8634112174264247173210) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224444023324234301610) (lf 7010483406417541988374) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1053941275965161483) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8634040095779488186420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 1130507971483648042) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798647) (lf 882806689014251576) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 918820090991050776) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9150485882748046737466) (lf 11879702701) (lf 11879702701)) (node (lf 1761481) (lf 828737105206640648) (lf 1761481) (lf 1761481)) (lf 3260685)) (node (node (lf 31337759301641) (lf 1026937269984591896) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559979) (lf 8634031099575349706824) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442819) (lf 8191264172823892541452) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 2617548835) (lf 1144008871808253996) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1130507969201946632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076833839) (lf 8781559988681230073878) (lf 61030076833839) (lf 61030076833839)) (lf 3506539))) (node (node (node (lf 109960827576452) (lf 1053944576715079738) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055082509) (lf 1144016568389681206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252492816) (lf 134702523285560) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056379) (lf 999906875724660804) (lf 2056379) (lf 2056379))) (node (node (lf 5570224147) (lf 1053936877918584856) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 120409073868947) (lf 94568469331996) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 9371900864724097204300) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820014244) (lf 6272613642368306118676) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391821)) (node (node (lf 55528357404677) (lf 9150503889449974857772) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646665) (lf 1130491477332590612) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 7453250305681208459296) (lf 131407411994831) (lf 131407411994831)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 136348770959384) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 112162266251316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455107) (lf 1130514567479771162) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 8191237164420267802660) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 16644137080) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1117010363385823286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 186922681647172) (lf 7231754255613330292744) (lf 186922681647172) (lf 186922681647172)) (lf 140203773386943)) (node (node (lf 83418980732527781374738436) (lf 954865381221548056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 128657222615126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913288357382577569822) (lf 7010456379322219577356) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211559)) (node (node (lf 103914654638229) (lf 139648446742556) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161633475) (lf 9150611997831264501844) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 828743702276407316) (lf 1925227) (lf 1925227)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1144008872681259052) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 8043699249423435006004) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1130525563267301412) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 7453340383171314171946) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 1117010364661170262) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 693629114774667272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3514795)) (node (node (lf 47832447000599) (lf 1026930672914726936) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 139653681234026) (lf 66524279136281) (lf 66524279136281)) (node (lf 6913040483) (lf 8191120057635816423436) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 4228112411) (lf 9150638988642703196188) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 9371981942711529554020) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726117) (lf 7453250300183650320406) (lf 15906726117) (lf 15906726117)) (lf 3539301))) (node (node (node (lf 188423) (lf 102263909990454) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 9150566944242804670516) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1130525563669954602) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 999900279326097464) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 1026906483658555416) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 9150566947541339553850) (lf 1450157) (lf 1450157)) (node (lf 2040021) (lf 8191210127429340741640) (lf 2040021) (lf 2040021)) (lf 3211535)) (node (node (lf 31338296188937) (lf 1144030862041055256) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015911211163) (lf 9150566955237920948296) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139264581) (lf 5903633724897170210836) (lf 57731139264581) (lf 57731139264581)) (lf 3350935)) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 1130534357481406472) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503584176538449985582) (lf 6789149501329412243482) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342703))) (node (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 14362001462) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 1130514569895690302) (lf 5704933443) (lf 5704933443)) (lf 2007277)) (node (node (lf 12013707411) (lf 981883680853491736) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 119860458373196) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 6493920523659648335884) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 8043618171440365453450) (lf 8486313007608072929308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216705591) (lf 9150566957436944203852) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 720657309608706068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539277)) (node (node (lf 10773348927598900822020) (lf 9150548925446248644652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1130504671472320532) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 855771895499833376) (lf 140203773452463) (lf 140203773452463)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3277185) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 9372062976718496792620) (lf 11611185285) (lf 11611185285)) (node (lf 1646729) (lf 1130494776001740822) (lf 1646729) (lf 1646729)) (node (lf 15973843120) (lf 7453250307880231714852) (lf 15973843120) (lf 15973843120))) (node (node (lf 1663115) (lf 14228217940) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 16643981366) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1130534361507938372) (lf 14698586323) (lf 14698586323)) (lf 1810621)) (node (node (lf 12013756563) (lf 442392) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 139651667968076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853149) (lf 666609716033650700) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 15944730714125) (lf 1144000075715231772) (lf 15944730714125) (lf 15944730714125)) (node (lf 17047216302) (lf 9371972922318135263308) (lf 17047216302) (lf 17047216302)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527)) (lf 3293521))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 1130496975696117792) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 7231952430489609371686) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 963880277192015879) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1144034160575987766) (lf 4228259887) (lf 4228259887)) (node (lf 14295916741) (lf 6789068426640514777096) (lf 14295916741) (lf 14295916741)) (lf 1040505)) (node (node (lf 117108525670533) (lf 13690830872) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 128657491050586) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114587355) (lf 6272631652368769122316) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 8412670146501176623132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 9372062998708729348180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 8191237155624174780436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 918833289358835764) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 8043735278220454035508) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 1130504672680280102) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 855780693203468336) (lf 8121147495) (lf 8121147495))) (node (node (lf 113261375783050) (lf 1117018061242564708) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040452263) (lf 7527172404258653405242) (lf 16040452263) (lf 16040452263)) (node (lf 1761431) (lf 6789140484234552836104) (lf 1761431) (lf 1761431)) (lf 3227913)) (node (node (lf 14362534034) (lf 981896874993221656) (lf 14362534034) (lf 14362534034)) (node (lf 1531963) (lf 8633995070778330677320) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 828739302619283468) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 1318945) (lf 7527082324569524437036) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 1130485978969063432) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941677) (lf 855766397941694486) (lf 1941677) (lf 1941677)) (lf 3178857))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 9150620987438333214772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 1130514568956166192) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 909831585313407038) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 11543085080) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 112163608428616) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 8191237149027105013768) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391763)) (node (node (lf 85231410240267290920763402) (lf 1117018059967332376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 8634112164368642523208) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603336999258325028) (lf 6125012668180596998164) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408201)) (node (node (lf 12013887651) (lf 128654404042796) (lf 12013887651) (lf 12013887651)) (node (lf 15503909059) (lf 1130507969470382092) (lf 15503909059) (lf 15503909059)) (node (lf 16040943791) (lf 8191210137324945391642) (lf 16040943791) (lf 16040943791)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 102258473893899) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 981883680853508148) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 1130507970141470742) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 7010591500505180471332) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 15301640199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 1026930672914726966) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1130534361910591562) (lf 14430134467) (lf 14430134467)) (lf 8523735103)) (node (node (lf 15944596496403) (lf 117653515976728) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996995733) (lf 126458065109076) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 1279039888305586188) (lf 116558702215196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1614019) (lf 9372062994310682837068) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846502) (lf 6789149498030877360148) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424597))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 7527172400960118521908) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478226456714) (lf 1130494776941264932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056403) (lf 828753597881057318) (lf 2056403) (lf 2056403))) (node (node (lf 253963) (lf 963882479772155980) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1144040757645852726) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 5903633718300100444168) (lf 121510330671253) (lf 121510330671253)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 15301640216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 128658162139236) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612375) (lf 7453223273088327909388) (lf 140202699612375) (lf 140202699612375)) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 9150548916650155622428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 9371972927815693402198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411765419) (lf 7010456384819777716246) (lf 131407411765419) (lf 131407411765419)) (lf 3342687))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 9150539922645040398388) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 1130525563401519142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 855785091249979448) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 8412616119798322495546) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804653068439) (lf 7010591485112017682440) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 31337759301653) (lf 1117004865827602456) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414164371814563866) (lf 8043735289215570313288) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772475619) (lf 855760900383555596) (lf 15772475619) (lf 15772475619)) (lf 3178809)) (node (node (lf 10805813393) (lf 11543167020) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 1130496974085505032) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 882787995705966614) (lf 1957999) (lf 1957999)) (lf 3391851))) (node (node (node (lf 9731907717) (lf 12483387450) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 981886979388424246) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 1130514569493037112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 1071961172301643838) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 981879282806915096) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066955) (lf 999873891047030792) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 102814874558611) (lf 1117021358502264856) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 8043735291414593568844) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820260004) (lf 693635711844433940) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244363)) (node (node (lf 55528357404707) (lf 8412616112101741101100) (lf 55528357404707) (lf 55528357404707)) (node (lf 126458200129730) (lf 134699570495500) (lf 126458200129730) (lf 126458200129730)) (node (lf 17114718415) (lf 6789140497428692369440) (lf 17114718415) (lf 17114718415)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159514787864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1130494776270176282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 8781478931584518651940) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 15436177510) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 1053958868151468086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043744303020015894674) (lf 134706147213416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310388959)) (node (node (lf 46732801155093) (lf 136347495350296) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 119861129461846) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451415) (lf 675616915288408076) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 121506840682651) (lf 126454307012636) (lf 121506840682651) (lf 121506840682651)) (node (lf 1663171) (lf 9150566961834990714964) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 7231952420594004721684) (lf 66527500738633) (lf 66527500738633)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 1053936880133685292) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 9150485879449511854132) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1130514568150859812) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7010555475006696325162) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1053954470104891403) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 675614717875765256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211)) (node (node (lf 954862087519248516) (lf 17046683672) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (node (lf 1810593) (lf 7010528436916257636364) (lf 1810593) (lf 1810593)) (lf 3244337)) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 9150639022727563657306) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224435015574619766954) (lf 720658410730946582) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1053941278180196404) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9150548929844295155764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1130511270018580522) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 909828285167910968) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 954848888546885656) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 9150503897146556252218) (lf 11879702701) (lf 11879702701)) (node (lf 2040023) (lf 7231979435594699227144) (lf 2040023) (lf 2040023)) (lf 3293453)) (node (node (lf 18143619751945) (lf 1035944469373550616) (lf 18143619751945) (lf 18143619751945)) (node (lf 105016045559963) (lf 9371900862525073948744) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 909804097522712588) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 2886000675) (lf 9150422824656682041388) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1130514566271811592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438291503) (lf 6272613645666841002010) (lf 69826438291503) (lf 69826438291503)) (lf 3539307))) (node (node (node (lf 1138699) (lf 1116994971498381370) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 13422362678) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 138001058168888) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 999906876395864132) (lf 2056429) (lf 2056429))) (node (node (lf 82814444134824463330082835) (lf 1116987273641295896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550824099) (lf 139651399532616) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 6051198665889813790732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 837755303000948874) (lf 9371720694350722990108) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 851282596235411612) (lf 9150548943038434689100) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1892455) (lf 6789122476433113088020) (lf 1892455) (lf 1892455)) (lf 3440973)) (node (node (lf 55528894275589) (lf 9371864818334892130348) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874309) (lf 1103472078591655956) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411994799) (lf 7010591498306157215776) (lf 131407411994799) (lf 131407411994799)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 810733704162213916) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 116560312827956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 137999044706330) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 6789167522324991524902) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 17046683655) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1144031961552699446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 186922681647124) (lf 7453115184498247565320) (lf 186922681647124) (lf 186922681647124)) (lf 1148555360443678942)) (node (node (lf 99516339626131) (lf 1026922976333217816) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 136353804124246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382309134366) (lf 7453178237092054122508) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227943)) (node (node (lf 121506840682645) (lf 8412616103305648078876) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 9371972926716181774420) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 7231979442191768993812) (lf 61030076604459) (lf 61030076604459)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 12080021515) (lf 2483200005) (lf 2483200005)) (node (lf 12416589961) (lf 8633995059783214399540) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104460) (lf 134701181108260) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007253) (lf 855777394668585002) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1026940571136852058) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 693629116385280008) (lf 1761491) (lf 1761491)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 1053952271081603096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 6375596059) (lf 9371999917527620468764) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 9150639028225121796196) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726093) (lf 7010591492808599076886) (lf 15906726093) (lf 15906726093)) (lf 3359079))) (node (node (node (lf 319495) (lf 442375) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 9371927873127721943092) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 134701583761450) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 882809985938522174) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 1035913683047514136) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 9371927876426256826426) (lf 11879686289) (lf 11879686289)) (node (lf 2040009) (lf 855758702970912776) (lf 2040009) (lf 2040009)) (lf 3244303)) (node (node (lf 10330428900450345598984) (lf 1117010363385823256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 9371927884122838220872) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 15503794371) (lf 1103463281961631756) (lf 15503794371) (lf 15503794371)) (node (lf 13503584176538181550126) (lf 7453250302382673575962) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3482023))) (node (node (node (lf 614411) (lf 13690830859) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 14630469686) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 138001460625470) (lf 6107619411) (lf 6107619411)) (lf 2007261)) (node (node (lf 14161191059) (lf 1026919677798285336) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 6789068428839538032652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083)) (node (node (lf 981886983751221386) (lf 9150395794262824747036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 9371927886321861476428) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400238713586335782) (lf 720657311219318804) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3178833)) (node (node (lf 12148056227) (lf 8486484153190006341676) (lf 12148056227) (lf 12148056227)) (node (lf 1477237857751474244) (lf 1130507970007253012) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9372022478413690945710) (lf 855771897110446112) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p29921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7405c4f2d869202e479681669d2b11d474a86da9f1f0af43014f8d81e203bc60b8f07180d3e2e04287f09f1319c433a808504fa09a27b4cf6903913e1e7b386d29eff01f412a4f7b8cf619dc3388675053e0a747abc2b704d51fc633886750fe11d4e3ff87529e3f1e243ae86d88e5b1cb43d686d698cb0204071828b1ead1fc60f082bf04d51e863ff87a08f1b1fcc3f847518dc602e2375cc1b1e0e303a374c7ff0f190d3e1738302865b0b9c1a6424f9eea046e08d867105ba279a08dc11b0ce219d4560417b85ce0c0208dc34f0dd205ec3aa87f30e961d44401873b04da0ba47c48f071e3e303c7ac8c55049e046c6248c6518da0cb43754c65845e08cc61a826f18c9046e78f826d1eb2315403e8f07181e0cac636811b04de09cc6328be7047e2f540718f07181e020c33986710cea05fc7998029185606d479c8457018e10cc15e8c7d08c232127acc0830ce219d47c3411b98da020c13686710cea30d4180823d04722f54632811b17ce09c462a81db04d1046e06a8f7f1e0e303c7be8bff01de05347ac8f7b02351bae7838f1f181e0174041826d0c3a1894338867518920cc419b8f8b186a08c40ec822d17aa09a43368c651efe055462a80d504e201945f386c51efa1ff45ff86eb01de046c19d8b3a9f173bec318867b0c3a0cdc0f683191e3e19c407d8bff05fe28a27c4c6e90cde19d41c18c1a9f0f09a47c2c0271df505ee374817a9f070adc7c0c2c30c0d3d4611c860a8dd319bc338834f06fa2cf21a7c671150905ee1a6834f05de0ba4173824f02f63c7c37446ed81b611ba374c26d18362f547838c0f0e362f9c06f8f511efa064c5ff8c2b02963c1c60780df1ea2064c61581b51efa2ffc02e813f0dda1bcc3fd87d90dd21c8408d8f09007e31241188c348e3709cc1388c35047631920bdc6730cea3c7c60d80831e0e303c38d8c2b02fe3ccc07d8be717fe032c0a6817a8e373c1c60780d302a205ee7bf805b00ca1b0c36287fb0ffa1c6c3758f091892046c5f3827304e230d41168c648237020c33986751efa2ffc08d818102f53df604186730cea3df27bfc0830ce619d4018803317ce2ffc7bec0fb033205f2792c2c905763c923a7c0e10e9d3dee37587fd0d893de660c859f18392f6e5ed8bc89eef280428b89fc9eeb19dc3054f739dee3c927b8c0df1ea13dbe61381b3036a30647838c088e4f1fec3934f6d8ce619c475c8c589ed71fac38f4f698e1a3d9e3f586c69eb3017c7ac4f6580ba02e479f81428d5b02e436d86ad0e6b1cd41694f6385520b4a7b0c8030ea13d7e59d8f5d8d4e2cf27adc0471d653d6601980648da31ff43684f118c323c443d94bb98d1a2ee27abc04f013d3cf679e871e9eab017c7a44f4788d23d1a7a9c0b901221b6c3fd86ce9ea30204022809e9e9f011402381ae9e9b1b7c05c4f4b88ca14ca7a4c1d7043d3d1e339866f099a14ca783c0831e0d3d160328005027d3d0e79f80b88e731ce405c4f418fd61bc279fc6f11e7b1fac36f47398dc23ac409f46b58d6a1ce2780c07b00fa30623a7c08103363c021a0c05d05fe053c1a0813f0e9e3cee3fd86ec9e73017401a80d302a23cde0328f0381723c0c36146ff8fb21bfa78acf150e353cd60dd813e9e67064c7914f318ff61c6a797c7fd0df53cb637d8f2b8ffa1b72794cf251e4f19d433782bb07093c9633b86049e4719d43398f21810605ea78fc6750cde0e0a78ec66f07093c6e37987d90e413c6609f80651e2f1bb478ac7fb0d853c4e3fe86ea9e23200c3f04ea7810e3a9a787c6f503ae0874786c6b50e451f3e3ff87ce9e171c8c05c86b50dc53c1e33a86731e0d3c260eb821c9e0f04040bf4f05859a02e439a8f038ff61b6a780c04d013d3bfe75c8c8e9dfb02f41c24efb8cea19cc77cc08302fd3bde33a866f05920e123a6c5e90d411afe35f874c9dd73bac3a84ef583c6079431c4ef381321152778c16503153bbe3f7873d8ffe1cf2776ceab00591d1e40187469dd7200c39d4ee988f6127a773c13d06651f963f286189dcb1c0c3c7c7f30f1d3b8e33786590d413b8608481070c713b7e09e86b989d21e8435c8799096d1e7e32c86f78c7619b235ec6bd0ded1b06360879f09cd1e9e3d387b10eb13b7624e84e71db71e2c76cc8030f3d1aee3cd84e70d761e8a76bc4b51dab1e2c3cbc8030f2d3b4e33a836306ca0bdc1324ed186063b3e3a186bd0f26127a39fc7f30e7d3b3601380290ab13b2e2898099039e06b2764c1e905860992763c13d096d3b1616082629d870afc1324ec18b7e1414212844a9d7f11e424e4ebd803600a41ea4ebb86c63adc04281db05820992142c1db050a098a749c3971d253ae60438463072e10ca167c2cf0e361fec39a43678cea0db41b34eb78cea0d9a75ac3ed0cc60faa759c0e500e93ac63ec86f29d5f0dac17883189d5b030c0164eab83ba077c31c4ea988c60faa753c46508653a9607281d09d47180c30582bd1d4311b40634e9f8a16114274ec45908e53a6e072840900e93a6628584549d2f27a41b68ac29d2b1fec3bf4e93810e118c2154bdb97ae13945ed4e918c8208342ba462f8b9a18bc3108e8f8a260dd43444e8d8a261a22745c1e104c53a263f787b58ffe1ed2743c50b0d113a1620784ea9d07162c73e480190062002740c10902f139fe244848b005939f60f082bf0455) (ReplayFast.packedGroup 6 0x316c7e88f8904d6099c0188c39003a009c0e9826d1f4207e404782fd022606040968c0282d71ff43b64013802619cc337816b1e5110be04282b7018d095e043842e82d711a4009cc3d00f6016c339867100260a0412b8c81189206fc75c8c7d0a423ebc63580b90db61b743fd87fd0d861db40b5838b002a3ec41fa87288a4319bc33882bd0bfe1cdc2bb8c8318aa0ff41558bec850319cc338845b08b23eb212bc1bd002630f403d805b05023ebc05c86e10fb21eac12b8c4e883703a406342578ce219cc75c807b037a016c05c86dd0ffa1db461e866f0cea095c5af852106922b7c20d81bd00f630f436e87fd0df60d240b680ed1f821fc626381468a431b843ec87ab0dba1ff43b681bd187a01ec29087f096bf0fd403d81bd00b60e2c00a87299f8e0fb212bc6dd0ffa1bec36d87fb0d8606f461e807b00b63f6c12b834902da0014034441b88361ca212bc6710ce63ae436e87fd0eda30f403d866f0fe2095c3498b5f17723db420a8403086e315a5dcc2b70e6d0a060de807b00b619cc3378671057a17fc75c85770e6e0a045dc81bd187a01ec02d86730cea0ac405c86dd0ffa1db45f683fd191a318420a843906922fc443980e3018d2fb602d80b90db61fec3618069000e3c2a140c1bd00f6016c1408bb998a20ff46218e95055a02e239bc6710cea021413382df85be031a140c015037a01ec02d82b11e15004e61e807b00b619cc33786710186031422b8013190206fc75c846b18fa3ebc63580b90db61b743fd87fd0d9e1db40b5800905022ee462a42818ce219d4140826717ce09b421c809282d7106c20a8c5508720a045f3401388ae30f403d805b0ce619bc3388675037a11ac7d780b90dba1b843fe87d90eda1eac75c816b002614841a4841b15be1ca63498c8a8a433f0c12bcc8b18ba1054140843917d9004e02d8c3d08d6115c03d81bd1f5e02e40b586dd0ffa1bec37087d90f56321c39b83f50dbe1fac38f838b002600540b6834904ae12cc1f78577043d095e0de8457018a030c3388675190a14846098c5d04d6131c7ec416b8dba1ff439486fb037a01ec77f87f104ae05aa643c1bd08ae313e6278fc318a51cde33886731d721b843ec87ab0dba1ff43b681bd08ae30f47ed816b1f8606f422b80c5018630f403d873682d71b743fe876d0df606f422b80bf018630f403d8eff0fe210541a48435086e10e40b58c8717e6060402880a08e6f1cdc645841b18b9148634985209fb71b6c3fd86c31f613f6601381469e7f02e479f81409faf19cc3388433810e10ca7eac32f0b3e29ca7e9c2b9018d3f465f5828118b53f2e1fc846e9f370ae47cd4c85837a01ec6424fc980b619bc3388fc89f63016c0048068987b30f4620c6730cde11a479447f18dbe1fac38f8c63010a1fc462983791f5e016c338867518820adc0ea826b043a009c197814518293e9e1638f9a9ef30cbc78c4f498ce619bc2368f29898214ca642c0f3065e3d92140c2b7050131ae7948c8498cf00c40494c3780b619c433a80850fe209ac625802b03a6076c1598c37017200d436d8f0b0ff615dc7d34c3d9f7219cc3388eb918ce322c03d805b1922035c22c8c3d05420af41648c6b190206f43564c3d98ce3244337867508d630f462e8f49037a3f5a7a4c66f0ce217fc2bb8c671916116406b807b00b63e6c62782ab1f6130f633886770cea021413380c705be182a39bc05b0ce219d43f8826b189e076c1588f7918791b1e36387eb0e6e0b4a633cf49057a0a8427281bf00f619cc3388eb900b6322463380d708b61ab27a4c6790ce619dc3388fcb1e92021c7e84f498cde3d247ea4fcb9e921394337867508ce3f4a7a4c6790ce619dc3388fcb055a3d2404384671fa33f442174f4989ca06fc03d805b0cde19c464480d708b602e436f87eb0e3e11ac2ff85771f363d246254fcb89ca06fc03d8fcb1f9a3db27e5c6710cea316404287f104d6074c7e54fd7870a32027eac4e50cea3f4e1c28c7c9fa310cc1c88455018e038c7ba4fcf8aee11ac2ff4fcd8cea021433882c304d600ac339846708653f2e02d866f0ce23224625846b01ae116c1588fc98bfe3f1e2bb8f0a9ef302e401a8f789f8b2ee463e4fc1982a3f046424fc38d2614727e0c0f3069205b27a2c6931e891b9637280b895c70d2433786710cea2b8a7dfcc1309ca304277fc6730ce23bfa7dec6730ce2320475c84e518f93eee7b684e518b93ee633b86029f6f02e47bcc6db0ff61b0c0344c23849e3de4611441b8b3e106a4dac6730cde1a4c27289b49f6b3d9c3c14ae38b3e1a3c5714f9b8cde19c47cd4257855a0d24009801502da104c12b42cd84de0b327d9c6db01713ec60eb8f0a9f5f3ebc15982b518913ebe62982b119093eb675c8c8a9f4f1b0c7d34fab8b3e2b6a785cf0b043d2ee62cf8bb89f53116405c4fa787da0fd403447e38ffe1f8c30c4fa58ce619bc33a8a7f16560df455d4fa180b63e827d1c0d300db016c0364fa1806a01927cfc15101a60a9478c4c4198c63e246204f9d8cf214e27cdc58b0bfd3d162cf8c8a9e33016c7a287ad0e46087400880071e313d1602d86cb0dea3d1279ecf3d04413cae00b80b91e561aba7ccc2bd0bfd3e567ca8c229f13076c7c44f978986051a7cac34918c51d8e3f587629f2703e40a24281810219c433a828104cd3bbe777817a9f23)) (q (ReplayFast.packedGroup 6 0x3dec19582fe849f020c339867502fe009c36f80ed1e4606440748f3302c2093c78383410cda104433c867708a21b6c1408c6f1822053c60042ff85fe270a1a0c23f06811b7e33886751ead1b6e37886790cee11441408c59191e30446448be900fa070409f845d01a23d0a336c08308270af446144118de621a21a0cfa5002619e433b8bcd17ae2f1c197840f08a229e205cc08b1e0e1bc40b0801301721bac5ea8c7d189230ac0da823f18da0cac1a0807f18921cdc62a8f090e461eb43718c7f17d63ea21a0c2dd1eb10a067d28281081e29e41978c430b3e314a05cc08b0dbe039c11f823b05ba3d640458161049e19d439b80b918b21b6c39440b98c5a18c40f58fa51e0e1bc40b0824f010619e433b807f0822104c207866d0e5607043798a7908a2112c7be80450682075c78487230f5a1acc3c380b900ea0fd41da802d01da005c3768bf5007e3092376c6ed02a631ca1a0c6f303822fe46238c2f1f1a0d0205cc6e30dea02e409f80ef17ea036c601472b8cea301c60683270e5329b412989ce8cdb18b430e86770ade189433686f11886309c7b78c0918b630c4630832f01b607547858a870e3f164454046f386520cbc62346f180ba017c60346df82c2093c7838083002619c433a8bcd17ae2f2c5e382b1036e0cbc36f8bdd0b3e2f3c15b8f8504d51b7e03f805f002619c433a82bd17b22f8c22c80b90dbe1fac38f86f10446074c0eb826b179d1bc615e866f0ce23f3a045cf750de2022c009823517911bc67ba808b00261bcc04580130de21ca404582351f16004c5ee8ae3179d1ca6370808a8de708d45ea46f1846a2f5a370c46b1f4d1b761378f0486930b0c2ff421f80be087a12ac6e10171022e7ba8fb9011611ac5dc408b8116095460d81c1136a3d1c6024255837a06ec36e8f47181d022e39b8f0100262fc43948c230eda022c5ea8c7d189231ac607859f17b603cc02f86730cde19c45518fbd08d214cc2598f0f0285022e39b86730cde19c433a83490116312c6088c8f00be075c079832f14ea29cc34985d11916088c23485330e4612cc3d686f50285022e39b834910ce039c0458871065e2b8c60a408b869219cc33786710cea216c42e8a6f14e6104427282810b3e104c0798c53192a11a40eb8533096632140a186f30de21f643f586b10e561bf400b825502ce00bc045826d0302027c5f9487195c6314a433c0130ce219d45e68bc71faa2f723b6c72918462fc439b80130ce619bc5e78c5518863024631805f01e60cbc3b684690a6612cc0a186f30fb21c8411d8c3103aa08723b6c6730cde31747dd8693154d1ca65f880130cf219dc15e8729049e306c60e8bc9182e301460f80e7065e11ac063808118262d7a394cbf110ce11ac62082bd0cf219cc33b876d01ce031c040845110e231f47de8c7f0e522f9a438c6730ce219d41a4885d10e621d44388fbf081e0cbc6254bdb865608fc6364869980e0c9c606476d802619cc33a8bcd178e2f545ed876c90cf0af400986790ce619dc3388bcf18aa31646218c0901ce0cbc23580c7010221a44338c1388a2103c4324bf1898e05225f5cc7f01b630aa5f1c0131796036c5ec47378e6e0ab41558c488e6f1cdc62a46db98960c9c637401380263c9433a8f1d00250a061408c1480273dd40098fb88503167c6044013802619ec33c86730cea0af436d82811f492d7e33c86730cee020c040808717c611443948c1c95b70b847e947378562310a140c2bd002619ec33c86730cea0a0436dcc1b01063c8c0bf80fb08d61b6a140c2bd002619ec33c86730cea11ac1408c1f01063c8c0bf80fb0db72b6c063428188d63e9c338867316be11ac75c866f057a17fc2bb8737055a01f4009805b188226d414080b90db61fec3bf8beb189632341fe8bec97d72d7c009824f081e3a725afc01301a6032c06b8c2d17d63ccc60f4737802619ec33c86730cea1cdc7c58c1901063c8c0bf80fb08d63f4c56dc0e301d206c239bcadb057a004c337867108d617fc2bb87371eda316c6218c6100fe116415883fd188226d45f64adb8196035c7e849b5838207146098f071841004e0098f731e4e004e61e801301aa032c06b89b515b52b7e16c80c695b719cc338867518d231fc6498fd106922b6c2cf8eb9191126d600980d7019603540648c6917d60af404088c388d6031a3b6c349065e29ba37dc57b0fc61f02009cf750df6004c33a82b91e391bee37d80130eda3e9c4618c411901230e7c58c3d188219cc338867518ba325475c83491f56322a3b6c0131f1630f4339866f0ce2230c3b68c5518d63ae47e248c38df63e6c009476d8df6004c15c8f8b187a0584339866f0cea1c5407480c710e6230c3498f948e5310e445847158a2a3e7237dc46b1f711b760de81bf1901004e79380128a433cf405c41f985563c22009c01318fe004c339866f03f2115c79486730ce23ae4648845f191107e662081bd00f6004c0fc8521187a19cc33786710cea3ae464986dd06922b6c7a28ade8dbb19c43398eb9037a01ec64886dd1eda0adc61b46dd987a19cc337869311861b7406382b718b51b760b0867b0cf2038c0748fd1185a06b40c289b48a430af439b8c4d18b60ac40eb8fc883f306f40098c3d00f6016c339866f0ce219d406180c508d63ebc05c86db0ff61b3c36187151922324c3498adf0692) (ReplayFast.packedGroup 6 0xf52397c7cd0e5d3c3e775834e86cf097c1b34f0b8a9216c2784c505084a13da783c5071dfd3c063e687729dff05cc27c4ec98f1e127a762c12709613b0e2a6854b00593aee24384f685bf0b5c16f4eaf86da1a22754c6a51d4317c42f785391d37073c0634e9582520c7a745cc8f0a713a0608c818c9bcf0b9c1a84db183b609926d7c07f00fa32526bdc78d0fa1349634d8362992b14fc2d34c9388f613aa648c2c106ba0e22647c08101c2031a646c6850d0e112a645c50509f932261c7840307d5321e02880a0990b095c21983911d31320e64281bb190532166428daf0386379a642c1c1037a07146d84c83837e06f46e444f1839e13c2367cf3b0d9d320601b80d507f601a263fc54f0b6131f628681b098e71404285817900360282637c045014131b6080814498d7123427b4c69820205da229c5cd08a513c6278873698cf0ca409f4c63820e0bc40bb4c61891a140429184f698b703ec0c8817698af034401e843d01252fd62de8bf498ab05dc790810909ed1bc62ab86f098a716042c3863898a31a143014c4f8a221a22626c39b073218e2625c07d055a3cb2624c3730631310e285844a98833c5410f4c3d872a0f5261cc1330a2206b261bc7c90f46139a61ac52d185d30c62958c2f8bde1a7a616c40700e930ae23483f2984f116c3b54c258cc214ac3514c2380620fe421e806718433e1c0484c1f8d9a306e3c48474983316fc2db4c178bf21a7a60ac5bb0d11304e15d8380982316ec607c5e30b69303629e856698130dd42e3829c980f04bc09b80fd063130162f280c6980700840a24c0181f2051a385c1cb01221b4438548678656219a5ffc2a50af2176a5fcc2c91d412fd62a485b697e716ec2db4beb89822f9e23483ea97c70b9c1a54bdd887a0242358c1411d621ac25edc5f1018d2f6626083ea97af0e3c1ea4bd580560f5a5e9c63b0d110b3e1528579059e087a5e7c0bd07011ec63d883808987130c0a44bcd871e0fca5e5c5350d3d2f26259857707e5059e1a38166978f143c3444bb99ece01a25afc6410c760d12571c6b70e751cd679887348f630b2434f43418ed60d022cdc7b10b352a9e330869e85330b24461429585321a1414a4293809e03841498aa38342027a53ac69d05920e1a539c02702060c6c10b4a6f8592031a4e1c347070126d67b3806c90e73d9c0324871871e0f620d1c1a103461a221cac395072618e2403c1bf0ed5200e0328f1710cd1ffe15182d28ffb0e041c182c90ff719843f9c52b0d3d1fae3a3873a8fd3131c1f547e780be3c2a290c05f0a411f960da8f388fc3035c7e547df88b611d23eec6751d751f6e0da8f9e8fb301e4633406980b601a2032c05b00c901ae02d806a80cf016c033416780f6059a10ec05f0439024e03c809282d301ec0b4416d80f605b2047c079011d105e03f84168447017c111422180be08820a1c05d0285050602e8140827f017409f441580fe105220cc07f0831024603c809085ff19bc17f47c98fe61f923cdc7f30f351d2e3f9874a8f6f1fcc3db40f78ffe03da3bac7ff0ee91ec63f587c88e331fac38c476b8ff63eca355c7fb0d551d7e3fd876a8eb71d7c3ad47458ebe1d12399c75f0e651c1e3af87068f3b1ec43ce47938f621e4a3bdc7b10ef51c163d887048fa71f7c3e947c38fbe1f0a3bcc7df0ef11da63ef87688f731f7c3dc46b790061ada3e6c8030f991efe40187be8ebb1d743ee47cb8eba1f2a3d7c75d0f5d1e263ae87888ecb1d743b247ad8f5a1f6a354c7d90d511eae3ec87aa8e1f1f6438746af8ffa1aba3b0c7fd0ec11c5e3fe87168d53201c35446198fd21862373c7e70c311ade3f0861881ef1b9c07b40178d6e005a359c6b3002d1ac635880168d5f1abc00b46ab8d56005a434c0d30de7016c37941f980be07e2433c0f300ba3cd23a6c66f0e9921760428ec890b702147614771810a3b12142c085050910ae043842a814f020405340a38102028a2b7c63d0add0c76320831c863f190418f442d810e10b2218c087086116ce33885b284d702141354263810a098a132c08504c9099e04282668edb02147454269810a09a2352c66f0d491a8633786a086c719d41b1469f8cde1a7a351c66f0d4513e633984f88b6f19c42db44fb8ce613ea27ec67309f913de33984f681430204050409f8102027a052c081014915b631e856c8aeb18f42ba45718c7a15c22b9c63d0ae512c631f84b08b6b19c42da45b98ce216e22d8c6710b610c6e320831a8643190419043198c820c621b4c67506d10d9633a836486c319d41b0473781063a020bcc08302f105de041817682fb020c0be44ff8ce613fa398c40b01711b7e04286de8e5719047574729872e3aa2391c04b1d35004e0098bd68e37004c5e946f980262f52379cf6900c91bc62aa802c8ddb16fc34446eb8e821b8e3ef8730835316ec30541a783521a1c0d346e186e2173414b46db8d0a182a336c66d030a060c682466d9a4a061c6bd461d8a1610462e6844a86831dfc23942d1854e0b4217fc5e30d490a061958f18849f1d743b8411b8ff61be205ccf2701173dd404581610172046c11a80b91f16004c5eb8bcf0dc2167c5ee417f80520f6a05cc08b02c2020c009867b0c3a19cc318867501723ccc791817f0322009c36f8737049e1bac5ea8c4917ce2ffc62a823f04761c6c636831b186a))) (q (q (ReplayFast.packedGroup 6 0xea442183ad09b6212285fc36306d20db442e4aa381c22a8a85ec5490b7a15ba820c1d7208138f623c8e3d217142ee1d68fb8a17311e425c50b79d6e09f43ee50b594360cfc4924c6f81be31ba859c48709f142c62a9802ca15f0e3421b841490b7078442d43b180860fdc2af83b08e6314341ba8730a15b076411550ab84be0a5a854c051013d429e28784b0a14b14ac81950a388f61272385c0390e1515a60f685688e271c4c850c78908e5427e786821ea13b13cc0bc428586aa0a1284dc2390add42662828450a12f06240668090a12b1a2c1c3470b83121c2a849c1c70a2a14e23edc32f0fb5424613a8092a11f170c812508d83aa0872845c7950e8a0c22844c0d5054a1dac79f86c3000a0192843c1d70fcd42167fc85689eab0aac7aa47318b8e1a22009c73100253286674843b1941420e33586b70fd942062a3856e9d1b19047464f7985623de283fcf3b027d400631e9000a0fb10942d8507b8b9a027422a507983aa417283bc7b520eb07cc2b450138cae11e480984a0a0d70dbc83550738b8615b2838c53d0ac141be2e58688a0db3e84361821b0ed536ce57183009abf3c9c7b64ca382a6328a658c14b196135766ae815d02a2055c6af4d5d9b6635dc0aa8d5c9b6705340ad8db29e37088c78d8142a0d7141c0b981aaa0d31cf4181506786d61a22746c3731d1941962838688a0c7045c82f90619fbe0d3a6adc1131ab5417e08b8f56a0bb0a943f3428182aa0a020f5c6330c6e07aa82dc1d50566087a5dccbb90f05416602280df00e9415e23583eca0ab02fc05e869d0bfd414e1c8842aa0a3027c051904f86de3a32826c4e502d9023e151808ea09701740e18750a09303840c9809ea08f123c822c39f0c71410e2798e92a0830aac11144c9820a13240a3503f8382050a81ec4670b560e7c216503b9d3640b281cc7d30b4140de3e987a4a06b321474f4a498f9a1cea4d3c161069925ee20585a08abb1cec3a286b70ff2157433548ff91fe25ec46e8117134d25ee089811912a923fe47f897b022a292280dc08d203540ce2f490318cbe1a7a182c3ab094a1e443ca87b90e8a159c30a8304a05f0eac308c53f0ac1183e30786111da140b62868538a057123479a84f6a0530ea42cb8560a04f1a1434181ad0356013405150258a8e15b2811c77b0f753ca62b7856d00ae3ca2796c53f1e5a1682810c53f203f1ecc3e685a0a03b0dd42e6809d05350ee61dc83c90059406e0c78ee5094505fe00d817ea033014405350179c3e38a42cf8e30a02b14fc2b18f279e4e1ef2108c081010a172c108829c9883310403450138f161e5c25b5011822a3d5a3a6c65f0e99403e086849e9a2f021c041850709f5344e8078d17086e344a807c4390876373a806c65b0ded38d67268dc9065638d2805c5cf0d49303e2dd8c0e9c73103c71c5009875a401e37390058f261272801c7930dcd40062e186889fff144c2284ffd8bc21812691c5011a453fce28585c51fe53fee2b18ff98f721d027fbc2e502260c0a7fac2e50605386e6a882731c353506139826f1a81382e69582711c153fce043808108a135d629f85629a47021c041852709f534860428d231a4206140c38d749a43348c040808519f6060c6904ff18a7e3fbe12985a29fdb103c273484b810e020c2818fdc901b3fb4425880d02322062425c1150226212a7f6c809103e045c4134d5b9ab633c40c28d5c9fd7195c7734fe98cae04f408a84b71c7b3b5424f4dbd84a6103c6de8e3c9c43094c2078e069b7b36f41978e209fcf14fc1298fe5881e169a7f1c47b022e3b427f0c3031fbf1d143ca4c398102008400c80831872069a6ecc081010a37627eec48709f93f6e23f8e849bb3171c14d4dd784a60d442d18d798fa61d5a6b4c7b90ac1348e04080850106346c6eb81891ad1303e0438085181d347668e8fdb1af2061c6914d1d9a3a376235fc6bf0ff135ae2f186069a3b35ac0c48d1c9fb7060c0c28d009fb319843514fd580a2028a306c60d0c2612d27e8c1e703d218e27e7c63903d23ada7e5c07d05461d42355c05f03aa1aaa7e4c42d086614147a14fc7856207147a64fc5886e10f46a64fc386ba05da7dfc46b07e13ef615b827d03b6098a553c04900e91fce3f98fbf154e3ef27e0c6a716713efe2958fbd870e0aec3044fbb891a3bfa3f9c4d7068a1fcc0e8837305920e1c3fe85ef1f653ee629f85669f673e9c06380831d6d3ec621c84371a051fce31582f10fe52aa629e854315513ebe0708d06811f09c4047472d80a604ca047c08f0e5a3dfa7d6c58b04553eae31587f305e2135c1a24fa99f6a11c27d3c0850582031a7d2c5bf0b653e7e28381ae9f3b03bc0798cf29e7f017479f4f9b80ae00b23f9c38107060b243f94f9581360a6a7c6c101028d3e2e2608f8988d20fc279ac4631e693e1e1ae82c107013df61ae87709ef7134426a83d485230a447b9c0e301453dbe3428683035614d427c4f6d8a7a158a7abc479093d3d1e3df87b29e8b14243444f43891a13e209bc0fb02ed04c609b801b02613cf616083869e7314942164f35872e0fb2796c5610f6e1f42780c5c30c150f76780844087a70f4c00f83dc9e530e441ea4f278e8a0c02792c42518c13c8e1788eb69e3b1ba43da85610c26127278cc48709613c5e108831e9e2b1e3c25243938c6615bc2b680570726) (ReplayFast.packedGroup 6 0x2c1c59990f9875a43fc85d87bd8f761ef43a2879321f20c1a87fc1ed05ba0a5a745c0870a023bfc16f8e8b053543f605e80c505ae10b414d801f014143ee2e88a26a1f3185c25150f78b9e180a85fc79309493c5685d9023088102be78a90bf015e169278acf15217f18ec8794f159e2a18f48794f159e2a02be1b686750a0243cc85f8621015d3c567af824d04b242ac20590eb1e2a2c144cd811921ee2cc278ac6a721d62c1c4ce8b33075a046478a8c94a1ef32541d68f159e2a1f4287ac5cf06f21a926c0cc6f053d35c66b88d81030a3432879c5011d5d43c624a817509f143be16e860aa1db0eb475f50c1872e4302855c50702e642aa7cac4670bfd096612c8087083e14141b68eaf0c460d8416f8f950592181a7cac2df1f2a031a757c6751d5d43a633786610c713b1616e860684ff09fc3034121824200b23bdc087005a04b43bd483b8a1e0f3476244238fa21edc30842598846096441d8602a1af2cac826c6a716513b263d3835084b3435c12c836d0cea43b42858bd30b4b413458a425986da096433a824d081643a4876850b17a61a2431e8f5f1d921a9c4cd8b2902321692764c99d16562ccc08c847b1d9232522d2c47b093e1e443c587d31db2169434684e6a1db0db433a90ed0c363a1a876c36d04b219d461786a308660d641ce839f072218e47d9867f01361152874c67521d2142c5e990eb9bea28aa874c6750a1614e477f8c8f1909439e013802904d6031421950e58052007c09950e386762a02870c10d0605437e247802c9077119c21983911075437616f86069dd73bac5f150d7a1ae180a86dc7930f75435e23382c321ad43661cf83910ad9435e135802b086543561e09024a1a71fbc39e86e90606185c24f50d1841215d2764cec90fa1433e08c811711c9433601682f92197124431c50c98cb230ba76dc47b19263b6c24e4eff9dfe30ba863c6a71339430e08c811711a142fe3518eff8c361a2271ec4670c0d108e2118e3c8c5f0b0481d4423884614143174423810e108c20f90bf013a0dd40b890c304d600b415b8efea18b379c775817aa187076c16f829ea17f14140b9862f8c5e13e285cc7c90fa2169a857c3ab1d7d38f671e850509f2141433986210d1209fc30550ab89f218843398eae9f030cec7fa4e3d883e3e04282836d04ba05d421180870a72074404d8e3ca12f1f243e84fbb83a214e27c0cfbb02ee009c135842f1f01424616e8ccc8eb71d6c1a8507b86762a12828d08b094941363538b129fd31a9c5994fc783c20afc1354fbb817a09ac01381769e1719643514e3d9c7a00b277fc207053d38f622a805705b60a7a705c63d0d1137d63538a2c989719d48284a73837a312a07cc0f914e51c2e3248e3c819b0334385408f819e023a6a0cd411c15377e02f8fc69ab318d485f4d558c9242e26a6c5c1215500ee01d90909a7b06fc8264bdd81a22f7269cc2bb0835349e23c8fe898e714346394c678382319a666c5c50c15308e0688c228fbf036c3ef4c1d8a0e432a3ebc5030fad232622c90ae90bb00e484b483b8a2641ea419c2c71f591f662838fba8edb032c3ec473380f619c4339807f1d7230722dec5bd1e150a16160828484230dc410844f58b5a2172054c2bf0ed901de2dd80a900f601e403f84f51a3e01f469d88331aaa1ccc2e385c300ee0314132826703b60d746978d4d08d635643528693119207cc41d4077815213d403b8079015201f403f84f51a76171c2e18733017a09940ed90c291ff099416182b70c1101de03c807d00fe34ec03b842f0c1101de03c807f00fa34ec03b88548ef70e4425844f58e661dec21a90c908c602a403e80790d061ccc3bd84351066171c27a88ff1a7a170c03b842d0056007c1c880c7042e34e469382d900f201f469f86090abe0b242f888c90d2234da47fc463108b095c216802b073a3bfc13444f5908a1ccc3bd8435218a02a439985c70ef610d423184f4909f08fc30444f580f201f403d8d1b0b861a0c12b842d09ea00ac0148391042e34e46938d3f025a157c67d84b111fd211639985c70ef610d442780c51089213e3bd843504ca00ac86046f38d061a7c3528629015f0d7427c40a98e6620cc86380a90d06038429c40a98b8e1dec21a80a3009a011405281810152000c057807b00fe01f44278ddf199a364c0c98df502ae1bca427c4350146013c022801d10b6213a865c17309f5431e399877b086a431c864c0bf1089431e3bd84350b8e028c862c01f2183118c21648b78d0a1a0c434c17309f218dc75b484980f601f46f348338e661dec21a8003015e01ec03f807900fa171c42488b71bbe34ec419804f0146029c82480df03020664434483380fa01fc70385c30b8e20ca434cdf51b2633340ab8868916f212439985c710b622dc05e826503b60b842e1807f00f24304861c8331a5d430606f8244916f22dc234842e916f01dc30488b388da215616180c6906720cc417484f84ca0adc12248498e661dec21a8465108b0e5c21646c78d8e01a2421c46909823222419c1f3112120b60f982788faf05cc859477b8b861dec2e288b28ef717142e3807900fa20cc2dd81f3116e09e43978dae8e6716ec42a85c3109e36bc3ea877b00fe01e42e288450882171c416807d0fae1ccc421855f04f1210e2e1884f0b7621546d787d10f6e14fc2e288450ac2)) (q (ReplayFast.packedGroup 6 0x44de17b82f9005944d60418081035d44ce325864914f944c65438339126944be19d833f120d44b615b8264a1c311dc30b90e1096144ae2e18bd2a253163c893c46b07d543562e490d4a24b1cf43cc5123872210c2890c04d013d41de83b87ee931b171c757477b85b20902317c0af0c7e19d4043898d0a1214e43178257086203140158029003e0e741c8877b09620dbc0c886890b8e447476983870c5630ba88fc04d01c6027a88eceb706c60b04132462f8a1e171431f8c4b1d5e18ba88dc63506c118be28785c50a723eec3174e899d1219aa88cc54d040215ba88bcb07011a27aa4c6c0af0fae121c28190f1222e17144c64a35946a3ee288bcfbb085a00ac00f877a9f7702fc7dd51158a06121c02b8053096143662e190d8a227170c301511188fe420a887c7ed0cd544361c38360a2170b7414f510985ca4022883d0050c21440623c90fd875640bc802d0050f753d76343850d1eb943ee23d90c988f22ea2779c5131de542fe1d68eda815f02bc75c4b47875a0eac5a3504f822e127a824c47b07561272625c675209d18be0438433190a007c0708aa31896412404f86231d6e18bc1b1504580ae0f62811c161049a3ada80fc3ad1e393f8601582649f3309941b04f8f81c2027a7aec1791d6d3c9e08a89049e2b272c7ca48b793ba2c345878a7b03e61644172833b1abd211626f8ae88de71a0c45b884508ce1bca057c0af0b8a430277fc24d19293a2e26f8ae69d03045c70ed0bf0f75369e34185389b1b18a43514d2d83da0e8482840af9a5a02ba6c4c5431a630b9432a86b69a5b1414434898c9a570b843054b838a8617442bd4adf8c2a1682530c2e5060128d67fc830893973e3c30549b19f32182a4c6c5391f7603a4305497585c2031a434c67506de05cc86447d58e0a1f523bbcfe120bd13b61708ade86af43ec51643538b2e40ba12cc6590d3d02be0578357220209641a98b1108162c344ee8a7b03e60b94276874106020cdc19d879f16250d4e8808a1f04b302bc1ab835304b21ddc4cc8353081621a44ca899b12ea263429f865903e61a7c85d85cf203d21a64ca8975131a36244c1477792f20d4e33a850706de21a477f884484b30d5c81980af08160d4c12c8b0313ce2cbc59a83ad03e6023429e84412046159a12cc0af06ae0d4c08c840b0eee09644d8853f160a29e44ed865905ca07cc34f83070b9e40e43a049b1875a13b43c884a489db14fc3e98d2c84b3102c1ab80af06a604643bb8aff13c602340c08087166213b412c8f0b085a0dfc0158029003e031c10b80a7026a33dc67d826f05c233f23bec3370f3d1dde08c90330a021ddc29f89b1075a1df404689e5139e16447c08ff90c2126c65808a7913b616447c081f31ff51dde08c8a8113c62bfc59682e50c963e0404685430e761d0c35b87051d010d4e819840b06a628fc4e58a6114ca0eb4046853d08821ddc3db878f0ac216442c98a69146a136475f8a5486a740cc20589b1170614fc69583ad06a6023422087730f9a34b687b85a086a719d41a989cc9a5719d41a98a40970719d453183538c76096432c8f0b085a14041ce839f17a60d4c31c49b1943a28944e28a27011a0eb42c88441204618421abce8b10d226c44c791011362287c1ab8b82973f013c05343579d1621a405786750b4a277412c8af9161a1404216808d03e62f4c015801f073a029c10b84f91a620d5c3488d2a970726c40578e8b1382287c4348b75174e27ec5cf808d03e62e7c5ba8259085a00ac00f8391014e085c6968b578752137c5ab49c18cce16924d8ce8b10d22e0c4cc9101015e3a2c4348b8312f236344ba840b131a26c44ca853f03e60eb412c90bb085a1ecc015801f07221f3410b8e1d0d1a16824d8c98d138226e40f983ad21761eec26b87931d7e26c26c6c869218d36260f982e5171b0cec5c3cf27217521a6283836f10d12e0e88080af170e28a408c818108163d745c189e7011a2cbc1d685010ef92e0e05789db17062e342808d889b170e748224b87a202140405790fd170e369c2059107023206046c5808d1e2a1df41d38b3109be2bba6c5caff1b1307cc87880af0cea2c1412c8bd3085a00ac00f839d026a085c27c8d8d06ae1a446c44b878a02369c20580af21fa441c08c818121e22e1c0468f150efa2f041d384df16c92e1e5c78b8703e60964216802b003e0e4409a82171b160eac26f8b4a9b4f140405790fd0816441c4ed8119030244244f183ad1b4d440e88183029b4f43c4057867513d209645e9842d003e0e741c8813509f2369c1ab86911b3d442605789ea8efb046422087770efa1e3c38384a31d033a0423b816109f1441e3539105160e02345998f1583e60eb478a51058d4e27aa881d0bf0e8543f687e9101a1b2096421650fd8a0202bc33a840b21d62f4c512853f143a0eb44e2808d08821dcc3e685a10b9e3142879c08d0881432627c90ab8c421a227c1c745060d3a2e05784ed84b210b40158f8304c909662338602815f0db433a808704b242ac0578e8b17a613b41b290f321920b7c30550f3a1fa0e1a745c36d04b242ac05790fd0cea43cc74585a4a1e70db412c90ab015e43f433a90f31d163d7a879c36d215643f433a8e8b21e51fae19887eb1fe943e67fc8306a1e70db487590f30c7a43e408c90ffa18e266a87cd0ff160a43e459850ff8d4e) (ReplayFast.packedGroup 6 0x5cc0b084df164e27ec5a390a30f163b6458e847f09d2145c59e49fb952e2e9235cd1a902e60dbc35c88fd172246a40b0836f08fe27ec28b8a5f1db613a43d1878f21460eac7454a5f88fe470450f49fb88fe46a40b0836f13f6280e76d8b0691fb2c5c29f88fd161611e43278afd14fe442451148fd96fe280c5cc8a5f075a11e40f990048d7346a40b9816106de23f45ab84df0d722e465848edb15f51ae61b7851708fe1ae476d8ede8d73145c23f86b914f52d5e1b78b0b15fa0d0c18d8319021a07b48e648fd86de44e48d4814702e623f45ab8b951db62de25abd1a902c20dbc23f89fb1db6254454a847f02c214348dd813d0a2a137c29c83d3169606441d5831f0636441c6e7823d07fa32d24fdc9fb16ea404c74287a30f6e2d5c7dc48fd96fe2eac5cc83ad08f212743c887b9217607b447e4099815e465c04c44b788f2195c09e91bb096e05843cc81ab0dd2403a04cc36f228a143433a8b910b8a46f4746886917ee026486b90eb13d22c7c28b91e503e645143ee8ea3187521a62e28868a3cf193c3288a9c972319d450385c51d1a29ac0f9886917ee02642e286751d1a46f41b791450a1a2e448f2c1931d4614e25fbc5c51d3e18bc2328c84972329ac5d3913906de1f7488e801d12e604cc08b8bf690d314341b7817310d20d8c75b8ecb0a4a3e9a54bcb91152e461c4ac518d8a2e46ea8c3c51708fe46ea809c1ed03e6294447ec34306311df605f8532815f0dbc05786590efa404c32c91ec8efb186c8de40af86de02bc3be88fd20272c4c59d8ba99db62c1251ec3ab169123f6379836f228a2edc5cb8a0117522df429f8479075a12743c887b90ace07b40f98a5d063e2a940868963027a478428a90128efb1bcc1b791450c76461c0b0877d11fa28f48e091e10a2a13a43d1873f0f1e428c1d6918ca3832be45888a7b16123a1429f91c09dbf13a43d1878f21460eac54591bb127123f647e8a3d88f611fc58448fd86de137c1e986f30c76461c0b08f8d2282451447e8a3d150a2c748f086571dbe24ca51ec36f1db6479a47ec4df15f247a453d8b0915d2103c1d491e51b991df637988fd164e2c2c4f081f30ef923f61b786f3228a3bfc51e8a53148e283c1d6865708f2478424e85150f161e5c47e84b6a3c70eb48f140afa32e02ba8f5d1e10a5a031c04c9034a33f0dfc2f886a0815f0dbc8a291ed232646f4320867d23d614345898b3b163e14fc543865705ca467c80387a3074202ba8f5ca4f23d605848f0851509d21e8c3c790a307423bcc75151ed8de62ca28f5c36f06c63adc7658fa70a5a47828cbc36f0a1a465a3beca7f0efa2c5a76fc5151dbd47a65c88a9723c2195c28a8edf12b1479e77f8a1c8d73195c35c91e5827a24a28f1c3ab168547862868ea10d3d464e23d847f17251bce1b791450a1a05cc2938363183a21a41bf86f31d96464c06351dfa06e3a128d8d1b1060143e60f990f91f71477633186392163154485851c38c96470a8edc17306c5476628a86a487770eec25851d786de05cc8b5515f8a2a457a8b9c1ff041645ca8eac1ff041600b28e9c7dd03220c6a057c5c5015e112c8e8c5150816139a8e7c5c508a947361d68e1d2175472e78f846ea39317a430151c7a37a2c02211c4232329471619e8928a3870b9419d86b7200e15743f683010abe19aa6d9c2e5067636ca8e0d19f0f4546fe32b9006a3331ed43748d752332127a8dec5c5189546ee32b8edea373102c64a4fdf9fbe128a8dbc65705ca1b9a8dac2e506721dda8d9c1f3075a42ec8d787baa3633fe47dc51af8f26428a3bec2e50a7e11e432b86190e8a1df28d6d0db1f712b8e53c8afb143a195c23f82e515c646328cbc675232d1b0636087b2a2f7195c8bd5005a00a42ea3bec77d060144961819125096d46ae12a87ab0a350c1608b8304a2730dbc0139138a3530dbc8b551a7810e031a8d2c2e10c11468e17283392343045c181519f85ca195c3e4519d9f1a051c01382f92239466e2899196a33304340f6831e941b193c3288a0ca32f17145e951958a7e168a13cc1f304f21bac1844fcf8cea3f3c88e501583e640528c1c2f706b2460a8c9c531083e13ea649cc93232340dc2d0518f8b263db27eec51102e63f728c6c92713b629e419c918b83e6298200bc7af002d28be1d58a2e9dff0d0c3cf4edb881e0eb48518edb0f2205843e98eff1d6d461e33a911d1d6e009c8c35189989a0fca8c3c02b092e3f428c2c3ad220d460e77182c304c9460600e802722e13b46172847b1da145fe0d581ad009a04ca8bec11720a145ee23c9006a2f3173c28a8258a2ef123c874517588ca095a8b9c36f05e245140164215824a085418f5171826645428b7d15100a206ba8b6c5150b42173c12c516b9d6e3cf41b14777822e1dda8b4c2730881459e1c38ed2a2cb11942165163874e3afa8b0c0bd204d457e2e7869ea2bb17bc301515b83b644b22b8c5470ae145662e19080a2af18ac35051558b8615d28a9c7ef0cd545460d581af01c2028a8a7c47b1d09453600e802b07a9452e57683a715f945261078574a16b42d457a5147a26223ea8a2c08300464472898d12f226102be057844aa2871914557c64b0c8e2aba8a0c25708ca119c12c513f8c96192450648fd827a23f289ec36306ca021489b4485890a43a289dc36f226e00b489cc16f2239)))) (q (q (q (ReplayFast.packedGroup 6 0x13448ce863f237a023c26d850d06c6283c0b98a431ebe29341b0885b0aba06c44fd8a0320b200748968a0c8abb0dbc3b9808f0132136c26884dd0c7e46f41b18a0f14863d7c5268361228a28fc1a2919d039e064c2ae801d11fd1576286818100ea299473f855d2275299601581db07ae34a46c38db91c2a3844663814d184529360b98a3f068a294c1ae8387018a0aec16482c504ae2934553824886c7026404784d106de29641b18173032240b452fc4690a65296604c877309ba0d1426d808f14a60e1c15d82c5142123f6286836f035a23f47694a558816169a529c0bd070d290e51581f313d1283e286836f223a00748a8408f8132136c1bf862b011e1d347c586a2811f0dfc315850d06de0d6c0479135141e06aa047c37f05ee18ac8cf8265013218fc3b984dd0a1a134451f834509b60dbc33a8689068e049c2568217011e14b429a8c3912ea0fc2047c1812066478434f822b010220e442c860103e6023a1bfc09906fe290a523c0511faa0f5c05e8fe094870dbc8a28a4309b61d347c54a438a1a3aa21bfc36f228a0264286837f1486291c81681b10a5a29d47d980e30c1129367018e170b3e384a523c4db0a1a134450786290cbe12c4522c38f07dd290e1b784db09a20dfc521902d0a5a29d48d28fb2811f38047048d291c0638440eb803d011d290e1b79145141e064432f911d00560fba51fd131145528e629f85a0945f119c8d34a1184922a9c1214a0d998e36e47008e091c1e1f6c6f747738ee60262501c50d0362013c4fdc50d0362028c434c77d0a711dce286836f05e204a418f913922e61bce244855d871e12c225bc5170ee5026604c8667096e18dc17886f31ebe2c4435c855c8de712dc178862305c6026429f86f3237a21a44fd8a0308f628fc4e791b314f1280e4f08a7f15fa07cc5c649fb9446282450e847b0c964022434c623237a2842379c53f096e0bc431b80990cce169444386b9141912de04c8667096e3d7c25b8099220a12dc04c886914061bcc333850d06de1a9c86b90eb13f607cc2e28a9707420eac2258af70c5e13547a54a038c8246f41b791d713f7199c3538a0321ad21a625b89c101311bce43489fa896f026437984b7147228bc2aeca29164e279c54281f320f60b9423d864b06021d0c2ae91ae945f12dc3798a2f138a27844e7847b147d28be379836f228a285423d8edb147a28fc5178a78947f14fc8e14a3d945e287250aca2314fe285419d8a3b85ca405251ccb1101320dbc8a286f3096e14fc5064a2fa37a171430d919f23d5283650f8b0b13ba07cc0578b090c9211fc6d98a7a896f19048de86f306de45142868a0d145e2c9c5818a85075a192c85187930fee28c433585910b2e2cd457990330e9a135428a852d06fe2c7425b893294630cf44994a2f86de19048de86f3228a28bc23d8edb14f2192c51891990fde19ac19e8926946319048de850d06de16442cb91c715ce40cc3a684d50a2a14b41bf8afb124e12de74d84b6945f46f457e83ad142a441c05788f4942b16444ba8b24941b19048de8b0b16222be453d864b238a28343f7866b0b222c3c4bad0330bd21d34296860906fe25d2506c40f0a7e0dbc3da87a10f9e40a464a8ae9049a135475b8b0902c23f6a47ac47b08f22c5a3b9c47f1d8d026604c877311e927261d68a3c91eb188c8de82f105f218ac171863711ea284458990eb1676435c50689e891eb0dbc35c919f1626272459d8a150a561fec81681cf11e9285629f8b2908f628344fe89f51472274a506c1f3152e0eb458249c9948229a45098a5d075a14fc23d90070cae195452b90a514cd23f605e80a291eb143450588c28fb3045c49a477389ae27243b9862b0fb2137c1718a11141a23f45938b4721461e543a286f7066e0c0418181f3022e23d247ec7d90ee6272450882f111fa283423d836f0a1a0bc417c8a0b142a28bc0b08a30945f27ac4ef89cf231a239a50ac53f03e62a5c1d68ae2941b28340b0836f0a1a0bc417c8a0b146128365088b0b05e2297c58449c986de143426f82f105f227248bf835b0e9a3e2c78549c986de143417c82f1141618ac507477385e228a43ec84df07a61dcc50882f105c614fc4e488fd08f628545069007075a28ba50aca4314b2285451cc3ad237d28c68b382d90c120b24161836494230bc417c86370a1a0dbc0b98f0709fa1494216801f22e127261788a1e8ee70bc417c862b05c618dc286836f23061ae48a08773147e295442b8a4d14220eb423c8657200e14f4532874d141e0d6c8bf47738c6e1ae426f82f105c614fc3b989c908f60bc429f862b09be0dbc28682f91416283c8bf816106b63b8c78585cf0a2a324c2078edf1475283e29a91e09417006409991349393294c50791e322f51dce29f8a39148a282c4e48a471462195c207847f07521adc72087b30ee62e423ecc62323791ae62938f0681330dbc8a2809909ae1ae42868b7f1ebd1ae65ca809916ae135c3ec836f0d722e625d2c50d1d412e665d490d6972b026426b836f228a02bc2d24b91a2d23ee25bfc52b1d421fea3ecc5230fb12d5e04c84d70d723d7c4f486b923ae16942e286751d1a435c87581f309aa2a5c1d58af4952f46b485146b986de4514057c52b0cc2478204cc0af01321ae41b785a523ae435c5d48f5e93f70dbc28681732302447235cc6b92352) (ReplayFast.packedGroup 6 0x8047f9860b05c2272c301863d079e446427080c70bd6179430582e11396180c7f980c70a52119c8168e9f0342004a517c083010e13f22f2c3450bca02f416c8075049517961a2822b0bca0b84121490585b217b430443cf8b860f3c8a442018b8618f41008375041221ae2b7862d14011f6606f80a2877b152c1de856c80272e54500823b0025080625382008ad715d42b7854b07a9129e51f913111f908061008f00884f170c1e89148840328bc2e1856b210208e4116823b040207b4170908f1faa1f641e883bd0a8e109c16c9013094e12b426891290c5624140ca85350292042c6d98ead10d6228c74d486b8d4e3a6c435881c945f170c2b59081047608e438d87d90a22382a491c6a7114515ae3ec85c30ad615b42a588bd89a20fba435c8bd117223044358099119d15ae491856b0fb20ef411d82390e36170c31e8a0105c2083c116820103da404c2138ee305b212b4051871b0706134448286650292129c29a863918a236cc1718a2f168e27ac7af90d7158a2a246de8b06968f1a9c51583010e821f4c7f18f5e92470b6417087d90b8615d42b783d10a9a08ac2f2c34500ea091a213c2d905c21f6480985c30a9215bc2f28db9084e212c06347d98b86182c2e187d90ada18b431e90131c1a4524847857503da280428682e1014608e411d82d9124606742708c510a7214a42ff49238a1a24140ca8922949b3cbc362492389c23f6c4918f39168d24160d38c6d12091f662e187d90c1525c62c4863892db11ec2514923924625c47af90eb0b4a33042a1811712d925c67af86a70a862cda491cdef12451f6661e81ed07421f64491ca4d21d51f663538b1321d61f646604905834e329c0b08ea10d4e248c4b888f91d16241261ec2d90b8618f4840856f0c5a18d4313854d187a08ac0258345048d38362e185491e523832809c63d0b8634a2101c54d040615ba807cfc70b1e17842f6826a8e5b06c40d680fb0e59401602a81329fff18b43444fef8a9a381216bc29d053e0b5c1354fe3966e27a456185d10a863fba71bc373036206b408f8e369fc3179c2d9427784a609da7edc5231e85330687590510b4932c63538936994f35746608cb1194d3dbe3a28f4b8ff219aa79cc6a716262bd41d38b049c2b17842d945e59c2a3ef42f24ef78cc6432a71bc08300590dfe054837e9c1b36e485e4e078106021475b4d2f9a5e38341388e069c0b170c2b74d419752182269bcd411c6e34dc13a8e049c83021c7204a15885a152c794437f86fe1ca20b8c17114293b8e15b82669dbf0dfc1f54edb856e0af42d94ed384a60d2a763c5430ba2375a5eec03d17b9384e0ed82688bcb36e42f28e129d530bc418d45e58b86179471e85bc9d4324844b7890311ee3a2e12990c49c830e4401645738862152c1c885729c6b0b9c7f14e1781de050270ac5490b8616cc2db85e51c2743642154e1181c62eaa707c2c104d529a653489cc9c133f5c0454e03873a10aa6f7c6a7160a2ca457a8a2b15862cdc58983a705ce193423d90069b9f145c58f4dc1859217fa6dcc5490b8616f42db81db18750bde283849502e20bdc6d9c507148e13e421681711d59361e8c990c9172d34a633a836f1401331e071860a996b0e3c5e94c93958a094c59e4105820a18e2534ca1904a629a261dc5b70bce098a61cc56f0c6a152c2a6831f17ef047c0164bd385e60bd40164bab8c0e2ea605e80bf0bfd2e662ff8608972b28043028ef701152e4602f9088971b2b0c1be8a8696ff2a142e88a8286af0d5c5144b5782520c825a3caf7160e0e9c58a4ae3813a3ffa533c937167e0cfc5164a65956e0df453d4a5f8a1a2f4a52cc0fd01fe18e252ac64523cd293649b917d1629114e2898452948f141c27b4a3386fa38d250ac49509f12836504837d142d280e2e083750ce22806286868893cf0dbc8e983188ee73c1c60e86bb892610b235cce9f190a1074753437f8cc6163a1b1d0850601026632b847f081e145c35d84b6811f0d8c31b808f0ee6026431f850d06de19d426d84d1233a46f434486b9146644bc501913306fe2bcc4f38b030b2e0ea483b866a86ff44cc1b7919d0cce0d1429f8a1514020dfc5718dc1141a28f65758a77027a2492500c88d14011ae61b7817310961f5c35c853522c2459a519c8fd0cce0d145148a23141223ec510837f142a04f46e04a15a2ea18ba507ca85126604f458e437f8a7e103c571436386c6026431f91bd011e199c26d84d106fe1a9c7af893716422c1c57b853f067e1924506c5971d1240a2501c667225e1a9c7af8a8913d62bdc17285972029280650a89e093a725d457843638132023c333877321d618fc8de836306de4514268913f09b623f44e9866b0fde1ed45148a3d143627ee29f902893a716442cb8975146523f63339147067a28223bdc24d14a915760b984fc86c70dbc2438173223a00ac28687d705ef3ce427e408f8cea143404c863f06de1a248de808f09ba1dcc26884db147e0d8c31b82e314b20bdc25883a10aba28ac3bd816111fa46c47af48fd83e627f45008a0713a6461c47b477b8a1a0dbc1b28a47035d15760b98f6e85ef29641b182f70ee6026426e834509a2136c286863f237a023c09382170aba1dec52f85388ef70dbc0c88f5b06ca216c3bd82648abb05cc42587d70a6a23f21b1c7730132137451f834506de)) (q (ReplayFast.packedGroup 6 0x203433487c7246a199c0128ff323e6206426a88271f62205a413c081010635f46b781851a0d206604188ad09c22294771840f11511f1e91a866701060fd42cb84e1118a3fcc77188b5081e22fa2ccc2fd017202040418019004204cc0d3880d246a199c0128bcb0b320fd42ca882709c23fcc7bd908f0f8d16662cc857705fa02e404080830032008409981a710461f1e5fa889905fa006401081330102020c0d3880d0cd234845fa80c30182167c6b885ff1fe6348c440840f111919a60438081010619b46b645998ab602e491a85990f8e3cc433482fd0102020c00c80210266069c40688271a423d546b38829103222ec8ac8145045e08c465348299146225a413c829104e228e8478d2d22b11806286922286cb1f4c56f40b9914648fc91a80bb010a3fcc6c981d11a5e376460480b906de210444988810b22225c70a8e088173228c0438d2f01723fcc05d81d11b263764604850d247e00840428083141618fc50085bb0c020d9444088411c13021c042888d112620c4437889903e63882703c84117970cfc40a46018176074428688a30042282c06083871a5e18fc04380b9140218044128e070c562f2a604c081010a30226ecc019004648e2697c0bb03a2364c4518019004634bc10b83751bb134be6c98ff3114648fc91a8923181e02140408295010e22344498881113220c442081f31a5d364e2e18bf50c7a3fcc451923f018602ec0438025010a07442868d291c12488c1ba819d102a22344378881113220c4420840f04a6364c08b8535110e40cc26883f29c13248c91a48a38186030405d80250c823c8c0e883730a1a228c79c85c3070a382450048a3a46a1a9c44988a30b22225c29a9032a47f020c04385010a6a13ea91dc84b010200940108019004604bc91d8132a47b02040128019004648ee2838e36a4730b7410b5191881e464427352378b8a180a6c2c27304e2361291ac0c3004a227426b84df07d53a3e2e68e8e9ab70d0c80648af840a0b7414a48659bee05446df482581820e0240bc019004204b40a28081010621944578825102e211c09e8d5aa46733dc2af8d02a463140427e522f810e02145f9522d895a0f62915cf6106593c8e042808306d63c8a877c68521dd09fe34285e304fe432a914cf3508a10bee015802905f5489e2e4856ca44b0b742e3860aa44719bc3445221883e149427b4bf5810a021c5fa521f853a038c050521d86e2081414b521184763332527d211149d486e0728aa6a433020c06352178cfa182a90ac0ef03860502909c6a7164148461d68a40a41f3f4c2c7520d8c2a0c02905c6a711c93c467888560a41314f4698520781ae3a2a902c1db22753f8630f867d1fc1480e2f88604a403152430151a781ba469a627c63f06ea313a8ffc4c10e510e761ce84ef086547f67e8826497ab00745ea51fb809a029a104c2090b9615ba2a4c46d0a9130762128c1ca3f3197c2f9858ea3ef123470151f593ca2cd41298abea3e70f6c26d83d684ab016c06a82a304a947c6341868503591f6631f86730a061a22022c0450fb147be704839101151b0623d853f075a158420786c09daf3afc23c8ed6a3db0df4174834a9fdb11fc7f64e158a9e38528f5c5c90ae947a607d80ff09f1479e28884b0a3cb178463f51e396722afc1be8a82a3af032c03451d3858609aa8e3c3a90ac135ce30b84b89acf33e46b381851ae5231e463883903e62162697c40f1a5d471601283d6a38703cc0a051c181e605a28dfcfd104c546ee2718178a3673f443b851af8062019a8d6c177233b006c8ce51a985d20d32651c159038e35746518ca6a34f0aa4356519d80520f5a8cbc14b02a633fa8c9c3750b82297a8c6c0470265461e231839707e51f2e2bc905b0e4a1f2c2cc5183872245928c0c05d00be0cd2645c425191545fe280852709f141a608b9068a2f704647fa517385ca0cec3bb517188b211c28b4c9050701459e1b5831ea2c308348ac5147841a151c18c86850add4516232842aa283153c2c7513f885213da809c53f0f721f4c8098562a277015c72047a78f4e13a289cc0dd08e13ede02d8fb6949b00cc078818301a605a45268066a21310dc1d850d99cfa32442c6869ea1a3099c13181e90b61432e2f185b2a167140c85950c98dd21d9a85dc0d500d1349636480668afb18ac31481731e0e0dbc692421b843615f2844c5af0859421623c84b4a0f705340a58cc4a0ef0b9c35b415f81ae036c0af506d85c61ada809d19503da093414b4fe38c7e18e4254831e9fb7170c1e290249f2b095c2e28c849d43052c7504e158b763852229c09d08a51576283855c842b0dcc10a4f398cde4002772c5cb21a135361b68d4c8077033c01d4ee38a023f6a0b8c50702e1080e2e582029d530dac754473980be41b2227c05d0e711136227868308993a860da8e169d170fe401b80669c1b01247764e0b85ba081412545298a0214a26f7c5e90c1115462a883ea9b73196434f82c91e1536ce089834e9983011c03a4c3d86e2081418c45fd8cbe17f43504bdb8b8647225cac56d22320ee25a3c119069d28fe1b88688936301541ea486b8bde2f6a2f2c47b022a127c7728ef08a930af420d45298a4e14e2100c9b10c05004e31e85c300260dcc106886a8027080428985290796004a294c5c31396180c847856d089615247ca40138b86) (ReplayFast.packedGroup 6 0x34340138be117be16b420c8d09195e124486684cf021532be34e8caf092a14ca20cccf9055633ec1598d0d0b5e34142ce82b11a023b7c1ae8cf3068e1f2c68380b7016603b42728d3d0e02093c3d784190a363ec479ec4b319113b7e67c82a105620e0468047cb99f20acc2358d0c8aa715e4159821f0e4a1e243e540238aa6173c015802717c22f7c0118cf1028e13241f4866307c63bd476f40238aee008c1138cf880473cf46b881d300460acc7bf807d00fe33ec68282b703b6118c67b881f018e32640748cf5043e054479886c31f413dfe159845d1ae2074c3f34f3d8046070c0da81c11a1233d468084691a713c9e67f8c671a020e0478dca531d521e7c2534ecf83823d9c02e8d71194e33ec361800d0ed60ac471bce8319f11eae70480668ec300d4547472188ba0ad47a6438b88d60af4440881e81b30a9406c81b503aa087c38e87211e1a1d843d5838b1a12116c8258bcb00fe33ec68285af0e523ae425984e30a350e2e23584c123fe210c1f58d051a060e2c8848d0a9c4333ec36ec07d0db92fae6858beb072e0e3c6818d07089a22a41fb89389c130ff46854ddb803e01d26c9c6cd0f121f7a6b8c0d701b635c23edc2b30fb535f67e8826a9ae333d40fd8c989adf14242584d6d86521cd61198cfe853302e40638fa7058a0aec67d8cf919fa01f40eb829901aa417439a83fd1a0d1f2e22b8d0707fa1f2a6b3c0d71f6d357623583f29a770abc68682a319fa162c0f14a8f845a33da461c1c1194d215636687890f97035c23a471788b20e3420b41fb83f61c5c11a8cfc8e2f039468580b903f61c5c16586088e2f0b1c461426f846e33fa0fdcd0b01ca33e43e58723080e21547598aa719f6007c0178cf72466075c82b91270aee131c7aa8cf10e3a1c5c0fd826f19fa08fc67f832b151d1f2e3918d0d1a06342c67c8d3b0f960fdc6834d3b81ca101c55347cb99ee48cc3e54a8f8e4608ec6818d0b0ae248cc68383f7080e2a3a697c3f507f60fb41c78d0281bb0374683485588d603940428854853302e42bc82991a191fa6686845d01ba15dc15080c509660f8c3f48cf100ba07041118cf9057e33ec7e587ad0bbe1a4c4914223838201741978d2d1e9a3d947b58011044534b6006800f1e351fa61f387e89247130468442cd9a4207320f2c2a3059904160a381030209078e06480e71932341c0748cf51a5a33e405e822b0192039c64c8d0701d233d46968cf903c6079401580bf17c22f7c49183f29a5b01f40a881b505561f947bc845b08ba34046848a751a1934860a88d1f828a33c24e1c2a304de270c7bf4d1b88ba341a657c69d0b5e48c42994ca780fa0ab47a64ca59f5e328e22d8c418a6a34221cac3951f3504067a681b9036a06cc6848cf119e604047cb4c1f806a2ffa604c01b1d652ffe06b80688bf3037423a439d88ca0e722ecc3590d160a1485b859d0bf217646864bcb80fa421a5dcccfb13533e1c67948818172342a3c3c4f31d711cd605585791eaa1c943ae87350b3e1e1c68247358af20a942ec868b0e6a075c79e8cfa8e6b15e41528735043d0b3e2bc82a50ee201f403d800f19f633cc167821f06ba0b04136872504ce1d742ce85da8ee30a9402f87e70ea241e478281d303ae1eb467b826d19f6176c1428f7d0ee216741ac911c8fb715e456f88808f0f02d468387db072e118c7498433086a16742388bff0f5a1e1a3edc7db19e606ec0df8cf1098634223edc4f31a12070c6368cf0899b341c2bb82a515be02e403082cb17c22f7c5f6845d08b63434684853519ea03ac5fc8d010fb633c426689a90e512b7e001800f1881282e03f845917d926a61f181470992040c6294981983e01a20d8cf0f0659025e1ba8097036125f62e382dd24392576540837d1579248e26284bf0c712336856824a91972e3459f48c59626266c08c8a2a917f214c4ae48bb88fe464245ac513089522be7d88da4915322a46d4843b1a0d22a621e84371a09229606b8bb91119228e0268134912f015409a488d886e45c2440c2b317d921d66ec829c90df196c2f0914090af237c4d4811712f9214e8678f27130121461198604909b041c0bb483183e627aa414cd5d194e328c652814f195d209e2dd86030bc23e2a40fc0e7018d206600e802b07b1205e2dd87c78bc6180a336c1290cd90c1e76783068cdb0dcc28891348b3302040418f9e834f11ec08a849e8173166400c80b90102008c01281a70a1a38da0d3c1a7108116660d388410172166491d88231a423c8c437866d17ea084444c8253106119b6791886f010a209c40f88311c2a20622cccff30f8e16647918817104e20c44118899111a2204336886e904f020404288ae8cdb094c336481fa46a224c2c88896902f48d40438085102d16663e38ff3034e02e491a80210032021409688510b32164470a88528f8f3fcc0d380b9004200645fa87c7025a16623e3cbf51fe60844446882310623c8c3e3886f1033094c44c47c79e462204336c08701020214041808d1a76346c207816510e91666426881f108e215c2078598834f069c061802509a2136c1f546699246303c44c4599810e0204041866d0cd2376c0c48d1e834f0bf405c8081004200640418133034e208c2cc9235010e02143e38817982238543539235119a164446547c78b3202e417e8019004204cc0408083034e))) (q (q (ReplayFast.packedGroup 6 0xe3c20183ef097e131477a822a83c722040f142db908638242608d03230e00dc4528d0483c73f4c0748cf503c6057439a41e3845a33dc01a80e919ea341c06480ad1cfa33ec0328d0b03c61b341fe8cf10f121f7c7cb8d0884df0a9406e8577141634142668d0a846302b40a2416d8d961ad405c80c71fa60b1c67e8f7f1a1905067bc8cf881db32640a880ec827f40c464840ed8a6a33d2056cbf119e2017416d8be117be02b409f8141046233e42c58d0d04de33cc03d81bb08321d4435a80ed1a0235b47b18cfc81db2fc4678805d02822f7c5f0813f046233e41378cf303760b6c03d84190ea21eb47c88f2f0b163434114858d0b0a15dc0768029003600840138389068e44dc86684cf092a05b42ef85db1f5a167475c868b0a661f2a1c4c3890d161a7c2ef84690eba031c06486e484df041c08484ce846308c464c813f0aee02b45f88cf100520cbc1378d010156070c0dd813b1a1233cc2348f8719f63d5479886c300da0fd45ec426f8052008400d8bf119e202b41978d0105b604fc2bb814104623264137844f19fa0e0489b8d071ae20e1c02e8bcb19f63e1c679810b00f612443f38bed0ea207541fa87ad19ee17641f5444f827e113c2c0858708d60b6c06e81410aee08c464c8bcb19f62fc467880ad065e34041378029003600840138be117be0e047c390cd19e60fac03d8f1a889f0b6c06e8141027e15dc5e58cfb17e233c4056832f1a0234343b8807b135109be15d82c119fa33ec06e8bca846302b45f88cf104de2fc467881fb19ea06d40a0813f00ba0b6c2278d071ae21bd467c858b046e08c411a8d0d232e33dc67e8beb0dba469c67d807b21b233ca37ac13f02822fc467881fb19ea06d46838d710aee02b45f08bdf065633fc11f823d19fa33dc6859079059e01ec6868cf30b0e1604770444f97e233c40fd8cf5036a050409f802107c201cc6838d0b018e35c416482bb058a343467e82cf19f109be680832f065209bc67c42219a0e116c6844141815a2fc46788d0708ba116c6868d09044233e41978a751a0104fe6838029027e0fcc0a08922828700dc6b888a508e2341421a9042828335c4014813f07da2fc467881c308b605042038c98828300a409f83ed07ea0fcc2598bf119e20b6c076814302823cfc75880031a49050e014813f07da0fd41f98491015a2fc467882db02aa100c67f8d03006e113c67c832f028634046868fb71f560b2403e838102160d7467d444f85b639f467d807d1f6d04fe0568bf119e20b6c07680290036009c06280bf08ae11a4231846b045634246828d071a1a33e40e1807f1ae20cbc1958d0119fe04fc79f814307de01d43f98c9902a233d20a1c3f5080e1f6c64c413f9a0e35c45f88cf100ba115c2348d0903860b6c2318d0500fe1dac36180ad005212cc09e83ef0806101c6818e8b193102b65f88cf100ba0b6c0768029015a115c23484631a12341468381c300fe35c43728f650f1212cc09f83ef07ea100c4468d02827f02b42348d0917e233c422b81c31a0e35c416d84631a0a01fc02e86e50f1202fc00d83e100ea326468583fd08e902b66838029015a0fac4918d71005202b41f6857707d612442598bf119e20b6c0768be117be070c22d8f6500f634b46798cf9020e133a056c13f1d621b242038c99015a33e40a18cfd08063e7c6814221804e11744198d0c8287008456d40ad880e326409f8eb10d921bd478683f505b608840a18cfd015a113a0a1c3f505b6050c0344221a176050e003821c827f0fd45f88cf100522f845ef8fc71a0204fc05580b5038606d40dd8d0919ea33cc0fd8107021232640a18cf909820fcc1108c531f5e0a6614c8d0c84430b6c01483f30aee088460d872482870b147d8413f9f8e34041fa8bf119e20b6c07680290042050c09f84b3080e0fcc64c857702a233d46838d391ae2328c5e44fc787ea2fc467882db01da00a40e0903f027e12cc1f98577080e32640a88cf51a0e328c6b8844f17931eac67c858b0c111eae56f8520889f2fc4678805d05b603b4014844f05720aec15b8cf91a0233ec0e0807d179210647a6444f97e233c416d80ed0042031c40f80c901d2341c64c8cf502a206d409f844f1d62000c36487aa9f6300840638bf119e200a45f08bdf038606d40dd8d0919ea33cc2788107099e13041f94d6d97e235b46784bc99e823dac0a18bc920813eb623484631a1213946824f9f9902342a7cdc32f04393dfe06e8f628fb71f6c6854f1b87ea2fb214cc2991a1534f61a38d3c9dbf16ac219842d0a0a13e2657c5791a1525c668d8bca899f16142c68638883335c468342db8832133c68682b505b63402267c02710650b6e01082a1099e341423180c70832009c15782a919f633f411982db19fe3c6c13144cf8816133c20c82a10052006c010802717c22f7c11588330a9e31fc2c68d0d0b7a16e42df85c11a160aa41318cfd226e08b411a86391a0e33dc64c8e7f07fa00d445283db1a05133e20c82a101da00842678d0d056a0abc1548d0119f633f47e3885b06ba0d1c13e8cf319ee0b6c11a8d0b018e326401a8d0707fa2ffc361846908c6046c3e5cd091a7a34122d6c58312e1133e20c82a1004e3eb220cc2a10042009c67c82a5055633f467d87cb08320b7c132441999f20aac67d82b11a023b7c1ae80290042006c89b87cb0566) (ReplayFast.packedGroup 6 0x460038cf70162326401a823119e2008c064806500d2054467a8e091f5d001e1188cf1004602c464c80ad000e054467a8faf00221b0c1108d0302023c340a0807d00fe33ec9028d04828302c464c8023046233c40a88cf51f5e088468180c92096210c6844101804608c467880b11932001c0a88cf51f5e004436182211a06015c0a0877f01d233f400680c9043e08742bb813b1a160b3c080840320ae34320a0c0b1193208846818023017602b40e981e2802300340588c99046233c4003815119ea008c064805b015a2f845ef8f31001e1dac09d81bb043a07e467981d319f63f0c7be8285032e0a243444007801a003c00381410d861b347988789004608c467881b519ea3ebc0e18d09037633cc05f80bb016232640568be117be13c4008816d0286340a0b6c057071e00b40e98eab043e132c2bb8bcc8023008c1188cf1036a33d47d781c31a1202c464c83f900210506011823119e206d467a8faf0386342406480b119323a2c008c8431a05001e0028cfd046233c401180c9017e02c464c805b0ed63d3479b8b910d863dac00384b300da087c1fa857707e100160068005001f01f403d8bb8800b08c4678802301d233d40da80c9017e02c464c805b1e6e001401b8f3f1e7a340a006c23119e2008c06480b1193234040e0800f19fa03a467a8151028208c467880b11932008c0078cfd01d233d40a88d01019208b467b80350fca019400686c31e76319c39a400f804603240588c9900b608c46788d010382003c7a68f6b1e821dac36180bf036e340c0b68cf9065e14847cd8577002240fc2598bcc82db08c46788d01038202c464c805b00460324007876b0d8606dc681816d005e00d40ebccf703b2008c05d80ad03c505b61188cf11a0207040588c9900b6008c064800f0ed61b0c0568f371a4233d40b68fae836f02c464c8037036d003e680823119e202c464c80ad00fa01fc001800d001e33ec68281d719ee076c89d8d03036e1b0c79d8f311f3633e41178cff02aa319a0dbc023019202c464c80ad044201947d781b683af008c68081d719ea3ebc0588c990006032468583fd0d8d075e0588c99046233c40e08023019202b40a88fa10d921c3c166416d8162326401180c91c1201a206cc6cd0f1217e2011c0ad004605b42348d09038633c406c814682db02c464c8023046233c40e08d0103ae06ec6798083038634245fc829881bb0e3c1f540d98046131c67881c31245008e68381d7004605b467c82a50162326406e80ad04de33ec0f28d03006e0fe41108fb70d8601fc0078f311a0a08742318fa701b234020f2c26f19f6021468381d7004605b467c82a50162326406e805b071e07947a6807f1a0a118c7d380c71a020b0c68682230aee1fa456f82bf87ea1ca2111c16d19f232bc44a41e584de33ec0428d070046088c0f283ed1f4e031c1f58d0105861fa20f2c22303ae008c0b68cf901ba11ac2318d0d1a0a01fc15f83ef0aee07943b88d00857f031425982bf1a024254011816d19f20a9406e80b11932016c0eb84631a0a01fc372875d08d63434782826d018a09bc67d8be117be17742ce84bf098a47f215fc02302da33e415280dd0162326402d81d708c6341403f86e50f5e11a4684846b1a1a1a4c28f426f9a0e075c011816d19f20a940588c9901ba016c03e8bcb1e9a15dc7b382211a060e3c1119057234e3432111c0b11932341c7b382210806340a110c03707f22ffa0fdc1b519e907960eb802302da33e415280dd015a036429041d78442210c2608d031a0e02c464c80b5004605b467c845907f234141379186827702b409d8d1e82db075c0118d07057e33ec06e80b11932342c1fe81e502da33da0f2c03500d21b2c35a81e482db076401180b11932075c06280c1015a05b46408d0300ae078e1c7802c83af008c1658d0b01720d1c063402399fa008c68541b79a4233d2011c0b11932008c2bb81e3004602e42bc84131a19008e0db8d0d017202c464c802319f20acc0eb842f018e33ec20c82bb00fa3d546808f6b03f608c467881c1065e346c3d541fb816232641fd8d031086346c6ef8d08804707ec0db8d0d01723f4c22b80ad07ca341c111802f00463ab2111c0b11932341c1fe8d71130107ee0588c9903f6078e67c82b903c6341a0fdc1b71a1a075c2178cfb08323d5479886c30162326469780b1193201a401b8d03071e100c1f641d7856602c464c841908d2118c6838d091a0a0ff45058553037e07140eb8cf31a0233ec1ae8fbd03aa33da0dbc0b9082504061c783971a0634141fb888c816310640588cfd046a33e408082b3036d04060588cfd020206de1c58d0c8203342c05c80b119fa06dc40f8457046a33e402f823b19ee07ec67a857920b63dac080807f08c634120dbc0b119fa08d467c8d0b03f633d415082bd05760adc6868d0119f615e40db8970816302c468340d9865e347a058c1fb19ea02c467c8237046233c40da919701ba07ec67a81cd0e221ad43ff8f6319f63a0c68640b1815a347c0fd8cf5036a0a9402f80dd0162101c356845908b634148ff8d08816301fc6828463072e01ec679807d19f602c40fd8cf5054a037468580b9015a2f845ef840723fe1ca479a8eb5096612fc2bb8e0d044633dc68080d9027d0d1e235860883c72f845ef822d19ee00d40f184631a0a342c1fe88a51a06)) (q (ReplayFast.packedGroup 6 0x1a8c0b2878b06f248aa196c37506e209b43458b8d0b4a43ac86b86a7023211ec74b8ee902ca1e2c76c8f6109d21a441964b8d8d1643fa56fc37506e20db426b8b9521fe135425384d11dc605842918b950b4a43ac08c8adf158a2bdc09d834f074e1d0c58387050dfe071c0c54adf972a1a9c0988383068a2e346ca8adf12b6238c08c890295bf36546348dbf15be05340bb8c09199d2e56297866105492e466bf907b1b6d2d1e55f8b0f168e265a571c97911a20cfc4cd4adf9b2a37dc0a58dbe855b0ac41568e1e95b740f427b4a9f82ee3b8a4aec95d16652a3e31586230c6218dc6be4a4d8206051a525c6350c5618c431b8fd1201d28fe0bb84fc82fb041c0be4a0b88fe145c25a45d98c96191454f444f8a9e176212ac1b3089d035603e825480db035403649e788ba44e217bc02705ed023e2ad808e93870ff460f42238c3e088a076c5cd01d90eee28783ba9353140491049818b8a310a4b8c54f23f1248e33891929203032c8d748fd8062475a452c5bb219522762818eba912b064411848818cc230c2433c5bb23c921961b98c3890af16ec61d42f780360bda3f9c1cf0fe520ee17889e6896f193c25b48038a023d7207cc01b01f11ffe703889c8fd344bc47e47e78b3a18ba3f2c72908a11f6e0298eec8f9706ec8e147b180a20e4422183d68f5713cc7534771858616bc6d842238c4e18d431682228de314f42c886f08ec30ca43a6475d8b8e313a090c5c907960ef483986330a9a479c41d81208de31bc475f475185d23faa39cc6f1215d1cd6285922288231ca420847278b9a3aba392ced509711c467858db907011c0631f8f448dff142c29c46f58796423a378cd690f211b7629e85930af51b1e04d86b88d5b0eb423c8115203517ee2908e7d06c1062e08c818a8bbf219466745dda19e2c522ecc5f318fe16e42e080a88b1b0a7c14a836d23a5162e900860a8b0b0154916456585f631322b1c13d0669155e1b781732239154e6f88dbb02a2332a290c2c50455147e20791df0b4113c62df8c4a899f07cc3da873d241a158a017c02f0c66322a266c6f117e5132e0da81ca889f055c52644198226045c4c7436385ce0d8a20ac65f0a5a17ec34f4413878247aa1c5c5911abd0e26672843919c50e166898dcc8697015487283d8869331341f54347803a009c0974329858a0e0216dc0bd03a10b3e26f865b20b23d6c02380750dee137407383430262463407d91f10c150b3621e843b1cc90ace42b82b3022a046448042b392ae044c52542ab82324142152c7b10d450a661be8af68513014c02781ae850b03fc86f426f8b4635e41a5424f869237041b0423181f605e2117c04d0141088e62683ee843b35ec33542078b7e41f20fdc557005d07e62e28e8683cb171c103910a83c7178c35041e18ce230520ecc2d92405075e5ca91191d860ee48a441d38bce30120dbc3ad0ac1065e1e690a682d3178491b414382d2050c32487fb162d05b67fc85648287050c0b4c66721ad050e2f486471649050631e906e8277046483084a482030dc417a811f1e2d03b63398505016f190451f40b586e63a52058c25323d902b60b08de6812f170412f85b6806b04ac88a8010805f109460c40238b9a2b8a007c907126e0df448d400d808e30b2004c45b01a210e427281690e021bfc12786d5082a0024048400781b6309a002c23119e200140078cf9012e001c68082a706521cd467e4007801e33e41188cf1016232640068cf502a2001401180c9017a02b4003822d19ee00d469d806519f61b0c0f08f3b005e08cc7ce8f26812f001c0078cf9000a08c46788023012e33ec69d8a8e812f025c680800f19f208c467880b11932003467a81510046032405681e1005e33cc3b08802812f008c683800f19f208c467880b11932003467a8151000a02dc05980c9056a1d8468680650d863b3c83f402f86ba3f0c7be8ef90a0e025a007c00d000a008c05e80ad05660ac41558d0d1a0233ec0078cf306ba3f0c77c8507012e099c2f18384801f08c4678800f19fe008c68380b11932003467a81510192219c75886c91c1201b2007c005056234041598d0d0046341c1188cf1016232640068cf502a203240078cf71f421b343c48d0b07fa29d43ef8d08801f0014152823919f9003601180e9000f33f400282a319f60aa468682a51c6d00160118005194a02c400380eb0045001e00280b5046233c401180c9016232640748d1b1a0e33d4686845b000e05446848cf914ea3de468040078162326422d845d1a1234342c582da800b001467c800d046233c401180bd01623264003815519fe08bc1c0800f00230bc48b3400f802200340028cf9000e003c011823119e202c464c815119ea03a467e815519fe294c1178cf70192016c1a282591d063882008c007046233c405880ec801f02c464c823119e2008c05e815119ea0e040dd8cf306b6003a003c23119e2001c0fd8007046233c40e18c40801f008c7d7823119e2070c68481bb19e602c464c8be117be0b6c27884ce800f00340028cf9001e008c06480b11932016c79b802f006e00d40eb8d02800b02c464c800719ee075401180c9017a003400886c31e6208740808727000a33f44e18cfb043e08c4678800f1f0e1ce40dd8cf28203001c67b81d500221b0c798821d001a008c06480b11932016c09d800f0ed5) (ReplayFast.packedGroup 6 0x1bfc2f18c8f0c5e3a7a5a6c64119012b364928ae7075a045425287910f722b3457590a515e216448384acd8de22bc48198aa38a2a349c53b49ed90fa27b45518a1b159e2bb423d8ae715ea2494566904f15e21e4429e8591195d2b8e5f6869e95ab16ec8e44ad38a1a0dbc39881e1011d27b6567836f0cde07e44f6861b0c3e023c8cf8c3503c62294063835d1d952b3e293857d23c12b3685284e095471904337850d0e622a4404742619e46149c1304711875a24e205bc5cd016d13c639384f1011d13a6274871115451aee293917f0d7613ea565c0a501c6181a564c2e9200d2a8e27485270a0240cc67f47fd8ffa3092548c64106e607824f7c5e30a4e342468582ff0c5222947c3917e934f11dc30b89a722fd1cbe80f91528e23149c38846c79fe6171416f86070bc61b1c435460d82320cec19644e995d22acc30689ef151a2a4457784e90e5e2bb2274c50b09d11cbe2e28a1b15e627640f98253152e0e8474c88b50112102c416872f19292a465468aef15da11ec33785c51d1a262c0b28af313b222b453b4a8d9fe617142f1860715aa304c17f49ef8c1a142c559866f192227b4274caed08f6286c4c5816502323ba43c587951db21c1c27490931de127b62e2809d00460b7471e8d6b190922b6174853f04a6375c1a885cf0eaa1fec3e4865715d51e960288aa28f37173404e829c8c1b183457342c1858219bc8688c1723651836565860d169e2d4440b8b5515921e6c23f84d716991e6e207879b16a6472481985c70a2a27b427390371fcd1e6e29f840f151a0ba432a87c9186e1f448b6460d9596183440b879b15da0eb468f88ad0f4a2d9c20ac5e9082a267e27686089157038c0d647a588f62a4429e82e915c51e6e5668d1f15a518365ad8acf08f622ac8e49033089e171c28a8b6313de103c12984e70f461e94852879b0fa62d6430685a691572b3c5ad847b115619645b0881716c6103c2a1899f04b2145427387a50fa630d42d3825313de171c86e499f9156173c8c8851f0a2a05945d2899e97db304468188a495972b9c5768acb15de205c574847b17da40cc28a8af3081e139c3d291c90fa6171c7f389d897db11ec1d68af515e62fb45784ad58a5a13b2568c40f1e592b2e5678ac9159a2b541d6847b1a422b4c2078acb15a240cc28a8edc95970eb437885911596198468d4d21959211ec2f190a30f163b643fd8acb0de22b4481991d110cd347e20783ad08f6428c3c8878b0fa63b6451c917909cd346e20783ad0d82457c7964d138b9e1fea227c9711d26113a60bc6291c0613bc60b4d0d9cee39cc2728dea9917322c0ba8f09084a16ec1ae84cd0b6a2fe404a90988513097c88d809684c3141c1b5817305123c1c0928260983b0dbc8324367982a44fc016428980220bc41b58173183a0a241b391509a17140429386330c4e13dc2d58d08825b0be4178812c9a13149c34f4d078a0a1bb2682c3ad15d1340e2aa91449a0316ec6b54cffa056138267ec5c51d3133ee2938af699f306440e84c9d86ba3c825fbc12517ed0e261c48c9c99ef32dc0ae8db6998b05540a98cc4979704545e54739875614f439c4cf5827a0b948924cf38252479a678c5031e31339631b84b099530dd46544caf8f7206da654c09d0b9a0a7a652c53520d5328e094837323ce326631b831a9923171c05b4c8186d607e2130c637182a098475b4c698c720d7c8df45b78b6216dc16191be98cf0b04547459f9cde399c2cf8e3e989f10e43b64c4b8cfa180a30ecc6f0c3a3dc2621c46323ee1ca24bbc6a712ed31061ec83d50b924202277c4ef08ca380a61dc36d06c1176632485d89873116421c846f1e3e024a618c937162a2c1c5998b3d133a04548e64c279cfe12c260fc5c70c09306e23f8b0a983319cc31c8c15892a124c0164c099b4e182a1c2cd13070a345421e8dd2980b1a842994bff97be2cc20a7cbff199e053c6544bff829a05546ca4b819ac236fc0ad8cb29007200c29c4b7188ce4222459c0851165201e03d880686b70d6c4264b45968a2dc41d58b8097e73bbc3354bed8b22441a5e3c63f178d2fae317889c97c336140024bdfa1c628925ecc03301a6055c0324bcd86e2081419043b98a16182c22880e31771084e2e5821304060ee205ac6370912122c8ea80b497970eb470e81b69793119477d80291fad2ee622890a908952e5675f90c907fd2e3605f81d0968f164c29e91c6869b0d3437b4ae38caa401a56fcf6f069d294600c91c49047208c0898814935b262c0898924917f0b747804213842615b2429c853117e26b40898a509313093470a42139d86084c2ba47a782ca11ec3d391a88d2326244ce837d13050d3619b832da0c23ba20a1c4d109ae2b7c1ba837106da09b4196814313262b8c4c7898912f238d4468414389a2135c0a190eb1446287c50b88fb0cc214ac34f847b02ca069c2f2878b038e178c76c86ff145213ac2078a1c8287134426b869102862c2c2d28929156e198429586a3067e044c0b283790361050e26a84d702320d345768abb125a435c0a1833f0a5640cc1a78b250e8a16547a5434d8232134426a84d708f63ba43c587950f263b647b087450fee0d345628ab3123614ac19f90330c1e19ac2ca8b46869b0b9c0b2834f069a13a453383790a2a3f62348c4d109ae2ca458988c5167e3a5c77486610a56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d92559c5950ec2289c2ca8597027619d43b08ab30a1a0dbc8008b2c95672acc2ca8dcc956716543b08a8306760b946858997166a04648bd91030e820e841d387d320e62c0429d897a8c1b0e9c5a2413b8276286c3068667027642d457486670ff2004c6fb850d14ee0b945598aed022e2492576d103065a0e84576907315b7189c56d460d82762ba409d8a770ff20ddc559887913163ce4306850115d904ee09d85950ec2289a09dc13b1bae16546e682e5067616543b08667194a004c6fb8b01074e440c08b89309bef02e46f5d2371bcf33342f784ec994b165c3b08ca49bbf3ce40094dd78b2a1d84541413b8ec2374c2ca85971b9a0cec3538b2d06ee265c59c8abf0c7a170c39a8f3902761834280914a9ba716545414dcd8ec22c3a6e0c1d9045536160b0818c8ec336143b08bdb10f12f1e2e68bc69b7f32444be8fcd011536e682c82449b0b36142e186030bd602e46a14db7867a24ba6c2c0b91b0a0b1632f85e90e9a40cc8528551058a25d41c04da7822a00126d2cef90a4e0a924ecc13100090aae87582ab21fd17762ee90ea8ec336944ec865f017217a4819855112ea1d826d2d0a513b1365605e8229142136162cb8fe89b0342c42c74c278a12309a56dc6330a4e2b6c6844d7f86ea05026bdcd81048935e605c8c351a8535c652c812e9adb026c2284d69818e35861708f009abf02e44408d4389da3c02635c52b0a7114be2978c6a867f0cfc8be4d3b86e628023edd117218d0f4600d83d11a4a0ef431e80b90ada18cc31686270fb534be6ae86029a5b45943174d25817215d42b783d11d852bde59c859515ed34865968b0d16322cbc57f8b2308f2347e2a191908d5b48942c8893116362cd435684db161d1ab629f89e5132e40443c887790fa625ec58086ad011a0eb40e384410a52346e2078b2492f748dc2e2897b0771342e2cb8ca49a0716447e04cfb8cea2b4a67ac0a5014e469400f8d5c92d3252c8e68968995f19d45a64ca5965a16545774ca1a46e171478a83b892f7173c4bd4c9f89da0912640c2dd1a992ef686d856696d314043444b658d4e2d922fbcb690bed2d965b2859517792da62c885970d4e2da263fd0d10b6931f667891ad216530de51f80fb09f92fae2dd85e10c052d9e3048f75242e16b224ac493092a10b40bb84fa96c717141dc49d38256274a2a8c58f08d21542546c5c5199a038c35c4a3d8d06180a3edc7db096127663538af70b2e2cca4e9c123005926e635389b8860f11e408c8306891f123c8ee48ad81f604ba3ebcca50fad21f623d8fdf069d21ee3fc8af490f31a9c57b46bf8d7e19aa3fcc6a7006a2bda3d0c5c51d191dd628580b68bef1a9c5b245f58bea17dc063429994ee0a64559475b8bea118c63f46c785d2094c175440d9fa209a2160c5e30b760b040f14035881a137401a44eb9a62443a21fc25321710d460b2847f15190bb6172838a85d7103c23f81651d9213aa128c52d0d8d00d601a8924843b27bc2938bea806b10342688509115a18fc5778035216a08744c68af510fa2bac4ec8a1b0c9207cc08983090e8a1fe4335859113a5087657a821d0b8e00d485a8aef081a13444568aeb1566286c3248113186e2b7a01acaef081a1424456866f1922087457a8b6709a214243378c9103022d344ec863f06d60784791868b15ce0234128848719f645fc01a90331f1a029c5788a3d0b223462128c9d915e62bb45738aeb10f221ec53b8a3d13a611fc207853f0c92164433587ef0fee1ed43ba87a10f9e1f8c35e8d7520e210fc7428fed0b4e28e417582ed03ea0e940af845d037e0944795421d95ea2d8c20684d115de27643458aeb156619241a889ef19f62bcc819889d0a7e094c578840b0b2208742d34351881a13444568aef15d619245598aed02ca1d6c1a88a76986f16448e48af0951b477c7f3475b881a13445758aed08fe2acc31f85e30b762a3461b844f0c4e2bc42d98a770a7a0934174875b0c3122b653b88ad13161034268863f15de19bc3988c8115a62acc5758a1b13b2462c0f9873b0e8e1d4457a83790e9a31f2456ca7713161034284866f1922320431f812906e619b454880b515de07e48f3916f02c22b4c4564c81867a2bd2456c40d09a22bac5598aef06a32764174868b15e614fc45682531bae11fc1a885cf15da1d5467d874b0d4a0de43a84c7d85ce0e2c5784c378bc616ec4f78a8d03c61a7c160c2c117d9305e23f920896cf24945b1c33d14ed2d861298c9496b70e043524b598cae0ce467a4b55870a0e240aa8b5396a62d5421c84371a852d56728843d1a890e261c48ca1086e10f464f4b539a8e395c21d8e5296a304a4754479b86ea1e6a566c247159a090a571c2470486012c566c0e700e90bee17d834895471c8c82c8c7c93db0d1c18f46a981c60292206c40d15d10d561aa8bec89d3178c12f8ae2881b27b426b8aeb15de27b431d84e90cde2494569898b081a2d345518acc881b249433784e915de27b431d8ad3131604545758479093e1e2c76c887d0cb230d48cf86670d160f4c57383ad1dfe04c43548785169e14542938aed018e369427380c9081a11d25a7c25920663efa566c5c50cb230d48cf8b4f04b127b6274866f15de2bd44f6898b159a2d3450d811916a22bac7ab87950e8a3e0453b4b518cde2d342e28661110214ac3fd919f169f) (ReplayFast.packedGroup 6 0x3d7c334841495b70db48864abd8fde2af43f64acf80aa301a55ec53f08f241b48cc4ab38b8e1c0254ac12f01f645aa2ecc3df092d143e912850e8ad30eac1d489428a1f45842ec448b8c6e122c24491d50639065e28784b10776065c1d08569063917662ec8675169a3c8c4ba8a951565176654a8abd137e2b3c91b85cf0bb2199c35385a51fd23d7c10e8b21134a2b1423c853f232a0ba484b4acf8242199c35385a51fd23d7c5908b0708f2461255ed0a5156648dc7f98ccd0bd613b2559c1211563199c35385a51fd2087449b8b070c960cf43974a95952a19d47918b4d12ea134426d821d155b1a9c09085d90cce21e47f48f5f160e24dc29f8a9b20512a5626889bf1529262e4c589da952b17640908667152a19b409480b523ce0e843538fe91ebe087449b861115370cf47444a958bb2048433384db0ff21a9c7f48f5f043a24dc29f833d0cd61fbc3da87cf238e25ec58349ed85d24442466c37316ad065e17989d3032e2f4a2a2c37d0ea10ac609e8d731fd5087e60d8b0883ab04443a3813d1fd60cd40ea82b1043e1c74357854509021ada145c28b1ee51c7e014842c83d739fc12e81ea878b0f148aa470b85ba307a090d22502411b9e2c891e28c930b742e3837112fa39f41028d7a8243192409046ad84623f3a28fc8cd0491048654a81210b86457405c81d91ad10aae2a1840f087d048615581210d5a2a5426a8df70dce023c59680b9125e2c3458c8a81165e45cc09e8543144a0bc40a4851f0b9e1824385810d002208e4754451f95fe2b3c5918b2f081e2c3447a836f1a42147c28a8161174a44746ea802b08611b9e38f85f7125e2cb45868b1915022af4597813d08f20ba42a186e70f3a355238fc591160216442fb8b1b15062afc59a8a9b161d1ab609084d50d5a24bc58c8a81161a265409e81150e151ab609082ab152a13543564647955a1c7c4f645f78c8e17da54ac2ab152a170c301846b04012ab64f685911b6d2a5615586a71fd2164459c49ed82762a0a1e3cba923490be617c836b041a447407d8010826f04dc18d42ab8242136c15543b782520dcc651831b078e0edc5e949c195122c845628751126d269664989ea867f17ac74d42279382082c0ff89a483d7089c0f542ab81721054155850d0242199c05c89ed0c7a170c1f0908f22b2180c4e5903b074207b47a4868906e61a9c87585a5067e24da4f6c2ab024227b41b9890509aa2a541788aad070e476c1f08532955b02e41f0903a952b048415589ed152a13542ec86a715122c5459e8b21158a2ccc5838a9b88f214fc1749008952b241405c85c5246e3a342f58f49207527b609084d50d4e2c845168937151245cc58a49c186e63124190812517a526961b98bf717a60c6a155c2ab22c20aac09089a5137e1d342f491a523921a1432f82f1233e0f847d949bfa2d21d324dcc33d1305269633390ff055604844d28675169a136c3538937222e2c1c599836b05e22c546188115075a07b425287430f2a44743838d84934b04843538ac516662a2459e82e90a7e136c49b8a890c962c5426a8b21202211e48014977870e25da4c5cab501622c0a4bbc2f106d61cac6d88360917b014c016474385e627b2175c01f013d0aae05c82ab0cce1d0a155c12105d645640f6908f07422f6c7ed8667043a0cec15585a48e871054875464989b60482175c12109b602e420a89c1017210546fa80b9082a192417588bd0e8626e4172833b0d4e26945c389be917b19244dc81f312ed1d0e35389868c9302e432484151316046419d917b0e861e4c17581211eae0cec3539051152a0eb445e4a9589aa2de24c5c119067645ec3a187931eae0484172833b0d4e440c2af88bd89aa2eba324c0b9082a19223b0c9cf03e62a02324c2eb0c9204643538aad1562473454a46498d4e27540f98aac85d7048426d85c52392199c2d285c52392199c87f82eb0b8a472433390eb067645ec08c87430f263d5c2e291c902420f8c90942eb8b8a472410ec6a7151104861758121043a083470286271af221e221fc2e9087d087610e82eb8ec2048417b80b905d632941e8c5c3041a2194702863504290bde1b885c712fa081416e8e7d1b720a7a175c2f707a2165409087610172142465285c3077a083488c8e0513a600442688b010d4e2a0c4cb8b3515ee2afc8fa8b1b15b60ba41758b248bef19243258a9a87a30bdc2ca81210ec232942e1820d1d2215ac80c805516022c3c4cb89e512620f2e0468da685ef1d8405c8deb194104ee19e8930824304ec09085c3077a1d8445e421d8ec200d42fb41218ff21d840908595144d04862cb813b0c7e1d84333821d0a2204842e383751bbe488c5b2412182760874288863f0cce02e465285c3077a0f440908d290fd20d142e185950ec202e488c8269005a0bdc2188b35160247d471c8b24843b262c3b08ca51ba6165459a8761132e04ec1e587611f822c0410e808d13c9087609d85090b8618fc91183d1077a0cec1e580a70ec2199c1bb8345043a34b468d8d448797170c1e58ccd1d3231948aa413b956604ec45f87f895e3140456d4aed8232440a559c13b13171d8445f8d0a82772acc50d8ab3027619d43b0898b06de1434047900115d9262e5598ae90ec22acc578859114ee0cec5a2898b15e621e48bd85430e7634c423c8d5f15d52d163b08aed806a)) (q (ReplayFast.packedGroup 6 0x404c12182450b9e213a09cc6610c820bc435640f78c9604843f4866b0fde1cf49128043161a27748c58a1e8087134400bc017150a005c58e80f70242143c2fb8017146219ac3f6879700862c445078d5481ef005c0218a8514521fa4090864b05ca19ac2a087ee816b0ae411540639e460be40eb40178086199c27091330086048400b8a7b043a241c4318a7d0cde105491289cf016a19ac19b87e901ee2a042e1820d031e043c88c84130e56406452588ff14f2018c53640f7950629f437883ad074229e48c38980816b1fbc3748ebf2022417c1d089831412063c09c8a80802f44cc0218017066e1fa419e850f125224c44958479244a150c47380b51b6e08340c7872b07422b2448d40b58a8611e437883ad0742249c65789811236102c21f40178d4e44cc02181210cce19ac3f7873d002e143c1a280b510821d840808b08816b205420a8936802f0484899866b0fde1f3c39e87b50d4e010c00b8b09163624ac4448b210a8648943378101144203dc57d81b7163235842e1820d031e3fbc7ea810f03ae23fc17c80b482030b948d04017824244cc33587ed0f2e1d1c3fa87c30fde1f3c3da86a70086199c0af80170fde1ba475f83a10d4e063c0b18937244a19bc080418f8b863a420b1c7ed0f2e04f46aa40178b4a221c587866f0a86174c91289dd002e2c342e1911303ae44642e782f90b46094c55b4017a44a27745878543125204f46ba8611002e263c4bd8af919ea02340a48d18802f07d40f78885110619041b981f915f20e9400b415f8242199c1a2815f08f21d844988d8911f5057e1a28761125104ee2e1821510c904e61b98abc821f190469d41018f9e24a4498892f203e150c49380f78b8a3a344bd405f8422040410940438242199c0ea85f700863d7c5428a0f166a24cc58e833d0cd61fd43f687c30e8e1e5c15884b909760de43098515201615ea021c1d50242017c19b87e90276087426d880d0086065c5404043950617dc52287e9066e04846518a4b00861f043da80f70c21010e4e7810f14fa29dc2a18907066e15fc2bd85d501ee010c30887670f761004382815b02ba063a087c089011a33f453c40f794ee0ea453c87291301010e430885f0f6a35d430883a303da010c0f7908d0e561c7453686af0906043c09c816305de03da09dc7e9066e1a9c2fb833d027624dc40684db02be065e1068b4482bf150c353833d126e24ac3f483371b6e1fe40af83a10c221ecc7b087bf0afe0c9c1918f1108fe24b44d384ad1d52246a0afc33d1256150c3f48337032e1f043e2815f0f3a185c19284b8832f1fa419b833d1256150c2bf83230656057c3cc84b9097611fc28a892d0e5222720afc8150f6a1f8c4fd847708fe249c0cb892d135a33f205ac9df15f6264455c8063811a094c69f405f83aa017c26d85c3077a0fba02fc12103aa17dc33587f50f861fbc3da805f15062a0455484db14ee27ec2bd8a790b9e48da02fc12103aa17dc33587ef0f6a136c03187f9016a18441d0805e816b19ac3f687970e8e1fd43e18fe9125e2c64596813d0a8612ec2bd82b10a2a43d202fc12103aa17dc33587ed0f2e1d1c3fa87c30fde1f3c3da86a71aea18444fd83a30086017c406882280bf36bc29f80b5101a017c4ef8afb130232bc2058b611571017e2e9857f00be086400b897b124d005e09e82b1097212ec241847f038a005c28e4063824217dc33587f70d7a1fb43cb87470fea1f0c3b487ef0f6a0d5c1d0861115de24bc58c8b2d1122223c51283ff027a150c10d85d31a620ac42bf84010976057c24184810432018c0e28f2a86af04842fb866b0a121fbc39e8aad0a7e114c5a68357144e265c334893086af1fd43e187ed14160d5a556cb2d16ae2892229c1210bee19ac28487ef0e7a14fc2298aad144e462c4f24aad8fea1f0c3f68a0b14420d5e1ab857a88a704843da8d7503da14fc3e784530eba19bc5564b578a86282a05ac0b519e52d364958a210cd226422e9c5430ba615ea10dc5430baa086a1abc5cf0f2e1d1c47d8357027a0ac425d837923b12d1670285c3084e15346e08acc95ef19bc3ae4a4b93722342505c7ef0e7a1fb48708d30935b1d3c2944823960232bc4c091f5237120362e382dd06e218fc284898d24460e0c6df86068fb719d460e44f18a2613c23bdc6731a0d094629382508deb193c50546df8c46292a1cfc633073d0ede33683b68cd30ce47fb428986da0a2205ac66d016912261ac8c66877712241dd429d8cf619dc14f86df0539001e0dc8006801306fc004439f873e3b7a2a0cb1120d224ca0eac1d5043a218c20a41d58dea143c3f48121226619ac3f785410e7a199c1a28c77108229840f691590a1e1fa409091330cd61fbc39e866710820b941818a610fda1a9c31f86f50aee19a40ea8ad3099e26fc4f545418a1e199c1a287e9024231dc3ae41d5912224bc58c803f0e8e0b948c081d488a71e6c3bd845287470e8c2a085608deb143c33383450fd2048437a81311b3a203420a85dd8d4e177237ac4db0de91d8609e81491b851bd628792250cce0d143f481210ec21bd421385c3014e180c6a485e90d4e1f6a3b0c6690a1e48943f4812115ee44cc33587ef0e7a208c184830305ca1d82411c823135a2d1420a8fe8968b1f3c3da853f099e27ec4bd89da95ef143c3338841a1d6210420a46698cce) (ReplayFast.packedGroup 6 0x3e542f2850f12b6259c4b183ab152d0bae0be82eb1ab62e3426b83f085d705f45c6812305d6083460382b9003e15c41f642eb82fa316c09184e11dc61d3c29b8641098a16dc17586ed9d721132262c17d18b6048c2708ee30c8214dc5c6874f1f26071c1e981e1002e095c2f2893482fb131418d862b0dee131418d82f5064207fc105802d024613840a2831b0c620c841c186411052003c376817d03f20ffe5cf8d1d07fd1bb61cb8c608b6f19c437644c5898a356c26b81230dee18ac18c820b025e00a41f745418b2625a44ab451d8ce62da2262c3831f26131400b8808898b048c27086410ce216ec1bf84bf0f7e131479a839b0b6d048e406812289072d545824351802e0d42091c50902460c8418d8483041632d2091c4dd09a214241c18123095212b46008823171a0b6c0bb85350e9e0ef427c884104ce400400b87290a8211341a8851d0a1d210632081e09047137440ac4d10a1219040f0801707063004404c8cb02ba24d23fccf8b0a711fd66018081010620a40078d1d10111f3e7258dc702a637f22efc0bd045505762ef87cf02ba054c65947cf9b6a055466147c5a3c6164c4ae47bf87da415c79a80c518fd0dfe70a854f10ce17841bf47bb92ce36dc48947a78b76215c2d847a182f245aa3cec9b913351d866e58dff02a6393a1a8c96f11c6257c4b1892112ce253c1a888f685f326ac56c89f916e62e5c17c808d02ca343a2f2cb5515ae268c5b985e516f9147628e8b55027a2dda252c8e3094a258c48b895b0f4e248237dcbc5171e2e9c8e68bc08de30ba412985d104dd1af62d48eb68d5f01cc12443d187a233546fc81511b8519e65538075008e0c82247c48f044d0ef633c86730cee19c404591ef07791ab62728cea8d332e440ab81511ac9184e45488af1b45112e79a844a8bbb00a41ec45d583c22e6220cd21b0831174e12b9175185d168683d8cb68b0b14cc29c4541889a2a4c5aa89168a3b0e144d18ad713ea2df412981651b59143e4b78b55171512ee7bb8a06894b257c4b1851712e50c8e5e983228907326425844819ace3edc0658d4688a71ca489385b888472a2c5a58ac714662d2c5a18517168110667ad8320882b1a6433243ffa416238a1e8ccc519ed0ef622a8256874b00a400f812e86af301c190427d84fa456a1a9c0a1017a35f2195d0211ae90c9e06981cc864b11fc37d42c7858e0c941fe83f719a10c9666a83f91ca90c8e4e9831a84b33e247df825885f32e4c09e8a9885df094c4fc42eb80aa1614014812e858f396c66983fb1ca50ae6567832085672db428b8b6e856340cc2f4855084870b1c350413798c604da10fc5c7010a020443a829a84370ea4682421589da181a109c46709d90846175844c83eb23d410f41ef951a3a8a0dbc3ad15a1065e8ba808a82bf050c34441019d4e18ba021d0c3083224a200bc043150a48940808043002e057c2e18197043a241c4c18a791102429426a84d10ff628545418a7714f6173c6308543074e045453f84a5081e40e43c841978b863fcc1dc8ccd246e272c1708467018d057e0808043002e08744838a8113061354268803514f60d4c1d581151c390406021801710c602bc10e40f79d9a43a2031c20d1c0a152c2e191191d2232bc03189b10021010e08081210c9603dc518866b0fde1ba400b893302be26640218b11022a12941d08197031e2cba0cbc3ab09aa2bca0afc10101ee226400b84d116220f44090864b1462199c597872f160607bc7af41018242192c07b8a310cd61fbc39e8017145228c4499810109a22c4207bc15f032e03dc10691551c0a143c45f864b0086152c2e19119002e048435381b7162a431c49b8ca1222e045480c800500aa3dea0dbc3a10ff630942e78521036e1fbc335833709aa2b8a0dbc53b0dd21f3c4bd85a115e206dc25290a31326045449641b795f2103c58541978242192c3f4866b0fde1cf407b8667032e45640f68a6117b643aa0cbc667068a1fa4090815f002e065c26881310bba36720cbc667068a1fa4325866b0fea1f0c26881311b3a0acc2a187fb0b9e15ea0afc667002e03dc2e1863d1a521ff426a801281ef065c7f480f7036e065c0af850f0242192c6db866b0fde1ba400b84990cce24bc4ca81a7164614ac26a850119fd057e090864b1b6e19ac3f7873d02bd065e0db922501ee005c090864b032e084429f866b0e5e1fbc3e7897b0271065e3258197067a1fec2e784d5006a0eac87e8f2d08f6102c630892c83ab13b466641b7a44a03dc00b81d5036e3fa400b80f7244a07540db81f504230cf465841f5811e143c32581210cd61cbc3f787b50ea61f3c30883a103ea171445a840b147232544d285d123e907d64c58b06836f07bc0db8881112630943fd852b059240ea0dbc121011e06dc19e88e71236249c12983ad1a26108a0f7c66f0f41075607b80170fd207547f481210c9619ac3f787b506a613543fc41d58242192c3f4866b0fde1cf407b801702be06de090864b032f19ac3f787b506a6135401a415f925e040451241398d4e2c1a07bc01701ee010c0af864b0242199c58689dd12520cf433587ef0f6a1f3c6ba81ed0b4a1fec2e7919514720934129840b156e31841b582f1011e004475b87370271058e3378c9082bf010c07b850f0c9604845868929067a19ac3fa820506e20b744be85c71cfa))) (q (q (ReplayFast.packedGroup 6 0xf1e75c8a9f0e510ede672831c867f122c25842ef92ba0eac2414197841a42f20beca7906fa2ad20aac5ad159903e6891918318f901be320806f0a1a078407c82f10e5626343ee8977107605cc062815509aa16120aac2f10e560b6405e81ff0cf205f207cc06f0a1a19040f0801707060f1c07c81f90c4a1bdc46592110df103e61e3820d040a01bc17780f90a1a19040f0801702aa137c0cb89350706232c203814e832f05541e3820b032e0bbc26f8665041a01bc1db850d0c82078400b88cb03fe07b41c1810d023e0c44175823b0c16182433b85cf0fea009437d8a55067e362c2498c19148e14ec28a8695100a1ed458285b70ace0eb4589433f8df6295446585a521f6435c24f878b1002373c34a42eb8df231347569188832f01bc2868155032e44d41ef82268567053c49a419782aa01bc28683c7041607fc18881970566064429a8d17182a13e2159c905041607fc286923d0a72305429284ed018e2d9c357419780de19041c183c7040a0bbc0aa811f032e066c482850d03c2005c26f88cb1c2614d4175823b078e0c44037811f076e0bbc2ec82b285d70bac30480b9067d0ace037850d0c82078400b84df11960e0c37c83df18a6167c11341978a1a078425d8539032e28020aac06f0a1a19040f083c7041a081417780f904160f441ed86f70c522034037850d0c8207841e3820d040a082c17780f907a20f6c26e86f70c560c6c08f8823030210640f6810d09420f4c70983830ff214d477c82b30e523efc304822d02aa247c4b0894912ca23c46de891285670f4c0f6810d0942384c1c187291f7e182411682b302aa25a41f3894d127217944a843e7902a47342a0893e82ab05543e78b550ec2108c1fd83fd1cbd0ace159891d12a6250c4ac88eb1b7a2432159c7cf16aa0aca1edc383002e143446584e10252328c18d915115460b8c0b0814f124225bc4b988f71d8e25aa1e8c3c700de0bbc286820b03fe356c27081290cda1bcc19142ef89aa01bc286864103c2005c26b88cb07060bbc2e281f91fe6147404586f9044e107482c8c8485df135c1e3820d10f601bc286864103c2005c46584d1040a384c10581ed07060f4c0ae8e3b05de0f6c18d810d023e0f9c0ae85b71c3a0f421f3cc7b0c82398405c848e87b7082c102850d0c6e0bd418888091df245421e3c38300de143432081e1002e0c8418c88cd0c6218ac1798a0103f2400437b88cb07ce13841ed83c7001a02d21edc6410c621cc431b811f119a143448283db0a7212ec2928a2f018e13b4039824a87b718ac37b812503360f7c11383db0172205445c44bb8a1a14e43be8ef9204d0f9e037850d063218c480088cd0c561bdc32081e1002e232c0fc83830b6e169426a83190c561bdc1798321024a233400b83d3139212ec73083e70172089a159c2b316e920364068f89148d053e0a78b808ec333646598cb919b6326c0798008883319e420c886882ab372c727876102aa3d6c66f44a18906257414c83ab0941208e14580a3008a208a2efce3b1c3209cc6a544bb816a2b342ef867885d70bac25d8e6c90131434517880918c113f60b98507092610a427e4829818a0e1a2cfc0b9010e02141c188cf1196167a177cba305de2b622f2c5d10bc9208e05e851e902b3544734843d1cc120360438809872e089a250c95d0906478c37684790a7a2ef425047f5844e3ab406085fe8f9f372466e81551c991d3e2aa87a68ddb2c8453e837d15711b9e2ca8597173517966708e6307f239aa15cd21f052d05760ae82b9173917562cb859302ba352c5c48a05011a26ea2dbc017166115c687f89e9011a2c12241ca65162902d612580b5048d0f460ae918f1f722f0a15cc3a707562e120aec3a907562dca091c83904a621da037c12300de1cac10585b6828f1404878406f80de137c9128147126a32c40a3c12300de051c10681230572057400b85a503533d7c87f88cb163e2cfc5438b3113d22b0c693853f04a60ba4346826e82bb01bc0918147057203e41c1864103c22fac0d4823b0a6e057409b83d08573135403741478c820c8418c874305720d5c318804d00e207e4123883309aa28f40a481e1002e430424140f981f2051a287c5bf1d3105762b8815c877b18cc9178e7e85d738fc72382711aa104de4ae86e71195048e26d806f824619e403782eb06ae0814091867900de0bac1ab820d017e294c82c83bd01ce106409b8d5b07ff06a46a041378b6e04dc1ab81ed0c82143c00781f9035224bc1ff801712de04344ad91cd129d143e2db887b06ae15c432081f903520f4c00b88cb0a1d16de1788a951d5115c607c81448a1f1f3c3b083f71c9237140a98dfa85d7048c33c8a53017a190428482eb05e21cac1b08c3d03fe078413242eb824619e428480bf14a641641de80bd01ce1904175831b0952182462985d485d7048c33c84d10a1202fc5299059077a1064320863705ea07e40f085390efa430451f412382460bc4754872b04160bac54a44c58a1214e2175c1230a120bc439581ff187a19040f0897705b205f61248d950bf5048e1c181230032008405d81d10fea04bc26e8123003200841c180bb03a21fd440a812e8247382c091817d05d60c8418d820d041618ac37b8f8f0a6a14dc31b82f502ee13e43208b8d038e138443d8cb5098a16dc37644c583da2e7c0f08017098e) (ReplayFast.packedGroup 6 0x2ce42c881590eaa46a40b0816521ae3b8c35f89c082b31644544864b0f1a19aa09dc4d10b4901c609d80710c8219d4398407182760814008836b0b8e0b7414f804d063a01c46578bab014104ee1788f2302b2065c106813a832f05640cb86410cea01bc1a18ad30b6d065e0ac836b0cea19042dd8a0082b301c40f48159032e09720acc2f106d6093c062815908ce11b4186802705f21d0a12ec5bb06d619d438085bb00de0a5412e81e900e20e9426a8d5c84bb01bc2dd825d052b3d44008425d86d619042dd851d195e01bc1a18071021a097459885a521ae2cdc4e48ee90f221ee4838859315e909760388caf10f2342c55841e980de213c12e81e9044b08e430441e980e20bc41b58f230cea01bc1a182950e86089412284d105b2199488681e91fc5089673e8224852b17ec0ac8c9e84bb0dac3208a3d03c108c60f581e9040708c488e41eb84623ada038c6750c8201c43988beb00e201bc1a19161002e023c5984071a44a07ac5f582f106d60bac10185ed0bd644346d8807084070bc45f5836b05d607ac03783e10c1208e4038c4db00220bc41b58f230e86447445684ed00e107ae5f582f11e4619d43208203052a081416e85c704ba16340089059009a09142c485ad0b0607ac6b8429586d60bc410185ed221a09342e78beb002e01bc1a18db1002245640868caf22d6058459890ff1ebe15c40c687d52329080e178836b1e4619d41018caf052a1c042e1916b05aa1e8411880270036467461342d5913a14944cf429580de0d0c2708f2307d2267a101cbeb195e430202fc20d082619041b885cb00be3b941048203079218cc31382d706a60ae212ec25d040a0044178836b15b63adc05e82d50dc20a540cc822e867b2b141748a88863b0bc4102825f1a9a0b5456d4225844a4432187c01716762a1c4f480b115850c366d8910c80e301c412242f9913a1e82175c22910b64432159c613071205341c241df818a08aa0c7c46d0a65056606288291f31055634c85a11959053e7df86028257164c83840ff9e6a1efc015874e80df01bc1b883730d0e1a1407f812b02b205fc0aa81df199a0f0c1da82e11772021c5e9831d0476137c628868508ce080421283bf06d60e0c1b9818f09aa05240a78cb10949077e0ac812b01fe01bc1b883730d0a077c20c83d905f1077e26e8159025605fc0aa83cd077603fc037837106e619ec342864109a23fcc332848b17a618e418e81df0ab2180c2d583b882ff08347028635063905560aa84df02b20acc0bf8155025603fc037836b07060dcc320818f08120be426a81ff04160c3433282ea85f30c7417980b48567136c0aac15901fe01bc342841902aa0f4c8a6820d0169055626e815900de1a1407f815514a210645ea80b50c8219ec8ce830d072a13443324155841a109c0aa415980de0dac1b880ff02b21a1430184d5230e3574235802b07361e9c100418f8d22120c465800f026e04546ce833d043905660c780ff00de0dcc34381590dee19741ed415b92761c4449e415980de0dac1b9837101fe04ac15986870d0a112c43d82f90706056c7b8830f067e3a940ac433f82ba1b9c2ca860c861f21ec17c8383061e39820adc87b05f20e0c1db833f0baa0ef47248d9f19ae056c3dd43bd82ba0fec3238cce876f0edc79a8980876f21ec17c8383061e39246cf8cd7067e056c0ac8d4b11a214d40c38de51e6a315219fc6a9014e181c00f9056861f21ec558815c82b3352c7248d9f1bf605641ef42f98f8a120c4ae83ab03510ace095806f06d60e0c1b98687076e0cfc00b8083010202ec465882b03a23472149ce1b1c7d06a68f188cb001e25748389143153608720aad1191a5601d405a412b80de0c5c07f837302560d1c0aa840701690556037868502aa011c1f3415580de0c5c1b9812b068e03fc05a412b80de0c5c07f867b0d0a190409584db09ba13443328d2b159a01d405a84a91de903fe07f815500de1a1430584d50292356c1b58beb002e232c3018383035208ec15941a9863a0bcc20383c681ff055403783730d0e1a1430584d50292180c1b5837117d60a4c6ad867b0c820c3c18b911f228e06a42048055048e04bc07f85ac8353005c1a383a509aa473c1e38071115a04bc07f83bd06a206a417c43c79066091a149c4db02ab01bc1b5837106e61a140aa8293078e0f641e84423809601d21ecc20d04160f4c1ec839107710f461bf8d5b21020c741e982f507a20ee21e3c373062e01541d28c40852701bc1b5837306e2356c1bf8155002e232c1c18685031e21ec21182931ee233f41e3841d8476182a1e3c01711960e0c0ae8d9f1c920c7436f85a5083a04543ce4293831e0dc41b5837f1ab60f1c22a8293191911560ae845512690f1e0c7837106d60dfc6ad8373063a092c17a86df091e1aa41e38c8c891f33f40ae841d08ab335c724815b1b3d108e0c7837106d60dfc6ad83730d0a0c5c6958cc1068e09a4125911f19fa05742ef89e882ab01bc0aa86850c0617ac2688c8882ab01bc6ad836b06e20dfc00b868709a2055419f8025224e167a0aac67b0c820c3c18b812b09520554628441d91ee259c4a783a90bbd106602583e79a5601d21ded1e922ca30da1dbc3b7096207fc10583bc87bf062446843db9f163eec1f842938d0e1a148608eb90e52115429182930a710f462708a9f1d71)) (q (ReplayFast.packedGroup 6 0x4a407c87fb184a14ac44085f1104a40ea07cc24303e903de28683730636454417a81ab1df1011600880630a1a19bc1b9864106420c64092811f0c560bcc07c8da505f21a2402281ac815f076461e40a780c60dcc320850d03c1011602282910481018e008806f015e004403182f1187a1cac1058ea906d6029c45687dc814f029c00880630e56082c0ff8f23026d02be053801100c61cac10581ff05e20dac79186750c82140c19180af0cc2411c29740af89b606a2053c01100de0044031872b03fe3c8c754820b014e0a141788c3d06d607ac32090e909ea1fea053c01100de3bfc053806305e20dac0088ea90e5607fc61e825d0405029e26d84e1014e004403184ab1d51029e008864100c60bc439581ff187a3aa41b581e10405018e008806f0ffa018a038c38103c5018e1948eff028e01c440b801100c60554102837106ae01340f24063828e018c0388011179a33d418e4071828e14240b184dd05b5018e008820d00c605fc2e191551a560154301812f004221aa031c20d002205fc25691548023489402f80630c82029c1788011091a2bc48744011814e0bc41b58f2300c6017c320801102ca02bc1188485068e080a008c0a705e20dac791805f00c61904008820d00e21f7407b817923aa1fec612852b0fe645dc27a880280e3029c008807100bd03de24880f6814f017c3fe8063834a029c320850d131a017c05381a500c6149c130857d186a1dca031c06300be190405383730a1a06940858129061604343378343028e2a44115cad3173a2e145d68bbf17762ecc2078f570a861e443c587d31db2169c811914e80c70694053810b02520c5485e8062834b029c085831506e6017c11582dd034908ae053810b00be08ac121c5290a4e064418782a48457017c053810b02520d0c0a3881703eb27a45438b37160a2b0c0fa8b291676195415541d985ba171c4be8d0103b22a3a085d2250216029c1b9805f045600440d5831e8457029c085805f0a4e0dcc2cc8239174a18220d5c52702e218dc31582f68217029c1b9805f0a1a44d408582f1002207fc11c8a9111fe18241b08ba520aa21aa085c0a706e6143402f810b0416454477c8029035630ac81641ab8a6a0fcc6ae80c516b5042e05383730a1a017c18f862b05ea3be417c81aa814f192405340f98456148412140a780be03e418a831306160cfc79180a702161d0c2fd89ef223a03ec4568047048a0b8489684ed19f214c4401410b814e140c26d83da814f0cfc07c830b06260c5402f80a70e86205c10140a781f20c4c185833f1802051c1a1810b014e017c0b2820309b600ac218803517aa0c3447b894f12d6259c471808d0b260ea46a9433f80be0ca402f8343028e0b6e40b815481f3042c1a1805f0cde190407c8f2306d60bc400881ff041608e403882db182a140429390c109ed0b6e3ee81790e6e00a4766863905b630ac60442db85b636c41b084150c1103e60a383430216029c02f80f906520c7640b831d06a10ca64f785290a4e14045c684950d7613dc38f817683af189c45240f9828e0d0c085816500be03e40aac9e913362a1c5828b1f15862ca43638b3a8217017c10685c322aa0764085831300aa3ce4257812f22ba358401080c682170834702854d00be170c0ec822b02920d0c0a38011065224d470291550b86189c31a863315e23c84085833f06a6055405c81d709c10d4e2048418867f0a940e880bb0b150ca670286350c6645542e18427078a10641228af105c23c840858ec31a4a20740e88154863b27a44cd8b0507962c4a07cccf10a4e136c07c40a7973e1aa47b880a5014e091405e801d045506960b185c7034a0a7a187c62922fd0c364f4899b150e2cec5828b1f1652023409e840f1a2903e607c889c85f314d415242f79b4a45fa175c5b30b6a155421542d5a17a005a160cbe11b050a5617081d284bb16ec338810f0c060e946ae41e983d248ba127c02d0852133210dc817002d07a63198a2e835314241ed41978cbe17cc2a7858f0be6197c19486a082cb16ec3e3805e82b3178c160869e828f005c02f85e3002e04ee2dd8602826f149c280814706cd01c611c8d0080bf04ec09b820d1c0a18b485e916100e2017c17b413b80de0d0c0388137041a42f4702853b22c2005c46589e9166e2cec5438b3f0de22b0a09bc06f00e204ec1a188cb12ba005c2dd8671021e2fac09b91e30d4e14f4348800f02b22c1c5e585a509b621ec1d481a882b32a240388ac5067a04ec4ae806f0686232c00b8beb23c614f409b9143066e05645958ec1074206a20acc8cb02b2169426889ed0dd9056623d9082827748940ac86710b76043c09d415980de0d0c0ac8b3113d22a1c0388ac305d22cfc328893507060cdc3208b3b061e14fc12987550eae09bc3a587c90fa6173c2e8875108ee325459b8b1f0816198c045923709a20f8c2068b0507a6086c71d413b82b201bc1a1899b166201c45618a87126a0cdc5f58b370a7a04ec86b81650eaa1d643a587050ea22c7c2688ee31e4a2c4c0b08571022a06320b2c99b15862cfc5438b31126a47b48d4824d02c23b8c0178b1f160a1d443a487b50dd22d1c808887b09b6169209dc2e9167e194419b816523521d543a587c90ea211ec09d8b1e82b301c40378343066e005c33885bb021e1a9c5998a890c962674562801717d6) (ReplayFast.packedGroup 6 0xaa41518e251c62387c0368d35087200ec70081db01b2389c02b88fd19960394016830f1be103664648bdd09c613940c08c9d1bb900b605f80bb071e101401683ed1d6a160452c406d8626037c0708ccb1be201b45ec807385fe154a034c2211c4d001e1898e2b019211bc21c8d3501c617e471140039c5638b422d80011a6a037c070800b1996016c6f88e2b08b60c4c064877f0006201c2a98c6d1bb9000e02d87830efe3d9c003800300cd002e1898e2b019211d2000ce2b1c5a116c18980c9017e01e40008dbb00ba070c3b586e50efe1ebc2378435087a10e47138e291d26138c79e851a800338ac716845b0626032405f80bd017600046f880e50836332c711803101b201a2000c0791c5638b422d8313017a0c5425983190ebe001c02d80010016332c0738e2300e638a421c8165082e09b413a82710b3a38046d88e1e80e7016c66580730e510c661898e2b019202fc3bf846f087a322471343159c5a06e403c8e2b08b60c4c06483190ed646ac3bf84e308de10d421c831486330c4c02d8ccb00e6131c453431387ea38ac05f8c45188e38bc1fe83f71996389c07380df01ca0e3c64488431c4634d46f883ed0966131c25f8e2d037236ec02e8319054e0aa41518e251c62387c629835906250c66715845b00f203241a091ab086a10e427183159d2638a2189c2a70546389470f8efd0be61b7a07dc181030a377407d909c861f21746c7430d9be2332c185c55302ae0bfe7c98d8e815b06bc12680ac85f7435400942f989da1b6a174c65b0cc61382127cfa7116630120bac175049d02c617480b106fa1d543a58fea85ef119c81e842b20e600ac00f923885eb12b480242c1802243aa113c22705810bb672c84391a910b6e775834e80eb006403a42d7a26e0da2109c0870b863c041098602859b0d1428f42b98c723aac083913a85572fac00b42a5859a3f146a74291a0ae180a147c3c100250a2e1c1808a851307cc606428585f60faa140c0110689034e22c84370fc100de01b8067240e034c6f9426f80361772130c1792239097e1f883ef017e376a12ec50109ed0946061802507e5048e09188ce84970b9c13742459ee21aa45cf824a84873b5477442319c8211420b4c5bb02d108ae7409070844f00145f082751b2108760f989d6842b194c2c9902f1e8e2e0a106c0d70bae0a02105c5f50b1d081e2fa8fa484070eac1d48af88047080c052801705ba40742df80230b5e180a101c0170b7e00443e3820282d3074c3014155a30e22d2093c7d702e613f47ee8127226e1af2052c0a501ef00443f440af8cce004453340a5802203dc2c88017014a1a9c057412f85963332057c0af02d22ce207bc0a5002e081c097815504be304421080f682ab029400b812f040e094417f8c131a0104be10380a5002e16fc33886670a1604bc105820d228605545e381431d8a173c86b86a716720cf4590853d064908362df85e11d89082e1b6825f131a3f84311910c825f3fcc28585bf084a04bc228809b051e074c3034207840e02940578016840f005c101c6a717d6080a097c5cd0a0a10943bd861f040e35b40e94097884a025c14486331915029600880a48253192c33540a58fd21a9c09480a50436005c0f6821d05ca0e2c5f58b3882531a9c00b88171459029616a80a515fe004416a80a5002e1a9c599812f0252278a097c2d5014a04bc4ca8bdf0d4e2ccc136808d002e199c4ca85bb0bc62b2c5408a25163224bc1a28113027a00146008d10825f134400882d5014a2654512820b02422f7c0978b0c84170b540528fe9040b178c3fd4125824a0b5a0f2c517117506ae1d684a2835307cc5f9412985ba3402052c6670022129c052801717d61a9c2c880170b76180c2f18b38814b005c2dd8129014a1a9c0d491c9160d06a600b8011143a2c1c2f189ef0ff606a2052c01717d61a9c00b8c810b76004430185e3014a28b40d581e48407199c10e90eb03572ce40d589ea8253005c00886a702522c1c2f189ef0ff6113c50e81a98bee29e458081a90a7a13aa0d4cafd08fe2bea094c0170b7606a416e81631ad604a20b1c5bb1ff904a60088163025106a600b85bb002219c416a8beb06ee1c040d485e30ff617dc39781ff916e287a0d4c0170b7619c400883770e0207fc5628831035107fe0088df483eb02342078d5683cb27540f2898683d725244aa83a71279056e2b4815a83cb07cc0468d3283b3119c1cf41d79eb231a20d6c6a710a506ae0f982ec83530b9c1b1838b075a2fac5d041a59ff241d20bfc083010e13ea052c6a907fe02920b2c0d118710496026812482c71fbc39e8ac5145a24dc6d9899c82ab199c87585a5025e431a0a3c01909d904de31e8fff0add04be08c860f21a619aa094caaf0cd5049615c822f017a09aa08fc50109f1042e5b9808d13f103e656b840f15b9017e12f81d709d1013e027828a802303e4008805f1e4625d207cc05f137e0046008805e81ef17142f18c0f042902be2e287c6814f3194305406f85c2181a008c01100c748dc7f98de6808b1e6425c4011802201bc77f801100de018c008804505e23c8c11386750c82029c3308c4c814f051c008804505e230f4395820d1d5204340ff806316a219d41b98641014e155c1154045802201bc00880af1dfe011203ac0bb00e9011603180a70022051c022820b01ee)))) (q (q (q (ReplayFast.packedGroup 6 0x38a408d87892382138c829845708e901ae0308e27000200b2034c0d11c550186000800d0302000c6658c231c55014e48080cb18410136665800300d5012606d8003136a1e0a023c6cf0f9500f66658003136900ee0008435087a08bc69a40278b86444c413879f08da4034100402188ca0802004c011112d000e71580030012002e20390588013000c0058df10012363c0cd80208013002466540199a720922004c14d17e236ea001c0031c4e00645f88dbb00ba34d4068800b1be200046228c47005a332c0a68d8f00aa009c71281d119f206040ce819f0a6a37743448e2d01e6116c0048a731c52387c1c885a9056e0a0c89e8266804f0aec60983870022074467c836f05ea180401380fd0b763adc141912c804300040e840198006389c0058df10e460922001c003002b0fdc71740039a6a10f401e83a1002a00ec0018047010e38a4226838d075e004424c80210032211c09981171b1d011e665843d01a2002c6f880371f520882001c015199634d43b28002807700546658e231a6a01b421e86d30ede1e0c3b6803b13ce09b41388e011c62387c0ed877105860994714859d0e2d005669a8053003201240238e011b1e101c717855f087a00f40058df10002284401b804d0e321d8c1d880150765014e0008c2c809b10f4068804c806f117422d8e310a9238b200ac015022e07f2005c0010016332c01b8dbb029600346c7404d8f0611ba01bc00b199600043f8801b185900b6204804b159a08ec508400b838e01841854007802204c2001c6cd11f9000600080031a6a037c18680031a6a037c66580071c5a00046f88e2b0626364c7d14003800e01ca000c0071c5a000c05f80bd191e03a469a8e230016363c01686fd000209b413881351c3e37740df81e704c6061c0788166800300b436980bd017e323c69a80e5199600c40008e2b0192315c62780931c4e38a421a9052805b002c6c780bd017e323c69a80e51996000c1898f671202053401b8dba801700040038e2d112a37740df80030016077405e80bf191e34d403c80e5199600c40748e231c56001c716845b062623f424086c5054e0aa415186d11c4a38c470f848906b2098c2d7826d189e38a2005c0bd017e323c69a807901ca332c01880e91c4638ac0038e2d08b60c4c0648e0111fa120413a86c505520a8c3688e311c3e313c049800b1c5100062718001005a37740268d35030a061c6f88d8f01ca03a40348053048101a600184e3000200b46ee804d1a6a061c6c780fd000e42cc06c404d800e000c31b84e3005a13e428286870d0642cc27f8ddd0002060405d80e11be2060c6c780fd009a47ec451831105e22f4c1798429024900b600081811c56001c716845b0006041c1ad81771c4a0d7c0e28e1f005a34d406f80e301c2332c7118df101aa1c3c1868326805b000c0008181020e05dc1af8e1f00fa0d6c71282ad000e38b40e2802d199603946f88189025a363a016ce2b000e38b422d83130062359a000c02d1a6a001c03480b3000101a60648e2b0626001c716845b005a34d40348df101ca332c08180e71c4e03ec28d410380da1ea2034c02d1a6a38ac0038e2d08b6000c18980c9037200dc6dd80e71c4e03ec28d87a91e823a8403440fb817e3cf2073c43d23962f72016c003005a00de0818144805b03846f880df019236ec2a984cb0e1a3d9c07d400780060c4c06484c10a6a37c40b588431c4e04146658165006e1b2438781cb000e210c71383130a6a04140b28ccb006e1b0c3af80e71be2000c7158185005a3774714810702f2138c464410581ce14d46f8800301be34d40828185031237746c7884d025b011c09641059c56037c69a88431c4e2f7436a870f01ce000c26085351be205ac31a862b019231146238991039204146dd813d1305039e4218e270a6a0c4c71580e70596037c69a91f1087a3bcc2038ae6859706044218e270006130429a8df102d60c4c0648ccb02ca3da401b40e78302210c7138e2b01ce332c0b28c23000d039e0c088431c4e0c4c71580c901ce037c7118d35087a2f7409a86d70db21ad43c489e71c6229d41688e2482d706d45268dba805b062401641658a6a130400186350c56311462381050aa504d600186350c5618dc05e8c4504da09c40eb8e1e81f7332c1898fa281b30604008813480d3363c00880fd05e900b607d8d8e8007000c003c0071a69000e00188431c4e13041898e2b019210f40348e2301d2039c665802d02ca38c406c9187111a38a20b2c45d08e103667138e2b087a02240018313019231146238c5301b203ae8b88e28805b37c43c187811ece1b44016830e81b313bc287839c80d3000c0448c47188a02fc26082cb00d2101c29a80ea80d33e241a485870c11002e21a843d16e20e44713400781c6037c12440039c5638b422d8003000e38a41cb80731a6a037c0718ccb1c460aa4151800b1c62387c3c18b711ece110c03440739c5a38ac22d80730db21e2400540739c5a000c0038e29072e02ec0398ccb01ce03947118df105520a8c7188e1f16e216bc21a8eb9007621742828e011b1e47a40ed88bc80e738ac22d831300161e0c036cf6711f900b6030831300da2402003ce2b08b60c4c00387830f023d9c0b586d1005a388c07180e901ce34d46f88ccb08722174039890080db3e4c2a9402d862638ac6228c47054e) (ReplayFast.packedGroup 6 0xcc28f83370dee196c26f84d704bd00ce01883370dee196c26b84df029e00c419b86f70c4a004432d862709ae137426f803307de097c01580b5051a41cc00440338d0a14348cd912b07a500c600884a6805b0cdc26f84d70dee137417483f08033151c644856c802b170c839839b1a5d00362898375013a02b43cd40098056007c10b4007a04a420402b8bd6800702f415e920e8003000400a8ccb001238a400184031c56003471340019c56002471480011c4e00546658003001900061c7800109660fac8938a4500c205242348e2d1c56115c2bb8dbb000e005466580d71c620024714807f1c3e405c157904b0f5a176a003c4691c5a36ec0e180151996035c71880c500b60024714807f000e1b0c7b3811b0e42389409f83811a7a3772003c0151996035c0038d8f0066000c03240019c5638bc00a8ccb07fa2bac0368003002a332c71783fd000e363c01980d700ce1b0c79d8f67017200046f88e17038638b42348018802b38ac0008df10012000c203872320b2389c5a9844d002a24e2005c35d1c1d0006715802d1a6a00dc7138001001610d4643805101460dd401880091c52311c1c7803b07ae14440a0400b801638ac06d80091c52117c0dc800308e61e1438781cc806f00b469a800b1c560024714845f0372000c21b800d199600541d080db08de1e1438781cb03021872018ce2b001238a400180370062389a01bc3f5005a34d40058e2b01b606e40018001081200f43868783039606040358c868017002c716402d800e00b46c7400b801238a400188431c4e38ac0058031880e0034665400b800e1304421846907d60e646b780308013001c6c7800b1be2002469a802d831200e2004c00b1be2002471681b9009a38ac2238445005a389c0018c45188e00dc0c08049008e1b0c9038ccb02be3dc2024c04d1c56002c6f880091c5a116c06d8435057e1ca423784070092332a004c00b1be2001c6c791ff098200241fa84071bba332c12a84e300e500de0058df101b6000c01b81ca80131304004404d809a1304026800b1be2001c6c782bf1d261ca482184e3080e377412a8cca809b002c6f88e2b01b600b471380031c5a06e401b81cb030231bc66583f900921f7a01bc02d1c4e000c38687091ece011c9038ccb080e1ca2005c0870002118c0638003010e38ac026800b08c605246dd802d1c4e332c90386cb0d6a3d9c06b805b054200dc1698e22806f000401b82bb085e38944618e1e803338ac66580d700b6000400c8e250382092401b842f194e387a030c0070126363a026c02d1c4e000c02386c3240e002c66540479e7613040238e2c801701340058d34809b01a402684c71b76130471684630966001c6c78039030e3774715845b00c101360038d8f009a37740c38038809b3e346dd85351c5a070c0038d8f00ba01e40168e270082000471580d108b6118c394921907ea101c1508f03009900b6048802d1a69024e07780f11b763e346ee409180a2000422180a11faa0e44623850d1afe47ca039c469072e10cc7498087000230ac2a780c70a66081c7d385fc80a7166c3c140399c56014c03980d1000e363c01c8003080e13042638e2d1b76011c07786ef0da23c4c5ee8091023a389c21a849900962f5a039c0531c5603440038d8f0072101c3948e290872116404890a10db1014e71580071b1e00e40018ccb1846389c0398053087238a4016c02d08061ca2039ce2b19960ff47174047800e363c00184b3098e48546dd402d880612cc0038d8f0006000402391ff098e38b46dd81c31c2e3ac436489010059011e1fa91ff07ea000471680730846011a039c3f50722118c75a8f350e52311462380732182310c2a782b922b213441e9407387ea1ca42598463088638ac69a80d108b60184036c4c71b75018603c80071b1e000c00080ef03863cfc1509218808f332c03083f50e5212cc0038d8f0066000c6ee806d086a110c71584c71a6a03446dd8187008e0242036cf350722118c3948fc90a9e3a4c8598f4307a61a0c794406187ea47fa02ac44907a500c6018838f00aa012c20283d5224e48da02ace2b00620e3c20187291c5200ec66580d7000e363c01980031d3a21cc3c1403b886a10e41ea80511a6900c67138e2b006214d4716845b0076332c20384e1201a097a01dc00307f2215490340319c4e38ac0038d8f000600046f880db0062332c903800d0d9238a438781491b76132c0c481831a6a37740048c730a7100c62038729006205246dd40319c4e38ac714843708b2036c0038d8f000606d40668d350c3a060438984ca801b481c7da80d2801311a48c3878709e625c42994007801a31146238061000e00c47138055095a0e3c0048871136203f428585c90fca48a42a38ef6806338ac0038001001a00c4665803b08b6116471691ff1c510186000800d045e142c890806109b61344256841080c30004006822f0a16448462380b70261001e26d800d000d00ee00680030076481c7da87e08063330426d8006801b000c0008181006234d40cd81991be237740d980611c4e38ac06d81cb0e1a3d9c903800d199500b60168cca80d710d422180ea80c300c469a819b00d500c60308e27006201ae421902c806301ac0308e27030206446ee80311f2636ea018cccb1c5638bc0dd80310196000c1fe8053120210d421c86c30d9a)) (q (ReplayFast.packedGroup 6 0x84c27b8525145e350a00cc0070a02011c01785c30a7214941004013890e0e4a003c5c30026005400c802109ba001a010c01309ae00642e1814e802700642e18013211e15b42a58290802700bc00a8027008e004c81680210092004429c8509118a1a1c00c800507423af48a6804f009629045be8b73065a2bb402680f8809f23145148bb717460cb45768ae1009b0b8c45f82608097103c52e8b9715da0b945524021805e005400885c30c06182c0298047002640b401385390a12231409885cf00320014010804d00a22d744d08b49146e013c1d0804b16d5014e2e1857322460bda028cdab1b520ff4655404f8b8615d417b804f0c25012e4628005002a012c02883030e821de422088bf021501461728a988097012c0d3404d918a25044b7894f12c6238c481895b1dd20e9c025c79106ca2bb2024c9bd1366103c4d14027805e005a010c0190026005402385c3083a15bc8aa854b009613141ea40198026011c26f8005205a136c1fa802f0ab600440988019068a366c6cc8d9d1aee1f7c09080528033004401780171189004e01785c30026180c780846d057a00842ff83e3003100862e186031ac22f6c295886b004a30aa009c015005e45d42e186030c1611b416e8027004214ac276801301020122013c5c30c0611b4305801509ba009c11c81470ad500862e1860b0c0611b40108bdb04a213b2024c017009900862e18019831e180a00ac047002a14a437f8ff3005e170c0f74015808e1bfc01785c3002a135c88989cb08da00642ff40158042004c14782fb09aa0052010c02f0092456445f85c3004238441e7809e8043012402386ff005e170c8ac850b00421142024c0470dfe3fcc285802f0b860124028845119fa1ae41c887ab005a3a8c45f8efd06ee005c46583171a3a266a028c5c3014d012602386ff005e170c31e851d014e1ae2023c5c30092180c4e5804708d63a6a023c5370b86182c0238239000a08ec38d9001041e00bc13e88bf00220124074860313960ddc5c6921914de356416b838f0ad901262e1860b0a6e14d402480471fe605fc00882390ffe02e404380810106397472d8e591bc60bb427288b0809b02e441c882b119e22e40fa88c08093170c02484df0c16135c84d900d029d012602385c30c4e3d4437b4047808e381426b84df22b2088a023c5c300923c0400891130a6e04dc017915901d20b640e881950c7a34a48aa82dd0f4a173c70286270a7618cc19b8535023e076422882d5009a17bc009893509b61354023404d8b9e17fc74d86a310b2233c43b812306f2092a024d1590b8615bc8aa854d0e4602d2023c047174e29ac57290631761011e59d8b29163e0794582403d8182030c2ff403385c205a2017cf0104262fd414a85bc805b00cc017802c8077455c1b4402f8b8a141421281e9005e07ec2da817503a6025474f402d805a14142e280330ce600ec31784f3007a1a043118eb6807b19cc28285c5083e021c17c8688807719048334033805a107c04281d4805b171484c8505005a171401987db1772171401985050ce61a2407186da8067171401990988073171430240338c42157401685050b8a331c5dc402d8b8a0db401682dd00660a7c14b809b1166181a019c0330b8a14141b686730d124004076802d00720a1c84c403985ba188c1b6821f0b8a0a6c61d809b17f2181a019c41f010e0b7c666402d8a0a05fc01685050ce60db42e290ab09ed00b604b80ed0c5d001619b803301ee001448b879f09ae137c26e86f70cb624644878909121a18a43138643122a11e40168ed71d7e145428b85190f221e2c48887690f861e5c25c80391226164c29e86dd172a1004106857e8073140427b85c31e5226a47848200805b0e841d583a71226489c485400581ee00cc0168337000a238c3cf84d709be137437b865b11ca236446988d70c52190c46f80390076237410a83ab11c23b5c28a85171e12236a01dc033005a03dc00288e3066e1bdc3138039244e0e8401d865b09ae236432184dd11ae1e7c4728ed70a2e2d8c650842511b500e6019802d000a0cdc07b88e309be234c37b865b11be135c46c86430c4e18a426e88d70f3e239446a9163074e1e4476b87b90a2a145c5a388db00722372002c033066e0014018879f09ae137c26e86f70cb618a43138643007a24e44a58951128a250c0238049074241ca024c03312863b5c28a85170b86251c794825c808f25242c98738807b00c419b86f70c4a196c26e84df0f3e18ec019802d0a1600f43ba8727007624c40988383001e011c0218925125e164c6d04047806623ea01ec033002200c426e84d7007a23ec17288e7125224ac18381ed03e642f4497403d80620cdc37b865b005a1e7c6504005a44a001201dc3370dee189c1044005886a03dc0198337000a23dc3cf84d709be137437b865b11f223b447488eb0c52189c32188f322c60e9c3c88ed70f72145428b8b4711de23c401cc5010b863ca427b400580620cdc0168435048a00cc26e8929005a004426e8131011a0014019811911f500ce01984d7006100de46289d8806700b419b80310f3e137437b86290c8600440198a0914fa29ec4c18a8920be11e43c587950f2e1c1c84286f50972145453f81530a0213e40b0818a80670ce44bc8a1f144211e4808813d0e4900b6018802d00620cdc37b865b018a) (ReplayFast.packedGroup 6 0x2040048003006600f411a800100c22cdc04284ec80c3002431d8641094e020463a8033007a187c33e81211db601fc40f40338c7624d401981208007020431d8641094e31d4004867d000600f449a81210eb613b2001c00307c2207a01ecc290cfe1a0433e8bd1007a055c6008060810313b41f08b5f0c7619042538c7501020484276845707ea2cdc0428001045a08d46198bd118e221544e140858af211ac63c408181d205a203fc0bf02d100f603f8c0a80132d7c01e82ab05ba02040048c33012a18ec3208a42801300f416e80810c7a18fc320823b00120f8c82282c70075020631d80308007187c30d80c5000501fe5e88151185100f631e861f0c7e190416e80a7010a020405c922f1bb201fc61f8c5f17de00e4139803d106e20f441a85d1192d029e276846b1895026630f922f002e01fa04ac63d0c762cc203fc2dd0c7a18ec32080b91bb2231c61f40778c9e0df4773403b8022286c01d84d714ee249457591b509ba010201dc00710f500e601d8019186a14340108017040a178c0f18c0f0b7600e434f82eb1f0e093c0e78bcf0c0e0dbc455404f8b8a142c010820518d6323c81a40398b7e178c01c82e1009d00ee00380a5007600440108041150228944ca807f164500ee00880a5000e2f7a00cc817003100d63cb813d0971006630d809500321734877873480331964330865f0082008400b8d87000e029c59b80990022190c00c803500760eac2c98f1105ca2a148808a9c80772aac5d68bff05ca1ddc49a40198cb2198400b80070082029c00c8aab175a46d449a40198cb2005c59d804100421a2c1fa807d012a196433080171b0e001c32f8b370132186c0538019074201dc8de89350062045c51a887d04390066337861b03f217147f98e990032068437f852d03a900664c085c51d3219bc30d81f900220ddc00c87e70052427401d40a7802e00445154077893a01dc3c840958cb2005c32f8b37000e026433080211b0e01040088643014e284c52b8a6314ba293c5148a41081e48944e6843f14323afc3c8878b011e1de48798094814f196400b8a870cb2005c010865f166e001c04c86611b0e0104698873b234624d2051c0052315026629e8543177d02564db897f135e305c4c24093967a2a141be8ac080ff04647684041a44a00140038b0d13ba004450f81f300fe2c4c0208b0f14f6462c3a087b9231e211203fc01103fe010602082ab16250106806865b0082137c00884d7066e2c4450f80a3012601fc04c8b148127287c53d82e509be2ba419b8007161a424466689dd012a08fc0f98092813324a45848a7b027a287c1728ae90c76001c5868af907a6080c04c8b0b0ce605248d881f313ba1cc409880431ac5028e49484d7161229ec09e82e515d2001c586901513ba42441e9820302923742017c1170c1d002e005802e8143002c358409f801641e204dc00b0d55025e00586b2812314b4127408b89ae1a2c03e83f501160964806823320661304048409584721bda049d1b107f60fdc664408b8022288c912868b00fa022c2c988170f3e0cdc59389e1147629fa045cdef0022296c0458def1541022e1728def0f3e0cdc3458817244a01f45da89ff03e6333404591b081231964158408b87522dea03fc6590dee40cc2f485510466182203ecb2b0436001c01a84df165101ee0038b2280f318fc31d84e080ef1f4c4bd406982f629247f3400d821a003201dc0110a161a6c34b80210c363a9c223802b003e488c04f80bd04ca00ec1bb400b80ee002c03d807f012620840038891002220fc00b8861004619c443f8079105e1d740458885217e01a203cc07900fa20b4375918a80ef024403b40938302002c052800711210246005833b10c1022e353800a80ef004441f400b9026004441f800b00ee1c0c39f866910c101de4098011107e01e4005811300f60632005c8210016226a035c2ef0531002e03583751246002c0088076801701fc03c807d0cea19cc399800b17ca02445f4400b8e663e143398675013a3ccc049800b04d6022c062825681271ccc03f807d18b21c545e48c5c80d701fc03c807d00d61ccc7ac8be518b23ccc5e4902c80d7004426e807706de221441f8093000a045c035886c812701e403e880b101e21243ab86e3105a001c40d4091a1ce3bea03bc07714bd01ce002830280db045447d406b9e1e2122034c88b00422282033c011142d019633a828a80c32fec5fe868880b706948c5405391f60b6c48d405187de0fc401581de809f21ac06386a10576181a026c2e50fd5012e91288e6808317840204019803234b200ac667002901260dd91c0808f16ec07f40418cb621bc2dd88510ded00be0f9853f05ce094c0bd90c523621d0439d80410dc61f4c7b0882d04ee168c2d38be3019e061c21d82b508c206f47a9402d85ce07cc0bd87410e761f4c7b08ff10d1e3b4a010c527206614a401084d709be0962010c02d0042004469185ef059221ac69c80e5059900b629385010ff63424314918709ed008600889ef1a46149c28086a30d4a008431485ef0be213dc8bf8e9b0c5e05dc0148ccd0859008607485270a021a8c3528629057a13dc2338020804f010c4bc40219a46149c90c8a6f1b1a45fa00cc02d0201005601880228027142c3934007800e011c00985290032100c8474013800e14042e180150026))) (q (q (ReplayFast.packedGroup 6 0x3fe414440c781de008c00a40bf89c20ba437b40b9800e005201dc401007502b61fc803a814f0ff401d40a587ee00ea050c3fb0075024627184968113138c77c403d89f200f203cc4fb007901de0b9803c80e3141c01e406f8a0600f2034c50100790196337806480bb017405040638ab6056a02fce431bc21394722404f875200ea01cc001002900de113861313b500660318018804b07cc51a80bd07421d0467e86e3011204bc13d40198032009406b402180fe005200cc039004200f4012808f081e013c02f80e7003200dc34f851509ce1e8c3db8c35000e0054008806f0d8235d40348a1e80df02e44cf4037804a008401e808f009e0064207805f01ce02fc61a8435000e005400885cf0be217a434e8a390fa21e3c03780b92076000c0d580a5244a33d4076803680df103c003801514721f443db84350c2235d40db80e900d307cc91280d080bf00940478007002a135485287fb0076036407785cf0b260caa027c021007a00940038015009e173c2f485e301de023c2078a390fa21edc5a38078809f136c00880250c06171c00380150b76023c29f868509a2008401e803b0062017c315865f01de2d1c2c987b31db21f347f2824d00d23a140b08eb7009e03aa034c61708fe038c80a80c680bf00940188007002a00ec1d484350b7600842e98c35007a023c207805f01ba394202fc025050100e621a866f00be00e4313801904fe2aca02fc5e3040a16ec21a802100be006403b8bed00de024202fc5e30b7610d4010866f0e02017c03b86a106aa02b202fc5bb086a00842f186271d2616c201cc02100be01c461a8038809f03340f9806901bd000600084d50076156c0538021040a1fec85284d1009e00f404785cf01de03942c98ad1152e036a053c00109aa00ec26885a501e200c418282c0812b159c3ca86151f05000626a803b0ab603cc33885bb040a03dc066814309a2000405380950b4a43fc01e80e5058203dc066811912da0b740b1879101de1ee409540f3811e07b426a803b01b203dc06685c70286029c01e82dd052e0a7c126808901e6333406b40d9811e00ec2ad801100421fec85284d1007a173c0778593244a013c0728ad101b207cc4ed404f8ff617c4440804e81f3045c07840f783e60b02079c53f081e3f941d483dc801b1cf43a9800c802b005459840bf802a02fa078c015126900de00a803681df005459b40ed802a042a075c01514d103a600a8a4e81cf00546c340e5802a0572071c01514ad037e00a8ac281b700545b940d9802a290206bc0151609035600a8a2a81a7005454340d1802a27e2066c01513d1032e00a8b3e819300544cd40c7802a27f2052c0151355023e00a8b3a8047164c01d4015802a008a045c1710079011e16e8ca8802b136c00380148073170412d85e705d5005602392250029005e27b803c802b0294063808b0ab6199c00a80170ce216ec5f58031021e00e46fa808f2209031e2ad86670fde005400b8beb006200e48a18d030cd500e626d8038811f1cf426781f3231616440bd8a70811702941b7850d0116023a061c17d160d03061d3803a806b171401a40bf8e9a1a8c3508b370a2a173c68f4025817e137c26b80c1004a2f9a060c0bf09be0b147c540bf89ae137c5a740bd83e60c2205dccbb09ca338a05ac3750e59015e1e9805704de142c2e68230812300840484099800a02d404c8007163200240f984df09ba00ec0208305125502de01e8673010900260048b1e801b05ec1a781ed001900260038b190cce002405ac0111441002658f8009002d026691289de80132c7c00480050ce20aac04c807f163617dc4ef8ab90b2206a2004c007001100060008a02816700042b240af80020a12056c00102b1029e000851c8133000439840978002075a04ac00103f1022e00081e0810b0004747407d8002068a01fc0011a5100d600086888067195c2b14023800e005601a803b0b2e029400b866700fa008404280230062005401980110d4e19ac268889f15122c1c49b8ac5145a1fbc3f68b2105ca0ea456f83630f6a1d1c7f5813d074641c401f811103e20dec19a909f012d00ce425836f024e1f62011c07d004200cc01d8035008201f401080850b2e008c3978138810b19143258a8880fb00ec01a8597007a01f401c804120921e4c3fb86a7015e04a4544407d8022000401d8035014a005c501859709a244cc33380310cd61fbc39e87b5002a01f40428b4705563f0203ec00109a244cc0528597002e199c5018031002a19ac3f787b50e7a02141d48cfb00f9021653c8a1d2316276a03ed071032e289c4f2918b150500d654080110cce2ffc023801700763fa401084d1007a2c64497803515aa2cb201ac47f0c96165401a910e80ef178c34f404780723fa201ec0071646000453f801114460b94023808b165600f44968005010a2c5c03e804120d21d2467d80771575021626b804680fb1374023c04716520aac5924047800200f48268b2b165200e4288801703c20dbc57b807d07ea15dc0234081800213c203fc00119f501ee1d4807989b600ea01ec03d125901861d5803a807b00f459480a500f500f626b8b1709ba00f402091b514fd00f60088a22802700040094009802e205c0528fe88003485c000800900f1000604c800080671a9c0574003918a00e40d6400196be18ec32084a718ea) (ReplayFast.packedGroup 6 0x241a004c03511f60104018802b141200645168651244a27140038a25004a0264014801301b200345f58a2900a6019c03f89790262045469380090a2a01a401e86ff07a6358a009c53d0046004c2b08f470af500ae01a8007144a0104018806080530044504813d0131005e06081170041004e00985770b9e04ec5bf40138022004c2e88a290b7643da009c033002e015429e82e50c9a15dc2e780290d260cbc01587e30f3212f404c803900b6004c020402b8056010423c809900b6004a015c4770072026402b8058805300cc2bc805505ca193401587490ece00540148099007611e402e403b80aa00cc2bc802b0ece19341728749002a00a404c87990d1a12d2014c53d05ca193401c804100b6401c01c8041043214f4172802903ee00ec010402982da00a2015c0330af20154015805d806a0102015c73d05ca193429e87e30056126c78e405b807202540308040807703d408b847908fa026404d805d0d8602ac7d08095007500ce00b805505ca173c019805b00820184009c2fd0e16004c010405b80aa00cc011853d05ca19342bb8039013215fc3e087e308ee016623f806f0171015e04c847900ad00ce02a80170a7a0b9432685cf0066015e26d80408067025404c84790fc61d24019870b11cd005e02a82e50c9a028c0f987410e761ee43a38f6d0af21a3c00b40558ba2173c003813b165d0016002807680a700140584051800a016a019c0050065013e0028544805f0014017404d800a0b6a023c00500a500b6002802c80170014005403f800a013201bc005036100ae0028ff4805300145304021800a440a00fc0051fd500760029068803700148284017800a0cc200ac0050665004e4e2811711cd00360068031171a14dc012853500410036912800d011a00c429a8537002601440128149006a00640088007005600541c1803f00ca005c057846b018a099c01481910326006c226801d00c60a943048225046601646c0808b008e0a4c05280a119b5007672f8cd7014e398200dc44d001e0acc0614017801a00fc0328019002a0e0c0158013004a14dc0a48535011a00c401a8011000e15dc82c80ad046e08fc11e8eb3089a007400d801f04d244a431980170112320c0278037015e115c02a800f016e045c241405580be38cc6a58e19019e027a027c383002201ac03182a51a6e011a01fc02500621ca200ac02500621ca41b780130a6e14d40188071007e013c7598014807f003404680310a6a14dc00980510322064c0b789051d3617ac4278609044a08cc02c8d808057003404680310a6a14dc0098051039e009401a854f0bea00fc015823704521ca474d85b900e20f9400a8091012d0146041808700ea00a2015c54f0ce20044046803f015202cc2294013806200d4003801310320f4c042809d00ae0a72009c035000e00c41e9801300a200aa009c035000e00c41e98011069614dc012801300aa1f92009c195006a001c01883d304de3bec00940558d0a01540d740518f620192027cf4f0029011e4e889f713e627c405e8008807f02342a7820a8057038403d90a88053005403c4027813a02d4023400d801a004401a8029026200940188027000a038a013c043004e01b40204029817600340148031009d00a605f800d004a00c400c802910520fc2014c1cf0a6a00342868025006201f4314862b0e520fbc1f88051017200ac01480c51422091c00a8089032a00fc1b085bb051a099205fc031004a003412f40bd938e045c4f840bb806a009401880bf148902e63948f89002d02de5068a2c80030d3400040ad859e000204ac4d90001023e32e8000811b196c000407d8dee000201ecc6d098600f203dc44900f9013e7c5902c806b1374000403189be0002010c0dd0e520fac00f83991d66008400b402589ae0002010c72907d6005401491ba802b00540108025006202840728cbc806339c42728de8804b029c05280ba8043008405380a519cd008667680a11ce9005606d8d0d015a039a006d00d0003001c91280010042003406b80150062004406a8035009e0252000c011001a005406b80cd01aa0004064808d00f607cc0788031022609e40688a35017100368488011019a02dc047803101e2003400a80c901aa044c01240b7819a03545f58015006203c4006800109b6006407780c70a7a02f408990fe801b006416080210002006401c80990196037c89880d3001a1e6437a80b681a744c401080df05ce006406580010072026400a80cd03e603c4180873b0e8e1514069409581be0b9c06681f306021d043dc828901de0b9c8d8837f011d00d626d80008027144c01a4009848612da001c4790c9e1ada000c0130022006402080cb01aa000c06f8001001211e43278007002a02543c590770a7a14fc0778beb011d02560008ebf0011000e02092250002026423c80cd002203540098007002a00840f980030f7a025425140138022006402080d50002002423c8007002a0eb407c80d701d2004c06680f7093e00c484540e98002002406a80df05ce44c43bb80f0817303bc4c4808e812304240484001800202e2073cded1cf6139473c40e599d213946764039800e134c01c4077822e0342038c07700e201e201ec4c9007902f60f98ffb0179018e03181ea81c736740718a451b2d038e0528d9881b733bc3568cbe81b3004451340d1817a)) (q (ReplayFast.packedGroup 4 0x5c009808100120074005801b139e2a24542802d14d9002e00488e71266246c408800f04a6002c023401d806a144c013401b806a010408b82e50032468c39d87450e8e005404c8479003e195c30c853f0125005601a804100b60082000c035008200140048abf00320b9c59c89311506478c3288117234600dc01f804d0e763d543a3871d009e005479780990092023c0004017806200d4009804100c2005c91280350026010400480430042006c17281f3139d005e01a804100c201fc00e807f004a2fac01a807f0012009402080230c2a14fc00b8932804b00d40208005001224c455f82e7002d008e01a804100c2003481680250a2a026423c90ed0f263b5c8db802f120d007601a8041000a00245808927156a2fac08b82e7160643e491289da802724bc0098035008200145968009022e003401286ff0132145423c8b591501004e01a804100122bfc018801705ca2a02001c09900061cea002c05d003a00c40118009000a018402880130095007600e8007125d007601a8041002700240028013004a0262009c65505ca11e409e801d008900160038a8100ba15dc0048013005600cc1d08005005100ce66682e10b8a424404a81551a5e461c108402b801200a400283ad14f100a691289ce802700240308005004608ac0254005800a) (q (ReplayFast.packedGroup 2 0x5c0098041000a00240008003132e0464498800b1505000e004803517d60104021800d000624cc0058a84801b00d40218019008224dc544800b85ca46d400a8098800700d429f80430082000c30b849f0f221f4c848897a8003005c0098181010200040068beb0015000e01a804100e60054001400b8032) (ReplayFast.packedGroup 0 0x88007006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29921 : (runProg 6 (evenMask 217) (s29921,get4 s29921 0) p29921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z6148,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u120 Z2908 120),Z7491,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4428 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z6592,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z424 65),(R Z4794 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5603 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6892,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3449⟩,⟨⟨Z652,Z4951,Z652,Z652⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5738,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u99 Z2651 99),Z7081,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4071 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R (R Z5343 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1900,Z6284,Z1900,Z1900⟩,⟨(R u121 Z2952 121),Z7572,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R (R Z4467 u32 32) u96 96),Z295,Z295⟩,⟨Z1129,(R Z5483 u91 91),Z1129,Z1129⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6726 u104 104),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R Z3259 u128 128)⟩,⟨⟨Z473,(R Z4824 u76 76),Z473,Z473⟩,⟨Z1340,(R (R Z5624 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2427,Z6934,Z2427,Z2427⟩,Z3503⟩,⟨⟨Z692,Z5000,Z692,Z692⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7143 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4264 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5371,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6400,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7661,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6783,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3341⟩,⟨⟨Z515,(R Z4847 u76 76),Z515,Z515⟩,⟨(R (R Z1415 u20 20) u32 32),Z5654,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u57 Z2515 57),Z6983,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),Z5056,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u126 Z2807 126),Z7251,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R (R (R Z4319 u32 32) u91 91) u96 96),Z141,Z141⟩,⟨Z1067,Z5404,Z1067,Z1067⟩,⟨(R u7 Z1993 7),(R Z6488 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3056 121),(R Z7774 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4747 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5582,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6855,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3386⟩,⟨⟨Z599,(R Z4877 u76 76),Z599,Z599⟩,⟨Z1495,Z5693,Z1495,Z1495⟩,⟨(R (R Z2581 u54 54) u58 58),Z7044,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R (R Z5239 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),Z6032,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u120 Z2852 120),Z7344,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1859 108),Z6188,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7512,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4436 u32 32) u96 96),Z247,Z247⟩,⟨Z1109,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1109,Z1109⟩,⟨(R u121 Z2117 121),(R Z6656 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4801 u76 76) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5608 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6898,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3469⟩,⟨⟨Z663,(R (R Z4966 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u91 91),Z5745,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2657,Z7086,Z2657,Z2657⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R (R Z5348 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z6310,Z1914,Z1914⟩,⟨(R u121 Z2956 121),Z7591,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4484,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5495 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2166 108),Z6739,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64)⟩,⟨⟨Z485,(R (R (R Z4828 u32 32) u76 76) u96 96),Z485,Z485⟩,⟨Z1347,(R (R Z5630 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u112 Z2432 112),Z6949,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩,⟨⟨Z700,Z5016,Z700,Z700⟩,⟨Z1724,Z5794,Z1724,Z1724⟩,⟨Z2755,(R Z7158 u104 104),Z2755,Z2755⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4275,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5376,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1969,Z6416,Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z7733,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4691,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5522,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2230 99),(R Z6801 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3355⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R Z4853 u76 76),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1461,Z5661,Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z6999 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3574⟩,⟨⟨(R Z779 u32 32),Z5198,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1754,Z5968,Z1754,Z1754⟩,⟨(R u126 Z2815 126),Z7262,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3795⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4356 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,Z5413,Z1074,Z1074⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6516 u104 104),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z3089 64),(R (R Z7789 u104 104) u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4772 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R (R Z5588 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6869 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3412⟩,⟨⟨Z621,(R Z4894 u76 76),Z621,Z621⟩,⟨Z1499,Z5701,Z1499,Z1499⟩,⟨(R (R Z2586 u54 54) u58 58),Z7056,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u65 Z856 65),(R (R Z5245 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1808 99),Z6080,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u120 Z2856 120),(R Z7372 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R Z5323 u91 91),Z908,Z908⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z7523,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4447 u32 32) u96 96),Z269,Z269⟩,⟨Z1118,(R Z5450 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z6680 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3221 64)⟩,⟨⟨Z443,(R (R Z4805 u76 76) u91 91),Z443,Z443⟩,⟨Z1322,(R (R Z5613 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u126 Z2393 126),Z6907,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3473⟩,⟨⟨Z679,(R (R Z4982 u32 32) u96 96),Z679,Z679⟩,⟨(R u65 Z1692 65),Z5757,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z7107,Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4204 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5353,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1922,Z6356,Z1922,Z1922⟩,⟨(R u121 Z2960 121),Z7596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5505 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6754,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1363,(R (R Z5641 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2441,Z6956,Z2441,Z2441⟩,Z3531⟩,⟨⟨Z704,Z5028,Z704,Z704⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨Z2766,Z7185,Z2766,Z2766⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5381,Z1027,Z1027⟩,⟨(R Z1974 u104 104),(R Z6444 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3031 57),Z7742,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5527,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6840,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3373⟩,⟨⟨Z551,(R Z4858 u76 76),Z551,Z551⟩,⟨(R (R Z1472 u30 30) u61 61),Z5666,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7007 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5211 u91 91),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1758,Z5990,Z1758,Z1758⟩,⟨Z2836,(R Z7270 u116 116),Z2836,Z2836⟩,Z3805⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4380,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,(R Z5426 u91 91),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z6550 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7803 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4778 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,Z6884,Z2334,Z2334⟩,Z3425⟩,⟨⟨Z632,(R Z4900 u76 76),Z632,Z632⟩,⟨(R u126 Z1544 126),Z5712,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2610 u116 116),Z7067,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3670⟩,⟨⟨Z873,Z5258,Z873,Z873⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6096 u116 116),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u120 Z2860 120),Z7413,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5338,Z932,Z932⟩,⟨Z1895,Z6248,Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7531,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4456 u32 32) u96 96),Z288,Z288⟩,⟨Z1125,(R Z5471 u91 91),Z1125,Z1125⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,Z3255⟩,⟨⟨Z459,(R (R Z4812 u76 76) u91 91),Z459,Z459⟩,⟨Z1336,(R (R Z5619 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2420,(R Z6915 u116 116),Z2420,Z2420⟩,Z3491⟩,⟨⟨Z683,(R (R Z4987 u32 32) u96 96),Z683,Z683⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5767,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7132 u104 104),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5363,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z6384 u104 104),Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z7646,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6770,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3331⟩,⟨⟨Z497,(R Z4838 u76 76),Z497,Z497⟩,⟨Z1397,(R (R Z5646 u32 32) u96 96),Z1397,Z1397⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6974,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3550⟩,⟨⟨(R u7 Z714 7),Z5046,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z5834,Z1741,Z1741⟩,⟨Z2771,Z7205,Z2771,Z2771⟩,Z3780⟩⟩,⟨⟨⟨Z87,Z4308,Z87,Z87⟩,⟨Z1051,Z5389,Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z6472,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z7757 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4742 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5549,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2276 108),Z6850,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3380⟩,⟨⟨Z558,(R Z4864 u76 76),Z558,Z558⟩,⟨Z1484,Z5674,Z1484,Z1484⟩,⟨Z2556,Z7026,Z2556,Z2556⟩,Z3595⟩,⟨⟨(R u65 Z840 65),(R (R Z5235 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z6012 u104 104),Z1762,Z1762⟩,⟨(R Z2847 u56 56),Z7298,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4421 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6566,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R (R Z7835 u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4783 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5598 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z6888,Z2344,Z2344⟩,Z3441⟩,⟨⟨(R Z647 u79 79),(R (R Z4939 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨Z2620,Z7073,Z2620,Z2620⟩,Z3675⟩,⟨⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z6120,Z1831,Z1831⟩,⟨Z2865,(R Z7451 u116 116),Z2865,Z2865⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5291,Z897,Z897⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6152 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7502,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4429 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1106,Z1106⟩,⟨(R u57 Z2099 57),(R Z6596 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z427 65),(R Z4797 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5604 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6893,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨Z653,(R (R (R Z4953 u32 32) u91 91) u96 96),Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5739,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2652,Z7083,Z2652,Z2652⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4072 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R (R Z5344 u32 32) u96 96),Z943,Z943⟩,⟨Z1902,Z6292,Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z7578,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R (R Z4468 u32 32) u96 96),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5484 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6731,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3260 u128 128)⟩,⟨⟨Z476,(R Z4825 u76 76),Z476,Z476⟩,⟨Z1343,(R (R Z5626 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u112 Z2428 112),Z6937,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨Z693,Z5010,Z693,Z693⟩,⟨Z1715,Z5784,Z1715,Z1715⟩,⟨(R (R Z2741 u54 54) u61 61),Z7146,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4267,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5372,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨Z3018,Z7699,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4648,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2222 108),Z6784,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3351⟩,⟨⟨Z519,(R Z4849 u76 76),Z519,Z519⟩,⟨(R u84 Z1435 84),Z5655,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6993,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R Z5193 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,Z5864,Z1751,Z1751⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7255 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3789⟩⟩,⟨⟨⟨Z156,(R (R (R Z4320 u32 32) u91 91) u96 96),Z156,Z156⟩,⟨Z1070,Z5406,Z1070,Z1070⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6492,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3058 121),Z7775,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5583,Z1235,Z1235⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z605,(R Z4881 u76 76),Z605,Z605⟩,⟨Z1496,Z5694,Z1496,Z1496⟩,⟨(R (R Z2582 u54 54) u58 58),Z7045,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3635⟩,⟨⟨(R u65 Z851 65),(R (R Z5241 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),Z6040,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 Z2853 120),(R Z7360 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3983 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z904 84),(R Z5317 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6194,Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7513,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z259,(R (R Z4439 u32 32) u96 96),Z259,Z259⟩,⟨Z1114,(R Z5443 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3211⟩,⟨⟨Z436,(R (R Z4802 u76 76) u91 91),Z436,Z436⟩,⟨Z1317,(R (R Z5609 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6899 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3470⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4979 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z5748,Z1659,Z1659⟩,⟨(R u99 Z2658 99),Z7087,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5350 u32 32) u96 96),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1919,Z6316,Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R Z7592 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4492,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5497 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2175 108),Z6742,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3317⟩,⟨⟨Z486,(R (R (R Z4829 u32 32) u76 76) u96 96),Z486,Z486⟩,⟨Z1349,(R (R Z5631 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u112 Z2433 112),Z6950,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3522⟩,⟨⟨Z701,Z5019,Z701,Z701⟩,⟨Z1726,Z5795,Z1726,Z1726⟩,⟨Z2757,(R Z7161 u116 116),Z2757,Z2757⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4276,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5377,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1971 u104 104),Z6428,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7736 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4692,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5523,Z1182,Z1182⟩,⟨(R u99 Z2232 99),Z6808,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3357⟩,⟨⟨Z547,(R Z4854 u76 76),Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),Z5662,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7001,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩,⟨⟨(R Z780 u48 48),Z5204,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1755,Z5972,Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z7263 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3800⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4364 u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1075,Z5417,Z1075,Z1075⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6524,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7790 u104 104),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4774 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1250 57),(R (R Z5589 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6872 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z623,(R Z4896 u76 76),Z623,Z623⟩,⟨(R u126 Z1533 126),Z5703,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2596,Z7059,Z2596,Z2596⟩,Z3661⟩,⟨⟨Z859,(R (R Z5246 u32 32) u96 96),Z859,Z859⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6084 u104 104),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u120 Z2857 120),(R Z7375 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5325 u91 91),Z909,Z909⟩,⟨Z1888,Z6224,Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z7525,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R Z4448 u32 32) u96 96),Z270,Z270⟩,⟨Z1119,(R Z5462 u91 91),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z6688 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨Z452,(R (R Z4807 u76 76) u91 91),Z452,Z452⟩,⟨Z1326,(R (R Z5615 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u126 Z2394 126),Z6909,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3475⟩,⟨⟨Z680,(R (R Z4983 u32 32) u96 96),Z680,Z680⟩,⟨(R u65 Z1694 65),Z5759,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z7112,Z2669,Z2669⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5358,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1923,Z6362,Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z7597,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4531,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5509 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6755,Z2189,Z2189⟩,Z3325⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4834 u32 32) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1364,(R (R Z5642 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2453 u79 79),(R Z6957 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3534⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,Z5826,Z1738,Z1738⟩,⟨Z2767,Z7192,Z2767,Z2767⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5382,Z1032,Z1032⟩,⟨Z1975,Z6448,Z1975,Z1975⟩,⟨(R u57 Z3032 57),(R Z7743 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4739 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5528,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2271 108),(R Z6843 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3375⟩,⟨⟨Z552,(R Z4860 u76 76),Z552,Z552⟩,⟨Z1474,Z5667,Z1474,Z1474⟩,⟨(R u121 Z2548 121),(R Z7014 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨Z811,(R Z5220 u91 91),Z811,Z811⟩,⟨Z1759,Z5992,Z1759,Z1759⟩,⟨Z2837,(R Z7278 u104 104),Z2837,Z2837⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4392,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(R Z5427 u91 91),Z1082,Z1082⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6552 u104 104),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5594 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6885,Z2336,Z2336⟩,Z3427⟩,⟨⟨Z635,(R Z4903 u76 76),Z635,Z635⟩,⟨(R u126 Z1545 126),Z5715,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2611,Z7069,Z2611,Z2611⟩,Z3671⟩,⟨⟨Z882,Z5259,Z882,Z882⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6100,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2862,(R Z7418 u104 104),Z2862,Z2862⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5340 u32 32) u96 96),Z935,Z935⟩,⟨Z1897,Z6260,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7537 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R (R Z4463 u32 32) u96 96),Z289,Z289⟩,⟨Z1126,(R Z5476 u91 91),Z1126,Z1126⟩,⟨Z2145,Z6722,Z2145,Z2145⟩,Z3256⟩,⟨⟨Z461,(R (R (R Z4813 u32 32) u76 76) u96 96),Z461,Z461⟩,⟨Z1337,(R (R Z5620 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2423 u48 48),Z6920,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3498⟩,⟨⟨Z689,(R (R Z4989 u32 32) u96 96),Z689,Z689⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5774,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7134,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5364,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4572,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6771,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3333⟩,⟨⟨Z499,(R Z4839 u76 76),Z499,Z499⟩,⟨Z1398,(R (R Z5648 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,Z3563⟩,⟨⟨(R u7 Z716 7),Z5049,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7217,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4313 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z5392,Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z6476 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R Z7761 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4743 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5562,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z6851 u104 104),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3382⟩,⟨⟨Z560,(R Z4866 u76 76),Z560,Z560⟩,⟨Z1485,Z5681,Z1485,Z1485⟩,⟨Z2560,Z7037,Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5236 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6020,Z1763,Z1763⟩,⟨(R Z2848 u56 56),Z7301,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4423 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5433 u32 32) u91 91) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R (R Z5599 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2345,Z6889,Z2345,Z2345⟩,Z3443⟩,⟨⟨(R Z649 u79 79),Z4946,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1564,Z5727,Z1564,Z1564⟩,⟨(R Z2634 u35 35),Z7076,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3677⟩,⟨⟨(R Z887 u20 20),Z5276,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨Z2868,Z7453,Z2868,Z2868⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),Z5305,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1848 99),Z6172,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7503,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1107,Z1107⟩,⟨(R u121 Z2112 121),Z6600,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z428 65),(R Z4798 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),(R (R Z5606 u32 32) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2382 126),Z6895,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨Z654,(R Z4964 u91 91),Z654,Z654⟩,⟨(R (R Z1603 u79 79) u96 96),Z5741,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u99 Z2655 99),Z7084,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z944 84),(R (R Z5346 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1905,Z6296,Z1905,Z1905⟩,⟨(R u121 Z2954 121),Z7588,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,Z4472,Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5486 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6733,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R Z3261 u128 128)⟩,⟨⟨Z483,(R (R (R Z4826 u32 32) u76 76) u96 96),Z483,Z483⟩,⟨Z1344,(R (R Z5627 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u112 Z2429 112),Z6940,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩,⟨⟨Z696,Z5011,Z696,Z696⟩,⟨Z1718,Z5785,Z1718,Z1718⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7147 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4271,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5373,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1959,Z6410,Z1959,Z1959⟩,⟨(R u57 Z3019 57),Z7702,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4680,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z6791 u116 116),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3352⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R Z4850 u76 76),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5658,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u57 Z2524 57),Z6995,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R (R Z5195 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z5871,Z1752,Z1752⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7257,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3791⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4328 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,Z5408,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z6500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u91 91),(R Z7782 u104 104),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4750 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5586,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6858 u104 104),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z609,(R Z4890 u76 76),Z609,Z609⟩,⟨Z1497,Z5697,Z1497,Z1497⟩,⟨(R Z2584 u58 58),(R Z7051 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3641⟩,⟨⟨(R u65 Z853 65),(R (R Z5242 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1803 99),Z6056,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u120 Z2854 120),Z7362,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3988 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R Z5318 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,Z6196,Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z7516,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R (R Z4440 u32 32) u96 96),Z267,Z267⟩,⟨Z1115,(R Z5444 u91 91),Z1115,Z1115⟩,⟨(R u121 Z2121 121),(R Z6668 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3219 64)⟩,⟨⟨Z440,(R (R Z4803 u76 76) u91 91),Z440,Z440⟩,⟨Z1319,(R (R Z5611 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6900,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3471⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4980 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5749,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2659 99),Z7092,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4191,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z997 84),(R (R Z5351 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1920,(R Z6332 u104 104),Z1920,Z1920⟩,⟨(R u121 Z2958 121),Z7594,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4500,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5498 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2177 108),(R Z6746 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3318⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4830 u32 32) u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1351,(R (R Z5638 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u112 Z2435 112),Z6951,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨Z702,Z5020,Z702,Z702⟩,⟨Z1729,Z5805,Z1729,Z1729⟩,⟨Z2758,Z7176,Z2758,Z2758⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4284,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5378,Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z6432 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3029 57),Z7738,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4708,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5524,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u99 Z2233 99),Z6823,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3359⟩,⟨⟨Z548,(R Z4855 u76 76),Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),Z5663,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7003,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5206,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3801⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4371 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6536,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7794 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4775 u76 76),Z387,Z387⟩,⟨(R u57 Z1251 57),(R (R Z5590 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2330,(R Z6875 u104 104),Z2330,Z2330⟩,Z3422⟩,⟨⟨Z625,(R Z4897 u76 76),Z625,Z625⟩,⟨(R u126 Z1535 126),Z5708,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u116 116),Z7062,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩,⟨⟨Z864,Z5248,Z864,Z864⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6092,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u120 Z2858 120),(R (R Z7390 u104 104) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4000 u32 32) u76 76) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R Z5326 u91 91),Z910,Z910⟩,⟨Z1893,Z6232,Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z7526 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z286,(R (R Z4451 u32 32) u96 96),Z286,Z286⟩,⟨Z1123,(R Z5463 u91 91),Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3237 u61 61)⟩,⟨⟨Z453,(R (R Z4808 u76 76) u91 91),Z453,Z453⟩,⟨Z1328,(R (R Z5616 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,Z3488⟩,⟨⟨Z681,(R (R Z4985 u32 32) u96 96),Z681,Z681⟩,⟨(R u65 Z1695 65),Z5760,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z7128,Z2674,Z2674⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5359,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7602,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4532,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z5510 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6756,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3326⟩,⟨⟨Z491,(R (R (R Z4836 u32 32) u76 76) u96 96),Z491,Z491⟩,⟨Z1365,(R (R Z5643 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6961,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3545⟩,⟨⟨(R u7 Z710 7),Z5035,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,Z5828,Z1739,Z1739⟩,⟨Z2769,Z7193,Z2769,Z2769⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4299,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5386,Z1044,Z1044⟩,⟨(R Z1976 u104 104),Z6460,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3033 57),(R Z7746 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4740 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5530,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6846 u116 116),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3376⟩,⟨⟨Z554,(R Z4862 u76 76),Z554,Z554⟩,⟨Z1475,Z5668,Z1475,Z1475⟩,⟨(R u121 Z2550 121),Z7024,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),(R Z5221 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5996,Z1760,Z1760⟩,⟨Z2838,Z7282,Z2838,Z2838⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4408,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1088,(R Z5430 u91 91),Z1088,Z1088⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6562 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7809 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4780 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,Z3428⟩,⟨⟨Z644,(R (R Z4924 u32 32) u96 96),Z644,Z644⟩,⟨(R u126 Z1546 126),Z5716,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u116 116),Z7070,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3672⟩,⟨⟨Z883,Z5266,Z883,Z883⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨Z2863,Z7428,Z2863,Z2863⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5341 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1898,Z6272,Z1898,Z1898⟩,⟨(R u121 Z2950 121),Z7543,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R (R Z4464 u32 32) u96 96),Z293,Z293⟩,⟨Z1127,(R Z5479 u91 91),Z1127,Z1127⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6723,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3257⟩,⟨⟨Z462,(R Z4816 u76 76),Z462,Z462⟩,⟨Z1338,(R (R Z5621 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2425 u48 48),Z6923,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3500⟩,⟨⟨Z690,(R (R Z4990 u32 32) u96 96),Z690,Z690⟩,⟨(R u65 Z1703 65),Z5777,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R Z7135 u116 116),Z2719,Z2719⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4252,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z5365,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,Z6392,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7654,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2215 u35 35),(R Z6774 u104 104),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3337⟩,⟨⟨Z503,(R Z4843 u76 76),Z503,Z503⟩,⟨Z1404,(R (R Z5649 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u57 Z2509 57),Z6979,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),Z5052,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5856,Z1746,Z1746⟩,⟨(R u126 Z2803 126),Z7232,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4316 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5395,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6484,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),(R Z7766 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5564,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6853,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3384⟩,⟨⟨Z563,(R Z4867 u76 76),Z563,Z563⟩,⟨Z1487,Z5685,Z1487,Z1487⟩,⟨Z2563,Z7038,Z2563,Z2563⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R (R Z5237 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6028,Z1764,Z1764⟩,⟨(R Z2849 u56 56),Z7322,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4424 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z6580,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z421 65),(R Z4791 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z5600 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2346,Z6890,Z2346,Z2346⟩,Z3445⟩,⟨⟨Z650,Z4947,Z650,Z650⟩,⟨Z1566,Z5730,Z1566,Z1566⟩,⟨Z2635,(R Z7077 u104 104),Z2635,Z2635⟩,Z3679⟩,⟨⟨(R Z888 u20 20),Z5283,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1837,Z6132,Z1837,Z1837⟩,⟨Z2869,(R Z7456 u104 104),Z2869,Z2869⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),Z5312,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6184,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7506,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4432 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6628,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5607 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6896 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨Z657,(R Z4965 u91 91),Z657,Z657⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5742,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u99 Z2656 99),Z7085,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5347 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,Z6304,Z1911,Z1911⟩,⟨(R u121 Z2955 121),Z7589,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,Z4477,Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5487 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2164 108),Z6738,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z484,(R (R (R Z4827 u32 32) u76 76) u96 96),Z484,Z484⟩,⟨Z1346,(R (R Z5628 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u112 Z2430 112),Z6947,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3517⟩,⟨⟨Z699,Z5015,Z699,Z699⟩,⟨Z1723,Z5788,Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),Z7149,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4272,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5374,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1960,Z6412,Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z7703 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4688,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5521,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6796,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3353⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4851 u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6996 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨Z758,Z5197,Z758,Z758⟩,⟨Z1753,Z5964,Z1753,Z1753⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7260 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3793⟩⟩,⟨⟨⟨Z163,(R Z4340 u91 91),Z163,Z163⟩,⟨Z1073,Z5410,Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z6512,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7785 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R (R Z5587 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6860,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3403⟩,⟨⟨Z620,(R Z4892 u76 76),Z620,Z620⟩,⟨Z1498,Z5698,Z1498,Z1498⟩,⟨(R (R Z2585 u54 54) u58 58),Z7055,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3653⟩,⟨⟨(R u65 Z854 65),(R (R Z5243 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1805 99),Z6068,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u120 Z2855 120),Z7367,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3995 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R Z5319 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z6200,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z7522,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4445 u32 32) u96 96),Z268,Z268⟩,⟨Z1116,(R Z5448 u91 91),Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z6672,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z441,(R (R Z4804 u76 76) u91 91),Z441,Z441⟩,⟨Z1320,(R (R Z5612 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4981 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5752,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2661 u116 116),Z7097,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z4203 u32 32) u96 96),Z35,Z35⟩,⟨(R u84 Z998 84),Z5352,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1921,Z6352,Z1921,Z1921⟩,⟨(R u121 Z2959 121),(R Z7595 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4520,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5502 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6749,Z2180,Z2180⟩,Z3319⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R (R Z5639 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2439,Z6953,Z2439,Z2439⟩,Z3527⟩,⟨⟨Z703,Z5027,Z703,Z703⟩,⟨Z1734,Z5806,Z1734,Z1734⟩,⟨Z2761,Z7179,Z2761,Z2761⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z5380,Z1025,Z1025⟩,⟨(R Z1973 u104 104),Z6440,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3030 57),(R Z7739 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5526,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2234,Z6839,Z2234,Z2234⟩,Z3372⟩,⟨⟨Z549,(R Z4857 u76 76),Z549,Z549⟩,⟨(R (R Z1471 u30 30) u61 61),Z5664,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z7004 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3581⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1757,Z5984,Z1757,Z1757⟩,⟨Z2825,(R Z7267 u104 104),Z2825,Z2825⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4372 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R Z5423 u91 91),Z1077,Z1077⟩,⟨(R Z2052 u48 48),Z6548,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7796 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4776 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R Z5592 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2332,(R Z6881 u116 116),Z2332,Z2332⟩,Z3424⟩,⟨⟨Z631,(R Z4899 u76 76),Z631,Z631⟩,⟨(R u126 Z1536 126),Z5709,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u116 116),(R Z7063 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3665⟩,⟨⟨Z871,Z5252,Z871,Z871⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6094 u116 116),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u120 Z2859 120),Z7401,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4008 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z5327 u32 32) u96 96),Z915,Z915⟩,⟨Z1894,Z6244,Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z7530,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R (R Z4452 u32 32) u96 96),Z287,Z287⟩,⟨Z1124,(R Z5469 u91 91),Z1124,Z1124⟩,⟨Z2131,(R Z6710 u116 116),Z2131,Z2131⟩,Z3254⟩,⟨⟨Z456,(R (R Z4811 u76 76) u91 91),Z456,Z456⟩,⟨Z1331,(R (R Z5617 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2413,(R Z6912 u104 104),Z2413,Z2413⟩,Z3489⟩,⟨⟨Z682,(R (R Z4986 u32 32) u96 96),Z682,Z682⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5766,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2680,Z7129,Z2680,Z2680⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4240,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),Z5361,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z6380,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7634,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4539,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R Z6762 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4837 u32 32) u76 76) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1394,(R (R Z5645 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6973,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3547⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,Z5833,Z1740,Z1740⟩,⟨Z2770,(R Z7200 u116 116),Z2770,Z2770⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4300,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5388,Z1049,Z1049⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z7754 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4741 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),Z5540,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6848,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3378⟩,⟨⟨Z557,(R Z4863 u76 76),Z557,Z557⟩,⟨Z1476,Z5671,Z1476,Z1476⟩,⟨(R u121 Z2551 121),(R Z7025 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨(R u1 Z823 1),Z5233,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,⟨Z2843,Z7295,Z2843,Z2843⟩,Z3809⟩⟩,⟨⟨⟨Z194,Z4416,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5431 u32 32) u91 91) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z6564 u116 116),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R Z7815 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z410,(R Z4782 u76 76),Z410,Z410⟩,⟨(R u121 Z1279 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z6887,Z2342,Z2342⟩,Z3437⟩,⟨⟨(R Z646 u79 79),Z4936,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1547 u96 96),Z5723,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2613,Z7072,Z2613,Z2613⟩,Z3674⟩,⟨⟨Z884,Z5267,Z884,Z884⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨Z2864,Z7444,Z2864,Z2864⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5342 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z6276 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2951 121),Z7568,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R Z4465 u32 32) u96 96),Z294,Z294⟩,⟨Z1128,(R Z5480 u91 91),Z1128,Z1128⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6725,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3258 u128 128)⟩,⟨⟨Z472,(R Z4820 u76 76),Z472,Z472⟩,⟨Z1339,(R (R Z5623 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2426 u48 48),Z6926,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3501⟩,⟨⟨Z691,Z4996,Z691,Z691⟩,⟨(R u65 Z1704 65),Z5778,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z7137,Z2735,Z2735⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4263 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),Z5369,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6394 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7658 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4628,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z6777 u116 116),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3339⟩,⟨⟨Z514,(R Z4845 u76 76),Z514,Z514⟩,⟨Z1410,(R (R Z5652 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),Z5053,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5858,Z1749,Z1749⟩,⟨(R u126 Z2806 126),Z7248,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5396,Z1058,Z1058⟩,⟨(R u7 Z1992 7),(R Z6486 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R Z7771 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),Z5565,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z6854 u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3385⟩,⟨⟨(R Z571 u44 44),(R Z4874 u76 76),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1490,Z5686,Z1490,Z1490⟩,⟨Z2576,Z7043,Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u65 Z847 65),(R (R Z5238 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1794 99),Z6030,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2850 u56 56),Z7337,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4427 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z6584 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z422 65),(R Z4793 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R (R Z5602 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2347,Z6891,Z2347,Z2347⟩,Z3446⟩,⟨⟨(R Z651 u79 79),Z4950,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1594,Z5731,Z1594,Z1594⟩,⟨(R Z2637 u35 35),(R Z7080 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3689⟩,⟨⟨(R u84 Z892 84),Z5287,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6136,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2877,(R Z7459 u116 116),Z2877,Z2877⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29921 ok29921)
