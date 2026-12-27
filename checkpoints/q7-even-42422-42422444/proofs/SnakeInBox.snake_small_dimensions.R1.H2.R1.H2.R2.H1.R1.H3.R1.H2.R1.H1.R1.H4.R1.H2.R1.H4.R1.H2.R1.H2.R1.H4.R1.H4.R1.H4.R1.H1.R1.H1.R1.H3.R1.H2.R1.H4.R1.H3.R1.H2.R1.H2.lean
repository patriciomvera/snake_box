import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s17750 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450683002924) (lf 90117) (lf 90117)) (node (lf 58826892337187) (lf 7010429357724455305228) (lf 58826892337187) (lf 58826892337187)) (lf 134155788370116) (lf 1035913683047514123)) (node (node (lf 352267) (lf 9371846809433940754486) (lf 352267) (lf 352267)) (node (lf 1548445) (lf 6125057705276382412822) (lf 1548445) (lf 1548445)) (lf 8523800663) (lf 126450683002891)) (node (node (lf 47830836387863) (lf 1035947767908483158) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259987013) (lf 107764488405060) (lf 57729259987013) (lf 57729259987013)) (lf 3326235) (lf 126450682822680)) (node (node (lf 10805829783) (lf 630578721601978376) (lf 10805829783) (lf 10805829783)) (lf 186922681532436) (lf 3359079) (lf 8486403079600620503068))) (node (node (node (lf 1204359) (lf 819754093999734836) (lf 1204359) (lf 1204359)) (node (lf 1499315) (lf 828755799320117260) (lf 1499315) (lf 1499315)) (lf 1925227) (lf 136347495268363)) (node (node (lf 647215) (lf 9371981917422762115126) (lf 647215) (lf 647215)) (node (lf 4765294659) (lf 891795196571336726) (lf 4765294659) (lf 4765294659)) (lf 136905708437688) (lf 1117019160485757030)) (node (node (lf 1261025489527685128) (lf 1103466580228128776) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12175328513094792527882) (lf 999907975236288582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3391797) (lf 125351037157400)) (node (node (lf 1335331) (lf 675614717875765256) (lf 1335331) (lf 1335331)) (lf 1794139) (lf 3449251) (lf 8634103132980131954716))) (node (node (node (lf 2483200005) (lf 8043735278220454035508) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 675621314945531924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17114685671) (lf 954863185621057590)) (node (node (lf 5570207763) (lf 1053967664244621376) (lf 5570207763) (lf 5570207763)) (node (lf 55531042054213) (lf 891813892027105312) (lf 55531042054213) (lf 55531042054213)) (lf 3449251) (lf 100059182366744)) (node (node (lf 18143888236565) (lf 1103490770289606676) (lf 18143888236565) (lf 18143888236565)) (lf 5436465223) (lf 3342661) (lf 981870486713892892)) (node (node (lf 55528894341157) (lf 8191102041038283653128) (lf 55528894341157) (lf 55528894341157)) (lf 12913288357382577569822) (lf 116557292929035) (lf 900819985864507436))) (node (node (node (lf 581639) (lf 9150611980239078457396) (lf 581639) (lf 581639)) (node (lf 9076653868811560468630) (lf 101165002522644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2023635) (lf 1026930675263766600)) (node (node (lf 46732801155093) (lf 9371927884122838220872) (lf 46732801155093) (lf 46732801155093)) (node (lf 47833655337027) (lf 101166210678822) (lf 47833655337027) (lf 47833655337027)) (lf 3244303) (lf 981883680853491736)) (node (node (lf 103914386137229) (lf 1103490771363348516) (lf 103914386137229) (lf 103914386137229)) (lf 1728595) (lf 3490133) (lf 7822239228152575868956)) (node (node (lf 10847144912192639614982) (lf 882780300735184904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15369789635) (lf 125351036649483) (lf 136347495432236)))) (node (node (node (node (lf 155659) (lf 1035953265466703916) (lf 155659) (lf 155659)) (node (lf 3020201997) (lf 666609716033650700) (lf 3020201997) (lf 3020201997)) (lf 1892455) (lf 98965106622508)) (node (node (lf 1400971) (lf 8486457137089800208438) (lf 1400971) (lf 1400971)) (node (lf 35738356211743) (lf 7305658333195195957270) (lf 35738356211743) (lf 35738356211743)) (lf 7986667575) (lf 1026940568519524363)) (node (node (lf 84023517546408279781031942) (lf 1144040757645852758) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729259986953) (lf 122058139484240) (lf 57729259986953) (lf 57729259986953)) (lf 3522845) (lf 981894675969933336)) (node (node (lf 12819095707) (lf 7231790284410349322248) (lf 12819095707) (lf 12819095707)) (lf 52232641470535) (lf 3391851) (lf 8043735265026314502172))) (node (node (node (lf 1335435) (lf 98961818386484) (lf 1335435) (lf 1335435)) (node (lf 1466515) (lf 891813890684928012) (lf 1466515) (lf 1466515)) (lf 15772246187) (lf 954862086109429812)) (node (node (lf 1695879) (lf 1026930672914726976) (lf 1695879) (lf 1695879)) (node (lf 97322144410151951708749891) (lf 7453250302382673575962) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 210015244697694) (lf 1144050653854679160)) (node (node (lf 10404368998033136959498) (lf 134702523547656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14698504387) (lf 3359031) (lf 1035953265466703896)) (node (node (lf 6644097059) (lf 693629116385280008) (lf 6644097059) (lf 6644097059)) (lf 12765570287405265141786) (lf 3187075) (lf 9150620974244193681436))) (node (node (node (lf 11074084997) (lf 9150539922645040398388) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 828750302298767380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 974947) (lf 1026920777309929483)) (node (node (lf 10403111059) (lf 1144042956669141056) (lf 10403111059) (lf 10403111059)) (node (lf 125907571876035) (lf 87967910199328) (lf 125907571876035) (lf 125907571876035)) (lf 3211529) (lf 5771722776)) (node (node (lf 10477894764999764770828) (lf 1103472078725873686) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 6375989319) (lf 3293511) (lf 1116978477548273692)) (node (node (lf 15369281699) (lf 855785093397463048) (lf 15369281699) (lf 15369281699)) (lf 17114587295) (lf 9060057112) (lf 1026920777309929516))) (node (node (node (lf 1630343) (lf 9371981916323250487348) (lf 1630343) (lf 1630343)) (node (lf 136351858475188) (lf 882786896194338836) (lf 136351858475188) (lf 136351858475188)) (lf 1728691) (lf 1117002667811340360)) (node (node (lf 117108525670547) (lf 8634112164368642523208) (lf 117108525670547) (lf 117108525670547)) (node (lf 98530627489893313900199942) (lf 999890383050244134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3211543) (lf 1116991671687872536)) (node (node (lf 1302559) (lf 134701315325990) (lf 1302559) (lf 1302559)) (lf 6107619411) (lf 3424599) (lf 8486322014807327686684)) (node (node (lf 15503515811) (lf 909801896888844296) (lf 15503515811) (lf 15503515811)) (lf 15504007331) (lf 136348502523928) (lf 981894675969933356)))) (node (node (node (node (lf 548883) (lf 1117019159478976556) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 6272586616372495335436) (lf 1466419) (lf 1466419)) (lf 13208400238713586335814) (lf 9060220972)) (node (node (lf 9887652990688889487364) (lf 1026920777310191670) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 17114325175) (lf 855785094336987158) (lf 17114325175) (lf 17114325175)) (lf 17114783927) (lf 1035953265466703883)) (node (node (lf 100066162565254) (lf 9150621013826612281444) (lf 100066162565254) (lf 100066162565254)) (node (lf 57729796874249) (lf 104460584615998) (lf 57729796874249) (lf 57729796874249)) (lf 3277089) (lf 1144024264971190296)) (node (node (lf 14966841503) (lf 666607518621007880) (lf 14966841503) (lf 14966841503)) (lf 12618104422856248672326) (lf 3359091) (lf 9150539909450900865052))) (node (node (node (lf 1597603) (lf 1053941275965259828) (lf 1597603) (lf 1597603)) (node (lf 169328347856916) (lf 891789699013197836) (lf 169328347856916) (lf 169328347856916)) (lf 876589) (lf 981883680853491723)) (node (node (lf 2214731789) (lf 1035944469373550656) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 882790194729222170) (lf 15235326147) (lf 15235326147)) (lf 140204243140798) (lf 900805692213133336)) (node (node (lf 10537361555) (lf 134699301863432) (lf 10537361555) (lf 10537361555)) (lf 13624713357) (lf 3408193) (lf 1117019159478976536)) (node (node (lf 11476983971) (lf 7305631303900850290696) (lf 11476983971) (lf 11476983971)) (lf 122060489179290) (lf 3383707) (lf 900818886352863276))) (node (node (node (lf 13221601413) (lf 1053941275965440052) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091735) (lf 720657311219318804) (lf 105015777091735) (lf 105015777091735)) (lf 811059) (lf 109960223064128)) (node (node (lf 1220629) (lf 9371900862525073948744) (lf 1220629) (lf 1220629)) (node (lf 14295834821) (lf 90166933454884) (lf 14295834821) (lf 14295834821)) (lf 3326217) (lf 128649974349848)) (node (node (lf 1279039888305586188) (lf 1103469879971020826) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14966972615) (lf 3178833) (lf 7379508363183486566428)) (node (node (lf 15369281669) (lf 101164197412872) (lf 15369281669) (lf 15369281669)) (lf 1859683) (lf 4295163915) (lf 1144014369366392876))) (node (node (node (lf 9739988966106397196292) (lf 954863182198341686) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819259563) (lf 81370840432660) (lf 12819259563) (lf 12819259563)) (lf 2007253) (lf 1026937269984591883)) (node (node (lf 117110136348821) (lf 1144030862041071700) (lf 117110136348821) (lf 117110136348821)) (node (lf 127007486189767) (lf 909820588586516522) (lf 127007486189767) (lf 127007486189767)) (lf 3326231) (lf 954863182198259736)) (node (node (lf 6375612447) (lf 16443179088) (lf 6375612447) (lf 6375612447)) (lf 14295916691) (lf 3391835) (lf 85767678853148)) (node (node (lf 1368229) (lf 999873891047030792) (lf 1368229) (lf 1368229)) (lf 7047258211) (lf 810733703893778460) (lf 1117002666804314156)))) (node (node (node (node (lf 1138821) (lf 1144050653250650156) (lf 1138821) (lf 1138821)) (node (lf 3691405347) (lf 7453223273088327909388) (lf 3691405347) (lf 3691405347)) (lf 57731273498697) (lf 116553870049291)) (node (node (lf 253963) (lf 8486529194683838267446) (lf 253963) (lf 253963)) (node (lf 21475369022) (lf 101165136936982) (lf 21475369022) (lf 21475369022)) (lf 206716307161192) (lf 1117018059967332363)) (node (node (lf 18143619768329) (lf 9150639029324633423974) (lf 18143619768329) (lf 18143619768329)) (node (lf 13490495625) (lf 909834883848290372) (lf 13490495625) (lf 13490495625)) (lf 3227943) (lf 1035944469373550616)) (node (node (lf 35736342700049) (lf 7010438362724686807048) (lf 35736342700049) (lf 35736342700049)) (lf 1745097) (lf 3252619) (lf 1053928081825906716))) (node (node (node (lf 2483101701) (lf 8486403092794760036404) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 7010438369321756573716) (lf 101716973625493) (lf 101716973625493)) (lf 1925327) (lf 1053941278180196404)) (node (node (lf 5436088337) (lf 126450683002944) (lf 5436088337) (lf 5436088337)) (node (lf 14161633475) (lf 7305658338692754096160) (lf 14161633475) (lf 14161633475)) (lf 3227907) (lf 1053928081825431576)) (node (node (lf 14698143899) (lf 1103472078591655956) (lf 14698143899) (lf 14698143899)) (lf 13557596300) (lf 3547567) (lf 819740897712635932)) (node (node (lf 15235113123) (lf 738665112659066888) (lf 15235113123) (lf 15235113123)) (lf 69825364451415) (lf 3539327) (lf 1035926877187244076))) (node (node (node (lf 1105927) (lf 8634058110177997701172) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 7453250299084138692628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2007267) (lf 954873081225707592)) (node (node (lf 29139004497941) (lf 1053952271081717832) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295801989) (lf 891813892429758502) (lf 14295801989) (lf 14295801989)) (lf 3260685) (lf 98960341893144)) (node (node (lf 86322065875085) (lf 134700912476192) (lf 86322065875085) (lf 86322065875085)) (lf 1513254010252492816) (lf 3375445) (lf 8633886960198017777692)) (node (node (lf 56628540137507) (lf 7305793433487435923464) (lf 56628540137507) (lf 56628540137507)) (lf 6913024035) (lf 9060401176) (lf 119852807749676))) (node (node (node (lf 109960357789828) (lf 7822320307239519846454) (lf 109960357789828) (lf 109960357789828)) (node (lf 104466222497946) (lf 7305631311597431685142) (lf 104466222497946) (lf 104466222497946)) (lf 8121147495) (lf 1144030862645379156)) (node (node (lf 954862087049461892) (lf 9150611997831264501844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1035941177416278150) (lf 104465953521726) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3162395) (lf 109955995140120)) (node (node (lf 4228112407) (lf 134703462809670) (lf 4228112407) (lf 4228112407)) (lf 186922681647172) (lf 3318163) (lf 7822320292945868685340)) (node (node (lf 1515685) (lf 6051198665889813790732) (lf 1515685) (lf 1515685)) (lf 7047258149) (lf 85770967367708) (lf 1026937269984591916))))) (node (node (node (node (node (lf 155653) (lf 136347495612460) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 7231790286609372577804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 134155788370084) (lf 1053928083772227612)) (node (node (lf 614411) (lf 954863182332723254) (lf 614411) (lf 614411)) (node (lf 12685058205) (lf 7305649325995941199894) (lf 12685058205) (lf 12685058205)) (lf 8523800631) (lf 136348502523990)) (node (node (lf 47832447000599) (lf 1144034160575987798) (lf 47832447000599) (lf 47832447000599)) (node (lf 40136939708425) (lf 108863999836230) (lf 40136939708425) (lf 40136939708425)) (lf 3391773) (lf 139646432968728)) (node (node (lf 12819112095) (lf 5903624711100845686792) (lf 12819112095) (lf 12819112095)) (lf 14295916741) (lf 3424615) (lf 8633977032190565351452))) (node (node (node (lf 1335431) (lf 8043600170231632674868) (lf 1335431) (lf 1335431)) (node (lf 12282388643) (lf 7305676342096147333132) (lf 12282388643) (lf 12282388643)) (lf 1630361895557480490) (lf 819754097288069172)) (node (node (lf 81605370723245044590002182) (lf 9150639002936354357302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033730115) (lf 82470352060438) (lf 5033730115) (lf 5033730115)) (lf 2007229) (lf 1117019159478976523)) (node (node (lf 1261025489527668744) (lf 1103469878763061256) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13893198019) (lf 108858631127110) (lf 13893198019) (lf 13893198019)) (lf 3424565) (lf 139646433148952)) (node (node (lf 2617548835) (lf 7231817306008113594376) (lf 2617548835) (lf 2617548835)) (lf 52232909840411) (lf 3473785) (lf 9150611967044938924060))) (node (node (node (lf 4630814725) (lf 8412670159695316156468) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 7453178241490100633620) (lf 1499191) (lf 1499191)) (lf 15772475599) (lf 100064618528822)) (node (node (lf 1812127763) (lf 1117018059967332416) (lf 1812127763) (lf 1812127763)) (node (lf 11953868501719538221060) (lf 101165807829024) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 3514795) (lf 4295327768)) (node (node (lf 18143888236557) (lf 134700107366420) (lf 18143888236557) (lf 18143888236557)) (lf 6376005711) (lf 3162439) (lf 1026906483658686492)) (node (node (lf 55528894275589) (lf 747672311913824264) (lf 55528894275589) (lf 55528894275589)) (lf 14967070927) (lf 9060401163) (lf 954863182198259756))) (node (node (node (lf 1122439) (lf 9371972909123995729972) (lf 1122439) (lf 1122439)) (node (lf 12416639157) (lf 999900282278887444) (lf 12416639157) (lf 12416639157)) (lf 2023603) (lf 1026930675532202056)) (node (node (lf 46732801187861) (lf 8634103157169387765832) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687899719) (lf 891803991053746214) (lf 56630687899719) (lf 56630687899719)) (lf 3260687) (lf 1026919677798285336)) (node (node (lf 846764701413228692) (lf 134701181108260) (lf 846764701413228692) (lf 846764701413228692)) (lf 5839167571) (lf 3539285) (lf 819740899860201500)) (node (node (lf 10847144912193109417990) (lf 7453376393276635529224) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15369789603) (lf 126452897726488) (lf 139646432968748)))) (node (node (node (node (lf 286731) (lf 1117018059967332396) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 8191020978444014092300) (lf 3154468903) (lf 3154468903)) (lf 57731273482279) (lf 98959536521227)) (node (node (lf 1663115) (lf 8634031089679745056822) (lf 1663115) (lf 1663115)) (node (lf 69823350956087) (lf 747680006884605974) (lf 69823350956087) (lf 69823350956087)) (lf 17114800375) (lf 1117012563415990362)) (node (node (lf 100615985488019) (lf 1117021358502264918) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729796874309) (lf 12348883024) (lf 57729796874309) (lf 57729796874309)) (lf 3178785) (lf 1026930672914726936)) (node (node (lf 14966579355) (lf 7305577260705321746440) (lf 14966579355) (lf 14966579355)) (lf 47834326425623) (lf 3441003) (lf 8412670146501176623132))) (node (node (node (lf 1597579) (lf 981883680853590068) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 909828289194442764) (lf 1482805) (lf 1482805)) (lf 129207851638955) (lf 954862082686615563)) (node (node (lf 1695903) (lf 1035937872303685696) (lf 1695903) (lf 1695903)) (node (lf 13356277955) (lf 909828290133966874) (lf 13356277955) (lf 13356277955)) (lf 210015244697662) (lf 85764859985944)) (node (node (lf 87421711769747) (lf 1103486371437723656) (lf 87421711769747) (lf 87421711769747)) (lf 15772246211) (lf 3408183) (lf 1053967664244621336)) (node (node (lf 11476967587) (lf 6125039683181291503624) (lf 11476967587) (lf 11476967587)) (lf 122610245001371) (lf 3219847) (lf 9150638988642703196188))) (node (node (node (lf 13221568645) (lf 9371900851529957670964) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 7305631310497920057364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 974931) (lf 1035927978913873974)) (node (node (lf 12013723795) (lf 954873077937373256) (lf 12013723795) (lf 12013723795)) (node (lf 14295802051) (lf 828753601907441700) (lf 14295802051) (lf 14295802051)) (lf 3227913) (lf 119852807585816)) (node (node (lf 1279039888305635348) (lf 134702523662358) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 13893198023) (lf 3342663) (lf 1144000075715149852)) (node (node (lf 125906229436579) (lf 882806691161735176) (lf 125906229436579) (lf 125906229436579)) (lf 1144036915530023070) (lf 2952986635) (lf 1035927976698888236))) (node (node (node (lf 1122313) (lf 9150639001836842729524) (lf 1122313) (lf 1122313)) (node (lf 12819341483) (lf 882786897804951572) (lf 12819341483) (lf 12819341483)) (lf 1108019663920054450) (lf 1144024265575612488)) (node (node (lf 117110136283283) (lf 9371981927318366765128) (lf 117110136283283) (lf 117110136283283)) (node (lf 98531217785703672605851654) (lf 91266445082662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227927) (lf 1144013269854748696)) (node (node (lf 2214846491) (lf 134703329247300) (lf 2214846491) (lf 2214846491)) (lf 5839151171) (lf 3490135) (lf 8633895967397272535068)) (node (node (lf 15503646887) (lf 909801898499457032) (lf 15503646887) (lf 15503646887)) (lf 15772442819) (lf 139647037456408) (lf 1026930672914726956)))) (node (node (node (node (lf 548899) (lf 1144040757645852716) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 7453178237092054122508) (lf 3691421747) (lf 3691421747)) (lf 13208400238713586335782) (lf 4295327755)) (node (node (lf 9887652997285959254020) (lf 1035927976699150390) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 17114325151) (lf 882806692101259286) (lf 17114325151) (lf 17114325151)) (lf 16577781943) (lf 1053967666190827620)) (node (node (lf 819742003734659206) (lf 9371981942711529554020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13490512069) (lf 891820483728162884) (lf 13490512069) (lf 13490512069)) (lf 3227941) (lf 116554004594712)) (node (node (lf 1318945) (lf 6124994647185017716744) (lf 1318945) (lf 1318945)) (lf 12618104422856248672278) (lf 3391859) (lf 9371900838335818137628))) (node (node (node (lf 7158066364012550996100) (lf 7822320306140008218676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387137825643986964) (lf 5903633724897170210836) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 827437) (lf 1026919677798285323)) (node (node (lf 5435957261) (lf 1144030862041055296) (lf 5435957261) (lf 5435957261)) (node (lf 13624729795) (lf 882790196339834906) (lf 13624729795) (lf 13624729795)) (lf 3162371) (lf 85767678558232)) (node (node (lf 14698127515) (lf 134699302060040) (lf 14698127515) (lf 14698127515)) (lf 1654980) (lf 3440961) (lf 1144040757645852696)) (node (node (lf 12013854883) (lf 720650712538939400) (lf 12013854883) (lf 12013854883)) (lf 120410617757850) (lf 3408255) (lf 954862082686615596))) (node (node (node (lf 11074183301) (lf 1144013269855027252) (lf 11074183301) (lf 11074183301)) (node (lf 135802505339063) (lf 828753600833699860) (lf 135802505339063) (lf 135802505339063)) (lf 679987) (lf 9060401216)) (node (node (lf 29138736029715) (lf 981894675970048072) (lf 29138736029715) (lf 29138736029715)) (node (lf 15369576645) (lf 828755801064947750) (lf 15369576645) (lf 15369576645)) (lf 3178765) (lf 136347495268376)) (node (node (lf 88521223397525) (lf 1103472079396962336) (lf 88521223397525) (lf 88521223397525)) (lf 1695943) (lf 3211601) (lf 8043591149838238384156)) (node (node (lf 125906229436549) (lf 7305766411889671651336) (lf 125906229436549) (lf 125906229436549)) (lf 6913040483) (lf 109960223064088) (lf 109955995140140))) (node (node (node (lf 79791760533807327459983364) (lf 100061330014262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819194011) (lf 999880488116797460) (lf 12819194011) (lf 12819194011)) (lf 2007221) (lf 1035944471588290644)) (node (node (lf 810733704834072708) (lf 8412697198885266473044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 927851487757353094) (lf 882809992917844030) (lf 927851487757353094) (lf 927851487757353094)) (lf 3408153) (lf 1026920777309929496)) (node (node (lf 2080595991) (lf 16443179112) (lf 2080595991) (lf 2080595991)) (lf 14698569875) (lf 3440987) (lf 981870486714056732)) (node (node (lf 1515687) (lf 5534689831825006821388) (lf 1515687) (lf 1515687)) (lf 57731139264549) (lf 819740903148535836) (lf 1144024264971190316)))) (node (node (node (node (lf 1204357) (lf 819754092523339828) (lf 1204357) (lf 1204357)) (node (lf 1482931) (lf 828753600296828940) (lf 1482931) (lf 1482931)) (lf 66527500755017) (lf 119852807585803)) (node (node (lf 385035) (lf 8634103147273783115830) (lf 385035) (lf 385035)) (node (lf 175926223028256) (lf 882787997316579350) (lf 175926223028256) (lf 175926223028256)) (lf 25233924214) (lf 1144039658738401380)) (node (node (lf 18143619751945) (lf 9372063008604333998182) (lf 18143619751945) (lf 18143619751945)) (node (lf 110514207752328) (lf 999906875724660804) (lf 110514207752328) (lf 110514207752328)) (lf 3309863) (lf 1053958868151468056)) (node (node (lf 10625473221738958618640) (lf 7305586267904576503816) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 2040021) (lf 3375481) (lf 8412697168098940895260))) (node (node (node (lf 4630585349) (lf 8633977045384704884788) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 7305586274501646270484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2089191) (lf 1116991672695062580)) (node (node (lf 1204243) (lf 139646433148992) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 747685504442744864) (lf 15235375299) (lf 15235375299)) (lf 3260675) (lf 1116978477548142616)) (node (node (lf 14698111123) (lf 1103473178103300116) (lf 14698111123) (lf 14698111123)) (lf 1605772) (lf 3359043) (lf 900805692213264412)) (node (node (lf 8338730055520019054755) (lf 828753600028393480) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69825364418639) (lf 9059893259) (lf 1053941275965161516))) (node (node (node (lf 73735) (lf 9150566944242804670516) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 855785094202769428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2007251) (lf 954873081494143048)) (node (node (lf 46731190542357) (lf 1117002666804428872) (lf 46731190542357) (lf 46731190542357)) (node (lf 15369543813) (lf 909828290939273254) (lf 15369543813) (lf 15369543813)) (lf 3326221) (lf 900818886352863256)) (node (node (lf 88521223348365) (lf 134700912672800) (lf 88521223348365) (lf 88521223348365)) (lf 184723389923344) (lf 3391829) (lf 9150395794262824747036)) (node (node (lf 56628540203047) (lf 7453367386077380771848) (lf 56628540203047) (lf 56628540203047)) (lf 7181459523) (lf 119855827861528) (lf 125351036977196))) (node (node (node (lf 1138699) (lf 900819986804178998) (lf 1138699) (lf 1138699)) (node (lf 103366039781530) (lf 720658409120333846) (lf 103366039781530) (lf 103366039781530)) (lf 8121147479) (lf 119855827861590)) (node (node (lf 954862087519248516) (lf 9371972926716181774420) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1035941177349128326) (lf 891820490707484740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195163) (lf 116553870213144)) (node (node (lf 6375596055) (lf 16442523728) (lf 6375596055) (lf 6375596055)) (lf 186922681647124) (lf 3342687) (lf 900805693153017884)) (node (node (lf 1351817) (lf 6124985642184786214924) (lf 1351817) (lf 1351817)) (lf 57731139018789) (lf 1026906483658555399) (lf 1035944469373550636))))) (node (node (node (node (node (lf 286725) (lf 1053962166686400556) (lf 286725) (lf 286725)) (node (lf 15771984035) (lf 7305577262904345001996) (lf 15771984035) (lf 15771984035)) (lf 1099004218327990436) (lf 1116978478555529244)) (node (node (lf 1155211) (lf 8043735279319965663286) (lf 1155211) (lf 1155211)) (node (lf 1564735) (lf 738672809240461334) (lf 1564735) (lf 1564735)) (lf 7986798679) (lf 139647037456470)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703958) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729796874311) (lf 108864000032838) (lf 57729796874311) (lf 57729796874311)) (lf 3440925) (lf 954873077803057176)) (node (node (lf 14966595743) (lf 6124985639985762959368) (lf 14966595743) (lf 14966595743)) (lf 14295802005) (lf 3457383) (lf 9371846795140289593372))) (node (node (node (lf 1597575) (lf 8486322028001467220020) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 7453250294686092181516) (lf 12282388627) (lf 12282388627)) (lf 15772442827) (lf 98960341893131)) (node (node (lf 1302667) (lf 109956934729792) (lf 1302667) (lf 1302667)) (node (lf 5033746499) (lf 7453223280784909303834) (lf 5033746499) (lf 5033746499)) (lf 1999036) (lf 1144040757645852683)) (node (node (lf 10404098780955983101962) (lf 1103472077786349576) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14698537163) (lf 111057654382666) (lf 14698537163) (lf 14698537163)) (lf 3506485) (lf 1026940568519524376)) (node (node (lf 2886000675) (lf 7305604282303086018568) (lf 2886000675) (lf 2886000675)) (lf 1558297154224275530) (lf 3506553) (lf 9371972895929856196636))) (node (node (node (lf 9463472261) (lf 8486457135990288580660) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 6051252713483388846100) (lf 34638307581975) (lf 34638307581975)) (lf 17114685647) (lf 100061329932299)) (node (node (lf 10134659219) (lf 1144039658134208576) (lf 10134659219) (lf 10134659219)) (node (lf 11953940559313576148996) (lf 891800692518862880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3383707) (lf 109955994976280)) (node (node (lf 15944730714125) (lf 1103466581167652886) (lf 15944730714125) (lf 15944730714125)) (lf 5302214727) (lf 3227975) (lf 1035913683047645212)) (node (node (lf 10773348927598900822020) (lf 7305676339897124077576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 17114587355) (lf 136348502523915) (lf 100061329932332))) (node (node (node (lf 1237127) (lf 8634112153373526245428) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 101165002719252) (lf 16711622839) (lf 16711622839)) (lf 1859795) (lf 1035937874518523976)) (node (node (lf 46732801122309) (lf 9150611991234194735176) (lf 46732801122309) (lf 46732801122309)) (node (lf 56630687883331) (lf 8191246172719034187814) (lf 56630687883331) (lf 56630687883331)) (lf 3293455) (lf 1035926877187244056)) (node (node (lf 846764701413228684) (lf 134702523793446) (lf 846764701413228684) (lf 846764701413228684)) (lf 6107603027) (lf 3359063) (lf 8043600157037493141532)) (node (node (lf 88859811120685952352403462) (lf 891787498379329544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15772475619) (lf 126450682494987) (lf 954873077803057196)))) (node (node (node (node (lf 548875) (lf 1144039658134208556) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 666609717644263436) (lf 4228243499) (lf 4228243499)) (lf 57731273252903) (lf 100059182366731)) (node (node (lf 1155085) (lf 9371900852629469298742) (lf 1155085) (lf 1155085)) (node (lf 69823350956079) (lf 8191102048734865047574) (lf 69823350956079) (lf 69823350956079)) (lf 16712130791) (lf 1144034161180262490)) (node (node (lf 86871553228934) (lf 9150612001129799385178) (lf 86871553228934) (lf 86871553228934)) (node (lf 44535120437257) (lf 891817185193279550) (lf 44535120437257) (lf 44535120437257)) (lf 3211553) (lf 1035937872303685656)) (node (node (lf 12819095703) (lf 666607517010395144) (lf 12819095703) (lf 12819095703)) (lf 52232641372183) (lf 3285391) (lf 8486457122796149047324))) (node (node (node (lf 1335443) (lf 1026919677798383668) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 101164465651724) (lf 29140480991253) (lf 29140480991253)) (lf 129207784521898) (lf 98965106901044)) (node (node (lf 113260301992070) (lf 1144024264971190336) (lf 113260301992070) (lf 113260301992070)) (node (lf 13624713411) (lf 101165405175834) (lf 13624713411) (lf 13624713411)) (lf 1720444884563509310) (lf 819740897712504856)) (node (node (lf 10671595675) (lf 1103489669972656136) (lf 10671595675) (lf 10671595675)) (lf 15772377291) (lf 3424567) (lf 1117018059967332376)) (node (node (lf 12013838499) (lf 828750301493461000) (lf 12013838499) (lf 12013838499)) (lf 122060489244874) (lf 3416479) (lf 819754091852234796))) (node (node (node (lf 10000375941) (lf 981883680853770292) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 720657309608706068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 974899) (lf 1116992772206690358)) (node (node (lf 14161207443) (lf 8043735289215570313288) (lf 14161207443) (lf 14161207443)) (node (lf 15369543875) (lf 7453250307880231714852) (lf 15369543875) (lf 15369543875)) (lf 3260681) (lf 125351036813336)) (node (node (lf 1279039888305635340) (lf 1103490770423824406) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14966972619) (lf 3195211) (lf 6715425576528734748700)) (node (node (lf 12148056197) (lf 891813890416492552) (lf 12148056197) (lf 12148056197)) (lf 1826977) (lf 98965106622488) (lf 1053942375476805676))) (node (node (node (lf 40133852209157) (lf 9371999930721760002100) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819341467) (lf 891794095449096212) (lf 12819341467) (lf 12819341467)) (lf 2040053) (lf 116557292945492)) (node (node (lf 99516339626117) (lf 981901273039814740) (lf 99516339626117) (lf 99516339626117)) (node (lf 98531217821735768226848774) (lf 101166479114282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3277079) (lf 100059853537304)) (node (node (lf 2214846487) (lf 134703463465030) (lf 2214846487) (lf 2214846487)) (lf 14698586323) (lf 3539287) (lf 900805692213428252)) (node (node (lf 127005875298467) (lf 999873890375827464) (lf 127005875298467) (lf 127005875298467)) (lf 15772442787) (lf 85770967023644) (lf 1035937872303685676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021358502264876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557187619) (lf 6272613637970259607564) (lf 3557187619) (lf 3557187619)) (lf 1108012517094375590) (lf 109955994976263)) (node (node (lf 85771370446980) (lf 8412697182392592056374) (lf 85771370446980) (lf 85771370446980)) (node (lf 140200551833759) (lf 891813891356016662) (lf 140200551833759) (lf 140200551833759)) (lf 2039929) (lf 1053967664244621323)) (node (node (lf 18143619768341) (lf 9150639028225121796196) (lf 18143619768341) (lf 18143619768341)) (node (lf 110514274869385) (lf 891820485338775620) (lf 110514274869385) (lf 110514274869385)) (lf 3162407) (lf 981901273039798296)) (node (node (lf 35736342749209) (lf 6272568599774962565128) (lf 35736342749209) (lf 35736342749209)) (lf 12618104419007622332438) (lf 3424627) (lf 981870486714236956))) (node (node (node (lf 872488965) (lf 900818887292551220) (lf 872488965) (lf 872488965)) (node (lf 169328347742228) (lf 6124994653782087483412) (lf 169328347742228) (lf 169328347742228)) (lf 1925351) (lf 1035926879402246196)) (node (node (lf 2214731785) (lf 119852807929920) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 84669375315994) (lf 14161600707) (lf 14161600707)) (lf 3187075) (lf 1026906483658555416)) (node (node (lf 10671579283) (lf 1103464382010146836) (lf 10671579283) (lf 10671579283)) (lf 13557596300) (lf 3506497) (lf 1117021358502264856)) (node (node (lf 15235080355) (lf 8191075019440519381000) (lf 15235080355) (lf 15235080355)) (lf 1826911) (lf 3441023) (lf 98961818288172))) (node (node (node (lf 13221666949) (lf 8412697181293080428596) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 7305658332095684329492) (lf 135802102669463) (lf 135802102669463)) (lf 1666396739890462770) (lf 125353386082368)) (node (node (lf 46730922074131) (lf 1026930672914841672) (lf 46730922074131) (lf 46730922074131)) (node (lf 125907571875973) (lf 855785095410728998) (lf 125907571875973) (lf 125907571875973)) (lf 3195149) (lf 139646432804888)) (node (node (lf 88521223397517) (lf 1103473178908606496) (lf 88521223397517) (lf 88521223397517)) (lf 1827023) (lf 3244369) (lf 8412526031313100505116)) (node (node (lf 1026919682161262724) (lf 855758701360300040) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7181475939) (lf 116557292929048) (lf 116553870213164))) (node (node (node (lf 9740205138888510980100) (lf 981884780365217846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 104466222563498) (lf 6125039690877872898070) (lf 104466222563498) (lf 104466222563498)) (lf 2023543) (lf 1035944469373550603)) (node (node (lf 954848892909928580) (lf 8486529211176512684116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8486430125394151096454) (lf 891817192172601406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3490073) (lf 1035927976698888216)) (node (node (lf 4228112411) (lf 1103490773510832196) (lf 4228112411) (lf 4228112411)) (lf 981901281160872082) (lf 3162463) (lf 1026906483658850332)) (node (node (lf 1368201) (lf 5682263784414951669772) (lf 1368201) (lf 1368201)) (lf 6778806309) (lf 900805696441352220) (lf 116554004594732)))) (node (node (node (node (lf 1335429) (lf 7379517383576880857140) (lf 1335429) (lf 1335429)) (node (lf 12148170915) (lf 7305658327697637818380) (lf 12148170915) (lf 12148170915)) (lf 66527500738633) (lf 126450682658827)) (node (node (lf 647179) (lf 9371972910223507357750) (lf 647179) (lf 647179)) (node (lf 175926223028256) (lf 891795194960723990) (lf 175926223028256) (lf 175926223028256)) (lf 25233924200) (lf 1144039658134208523)) (node (node (lf 1261025489527685140) (lf 1103463281693196296) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1663051) (lf 107759119499332) (lf 1663051) (lf 1663051)) (lf 3244331) (lf 1117009263874179096)) (node (node (lf 10805829789) (lf 675614716265152520) (lf 10805829789) (lf 10805829789)) (lf 2040009) (lf 3408249) (lf 8486484144393913319452))) (node (node (node (lf 1409392645) (lf 9371846808334429126708) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 675621313334919188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892559) (lf 100059853537291)) (node (node (lf 1543675923) (lf 1026940568519524416) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 7453250305681208459296) (lf 1613893) (lf 1613893)) (lf 3293443) (lf 1144000075715018776)) (node (node (lf 8043492070650799079562) (lf 134702523645972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1695823) (lf 3178821) (lf 954848888547016732)) (node (node (lf 1351717) (lf 7305658325498614562824) (lf 1351717) (lf 1351717)) (lf 69825364418591) (lf 85770966892555) (lf 1116991671687872556))) (node (node (node (lf 188423) (lf 8486529193584326639668) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 882806691967041556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2007219) (lf 109960223178824)) (node (node (lf 29138736029701) (lf 1144024264971305032) (lf 29138736029701) (lf 29138736029701)) (node (lf 8412670170696942895236) (lf 101166210482214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3162383) (lf 954862082686615576)) (node (node (lf 103914654638229) (lf 1103473179177041956) (lf 103914654638229) (lf 103914654638229)) (lf 1513254010252492816) (lf 3424597) (lf 9371756723147742019612)) (node (node (lf 10846928735012479320070) (lf 882780299124572168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15504023779) (lf 119852807421963) (lf 126450682822700))) (node (node (node (lf 106507) (lf 8412616117599299239990) (lf 106507) (lf 106507)) (node (lf 104465551409306) (lf 8191075027137100775446) (lf 104465551409306) (lf 104465551409306)) (lf 8121147447) (lf 125351037157387)) (node (node (lf 1237015) (lf 9150621005030519259220) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 107764488208452) (lf 1646665) (lf 1646665)) (lf 3244315) (lf 5771886616)) (node (node (lf 6375858207) (lf 5460866824533992112136) (lf 6375858207) (lf 6375858207)) (lf 1531270608053633044) (lf 3514795) (lf 8043681221830785957916)) (node (node (lf 1515657) (lf 6272559594774731063308) (lf 1515657) (lf 1515657)) (lf 6778560549) (lf 1026906483658555403) (lf 1053958868151468076))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111596) (lf 548869) (lf 548869)) (node (lf 128654337392778) (lf 7453151215494289850380) (lf 128654337392778) (lf 128654337392778)) (lf 134155788124324) (lf 1144000076319801372)) (node (node (lf 1269899) (lf 8412670160794827784246) (lf 1269899) (lf 1269899)) (node (lf 35738356211759) (lf 828753600967917590) (lf 35738356211759) (lf 35738356211759)) (lf 7986798647) (lf 139646433148939)) (node (node (lf 84023517438318590189256710) (lf 1144039658134208598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 44535120453641) (lf 111063023091786) (lf 44535120453641) (lf 44535120453641)) (lf 3490077) (lf 109956934729752)) (node (node (lf 10671579287) (lf 828743704423596040) (lf 10671579287) (lf 10671579287)) (lf 1098995421161226388) (lf 3211625) (lf 954848888681562140))) (node (node (node (lf 1204363) (lf 8633895980591412068404) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 765688909446594572) (lf 1466531) (lf 1466531)) (lf 15772442795) (lf 900818890580885556)) (node (node (lf 1302663) (lf 981894675969933376) (lf 1302663) (lf 1302663)) (node (lf 5570617411) (lf 828753601236353050) (lf 5570617411) (lf 5570617411)) (lf 2089087) (lf 1117021359509012586)) (node (node (lf 85232590831888008332066826) (lf 1103473177297993736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15772278987) (lf 122052770775120) (lf 15772278987) (lf 15772278987)) (lf 3522869) (lf 1117012562409111576)) (node (node (lf 3422871587) (lf 693629114774667272) (lf 3422871587) (lf 3422871587)) (lf 1558295504352788506) (lf 3539321) (lf 8634112140179386712092))) (node (node (node (lf 10000343173) (lf 8634031088580233429044) (lf 10000343173) (lf 10000343173)) (node (lf 11437260579116744491030) (lf 6125039689778361270292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 139653682086094) (lf 981884783385329718)) (node (node (lf 10403094675) (lf 1117019159478976576) (lf 10403094675) (lf 10403094675)) (node (lf 11953940565910847266820) (lf 891800694129475616) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 3178761) (lf 116553870049304)) (node (node (lf 18143888187405) (lf 1103469879702585366) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3260743) (lf 1053928081825562652)) (node (node (lf 12148056227) (lf 7453250292487068925960) (lf 12148056227) (lf 12148056227)) (lf 14967070879) (lf 85770966892568) (lf 981884780365135916))) (node (node (node (lf 1368199) (lf 9150620987438333214772) (lf 1368199) (lf 1368199)) (node (lf 16711622837) (lf 7305793440084505690132) (lf 16711622837) (lf 16711622837)) (lf 1859763) (lf 1053952273028038728)) (node (node (lf 99516339626131) (lf 9371972920119112007752) (lf 99516339626131) (lf 99516339626131)) (node (lf 56630687948871) (lf 891803992664358950) (lf 56630687948871) (lf 56630687948871)) (lf 3162391) (lf 1053941275965161496)) (node (node (lf 846764701413179532) (lf 134701315129382) (lf 846764701413179532) (lf 846764701413179532)) (lf 5704933443) (lf 3408215) (lf 8412535038512355262492)) (node (node (lf 12282290339) (lf 891787499989942280) (lf 12282290339) (lf 12282290339)) (lf 15504007363) (lf 128651921014808) (lf 109956934729772)))) (node (node (node (node (lf 286739) (lf 1053968763756265516) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 6272568601973985820684) (lf 4228243495) (lf 4228243495)) (lf 56631493189671) (lf 100064886702124)) (node (node (lf 9887580933094851559428) (lf 981884780365398070) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819292319) (lf 7453250300183650320406) (lf 12819292319) (lf 12819292319)) (lf 16712130743) (lf 1035953267681312868)) (node (node (lf 100065692762246) (lf 8634112179761805312100) (lf 100065692762246) (lf 100065692762246)) (node (lf 57729259970569) (lf 891817186803892286) (lf 57729259970569) (lf 57729259970569)) (lf 3244321) (lf 1117002666804314136)) (node (node (lf 14966579351) (lf 8191020976244990836744) (lf 14966579351) (lf 14966579351)) (lf 65426780905495) (lf 3482023) (lf 8634031075386093895708))) (node (node (node (lf 1597587) (lf 1035926877187342388) (lf 1597587) (lf 1597587)) (node (lf 169328347856932) (lf 891789697402585100) (lf 169328347856932) (lf 169328347856932)) (lf 876645) (lf 98961818288139)) (node (node (lf 1140957193) (lf 1026937269984591936) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 101165405372442) (lf 14161584323) (lf 14161584323)) (lf 17114587327) (lf 85766202163224)) (node (node (lf 120407194837147) (lf 1103490769484300296) (lf 120407194837147) (lf 120407194837147)) (lf 8634058124478159274122) (lf 3350935) (lf 1144039658134208536)) (node (node (lf 15235063971) (lf 7231844327605877866504) (lf 15235063971) (lf 15235063971)) (lf 122060489244826) (lf 3359103) (lf 98960341893164))) (node (node (node (lf 11074117765) (lf 1026919677798563892) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503480342) (lf 8191075026037589147668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 811091) (lf 1144014369970962486)) (node (node (lf 7748434236364146507923) (lf 8412670170690432434248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182403) (lf 891802891542118436) (lf 125908377182403) (lf 125908377182403)) (lf 3293449) (lf 126450682658840)) (node (node (lf 1279038238836817932) (lf 134700241584150) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1695947) (lf 3342667) (lf 810733699129049116)) (node (node (lf 15369412773) (lf 101164197216264) (lf 15369412773) (lf 15369412773)) (lf 1818784) (lf 100064618266648) (lf 1116992771199516716))) (node (node (node (lf 40133852274697) (lf 900819985864589366) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684976283) (lf 891794097059708948) (lf 12684976283) (lf 12684976283)) (lf 2007269) (lf 1026937272333533268)) (node (node (lf 117108525670533) (lf 1026937269984608340) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217821735768159698950) (lf 7453376411968333201450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3293463) (lf 900819985864507416)) (node (node (lf 4228128799) (lf 134703731900490) (lf 4228128799) (lf 4228128799)) (lf 14295916739) (lf 3359067) (lf 954848888547180572)) (node (node (lf 1035927981061849222) (lf 74773770665992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1876069) (lf 85764859985931) (lf 1053952271081603116)))) (node (node (node (node (lf 1106053) (lf 1144042956669141036) (lf 1106053) (lf 1106053)) (node (lf 3557187603) (lf 6272631652368769122316) (lf 3557187603) (lf 3557187603)) (lf 66527500755045) (lf 109960223064108)) (node (node (lf 139275) (lf 8634058111277509328950) (lf 139275) (lf 139275)) (node (lf 139650796011678) (lf 101165136740374) (lf 139650796011678) (lf 139650796011678)) (lf 206716307161192) (lf 1117018060974129252)) (node (node (lf 13745439023113) (lf 9371999957110039068772) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490512009) (lf 909834882237677636) (lf 13490512009) (lf 13490512009)) (lf 3211559) (lf 1026937269984591896)) (node (node (lf 35736342732825) (lf 828744803935240200) (lf 35736342732825) (lf 35736342732825)) (lf 12618104422856248573974) (lf 3506547) (lf 1026906483659030556))) (node (node (node (lf 1409359877) (lf 8412616116499787612212) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447573) (lf 828744804740546580) (lf 103916265447573) (lf 103916265447573)) (lf 2089195) (lf 1053941277911760948)) (node (node (lf 5435957257) (lf 125351037157440) (lf 5435957257) (lf 5435957257)) (node (lf 15235342531) (lf 828753601639006240) (lf 15235342531) (lf 15235342531)) (lf 3195139) (lf 1035913683047514136)) (node (node (lf 120407194820755) (lf 1103469879568367636) (lf 120407194820755) (lf 120407194820755)) (lf 1654924) (lf 3522881) (lf 810733698323677212)) (node (node (lf 12013887651) (lf 720650714149552136) (lf 12013887651) (lf 12013887651)) (lf 52232909938767) (lf 3506559) (lf 1026919677798285356))) (node (node (node (lf 13221798021) (lf 8486484157588052852788) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 8191102047635353419796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2023669) (lf 125351036977163)) (node (node (lf 29139004465171) (lf 1035937872303800392) (lf 29139004465171) (lf 29139004465171)) (node (lf 15369674949) (lf 882806693175001126) (lf 15369674949) (lf 15369674949)) (lf 3244301) (lf 819754091852234776)) (node (node (lf 103914654638235) (lf 134702523744288) (lf 103914654638235) (lf 103914654638235)) (lf 1513254010252492816) (lf 3342673) (lf 8486313007608072929308)) (node (node (lf 1368103) (lf 855758702970912776) (lf 1368103) (lf 1368103)) (lf 7181492323) (lf 116557561364504) (lf 5771886636))) (node (node (node (lf 9740205143287027277830) (lf 1026920777310011446) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 104466222563482) (lf 828750302432985110) (lf 104466222563482) (lf 104466222563482)) (lf 8523817079) (lf 1117009264881107028)) (node (node (lf 954862087519248530) (lf 8634103163766457532500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1035937878814244998) (lf 104465953325118) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3522841) (lf 1053942375476805656)) (node (node (lf 6375596059) (lf 134703462613062) (lf 6375596059) (lf 6375596059)) (lf 1744981) (lf 3244383) (lf 1144000075715313692)) (node (node (lf 12416508041) (lf 5903624713299868942348) (lf 12416508041) (lf 12416508041)) (lf 7047258181) (lf 954848891969896476) (lf 981901273039798316)))) (node (node (node (node (lf 1597573) (lf 7822239241346715402292) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 8191102043237306908684) (lf 12148170899) (lf 12148170899)) (lf 1621353597059760200) (lf 128649974349835)) (node (node (lf 647199) (lf 8634112154473037873206) (lf 647199) (lf 647199)) (node (lf 21475368992) (lf 8191246163922941165590) (lf 21475368992) (lf 21475368992)) (lf 16712130745) (lf 1053968763756265483)) (node (node (lf 1261021641035644936) (lf 1103464381204840456) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12175256455500754599946) (lf 999906876395864132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3375413) (lf 1144030862041055256)) (node (node (lf 10805821596) (lf 8191029983444245594120) (lf 10805821596) (lf 10805821596)) (lf 16644735176) (lf 3424633) (lf 9150566931048665137180))) (node (node (node (lf 4630618117) (lf 954862082821095476) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 8191029990041315360788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2089167) (lf 900819990092513334)) (node (node (lf 1812111379) (lf 1035953265466703936) (lf 1812111379) (lf 1812111379)) (node (lf 46734143692867) (lf 882806692772347936) (lf 46734143692867) (lf 46734143692867)) (lf 3318163) (lf 98959536521240)) (node (node (lf 1286173) (lf 1103486372243030036) (lf 1286173) (lf 1286173)) (lf 5436465227) (lf 3227973) (lf 85767678689308)) (node (node (lf 55528894275619) (lf 747672310303211528) (lf 55528894275619) (lf 55528894275619)) (lf 12913148743045081579550) (lf 109960223064075) (lf 1144013269854748716))) (node (node (node (lf 319495) (lf 8634103146174271488052) (lf 319495) (lf 319495)) (node (lf 9076653869361651826838) (lf 891813891221798932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2023651) (lf 981894678989979720)) (node (node (lf 46730922074117) (lf 8412697192288196706376) (lf 46730922074117) (lf 46730922074117)) (node (lf 1630279) (lf 999900283486847014) (lf 1630279) (lf 1630279)) (lf 3211535) (lf 98961818288152)) (node (node (lf 103914654638221) (lf 134702523777060) (lf 103914654638221) (lf 103914654638221)) (lf 184723389874192) (lf 3473749) (lf 7379517370382741323804)) (node (node (lf 10847144907794593103878) (lf 8191237149027105013768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15772459235) (lf 125353386082328) (lf 128649974513708))) (node (node (node (lf 221195) (lf 8486403093894271664182) (lf 221195) (lf 221195)) (node (lf 1548469) (lf 720658410730946582) (lf 1548469) (lf 1548469)) (lf 8523800679) (lf 126452897726550)) (node (node (lf 47830433718291) (lf 9371981933915436531796) (lf 47830433718291) (lf 47830433718291)) (node (lf 44535120453701) (lf 999906881764573252) (lf 44535120453701) (lf 44535120453701)) (lf 3277083) (lf 125351036977176)) (node (node (lf 10805829787) (lf 7305541231908302716936) (lf 10805829787) (lf 10805829787)) (lf 1531270608053633044) (lf 3391845) (lf 8412616103305648078876)) (node (node (lf 101166211170440) (lf 828743704692031500) (lf 101166211170440) (lf 101166211170440)) (lf 13134550210374361710628) (lf 1035913685262712860) (lf 1144030862041055276))))))
set_option maxRecDepth 524288 in
private def p17750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147428c8b7697db11cc2524beb82be12925bbc24516ed0ade15b82b508d52e06040820d17012fa6141823a97cf2dec0ef4be5862e01e25f1c35105f52f8601a830d17bf01cc5d8cbb1011d2f76268854106b92f6e0c0819e97b30f7c20044e380ca138a5ebc0af006a01c25eac3a102512f4e061812497a3064459f4bcf85420ba25e6c43901592f2e0cd8bc9811e13542864bc786a20be25e2c3df08592e6e5cd819a97870d441794bc1845e14842988298802b041c27680148a1714e42854bbf885a0f7c1f681d4977b0aac17d4bbb899601d25c3c47308da09a25c2c4bb0a3d16c629c854e8b5b103415082ea8b570d4c05645a982be0252257c4af052d168601680cb047a07522b5c56b08a9166626580768b2f132c0384595898e13e409245938a6e0a6a158c2b1055e11aa2c8c1770a71163e0388b7d1709097e08c8b8484af095c231825e89cb017c27241e380be078a25ac0610969163605b8bba8b0b0d0c1ae4109841e04222c1c16d170d01d602d807480e3016c038407380b601ca092c07f0249077602f81dc812301f4048409380fa024a093c07f024d04a603f812885d70184175432181060c82174c06105d10bbe03082ee85db018417641e180be07820f2c05f03c9041e02e8106820b0174082431f81060c7a047c07d011d080e04082028b0316842ca457d8b42160a2b4c5a10ad114b62d0852c8a0716b428144b98b3212e2289c5990a2514e62d48592896716a425945378a7214da293c5390a4d142629c850889ef14e427b456b8afa15aa2b0c57d0ac1141e2be85068af7163c2c244bb8b6212ea154c5b10551155e2d885808a5f14bc2bd45418a5e155a29dc52f0a8114462c68510896f16ac25b44558b2e115225dc59108a90aa629d82a8802b12ec00a44b98972005225bc4b7002912ce259801496ef017c5bb4b85818601745c2455182d615425dcc183033d100e2378402847f11cc11f41ef80ce07ba103c089040d0bd603482f482230194088411380ca044a04ac0850129043e032810e821b0194086440788de101a202c46f08090e1e2388386847b11cc11e424188e6090211dc473047504f6043813c85ef01a417b42f980d20be20d7c473035d2d0e1598b429677012c59d455180fe02fc0a0812487d70fac019454f8aa20d6a17dc06905f5146e297854e89f316a427c44bd802a12f428d44e3830202b20efc05f03bd028e27180a2971b150c26341e383c6028a5bbc20b16ed15362d5854c89bb016c05184dd0b52131c03a800509c915160518b8d020d138605184dd09c216a42cc84c70a8a2ee4174432f81160cba5ddc30d06ad04260ba807f02112ee60038074801f09140074109818609140844bb7867e016c152830705d52e3e05184dd0b52131c03a4b8780b604640834b7f899615522c9c4dd0145139627281de8af316b42c98454899f016c26744ef816a01de02d8076899f00e4038400f80b6133c2bc851b03ba003c0028b7e899f016c26784ef171d078e5c381e289bf005405184df096d2ed6032818f021914fe2cc853e8a9714bc2a54b8181462e040924b3981460d7459c84dc97672eb414f4bb18996135a5d7c5570a5e136a5c5c08517152eb62cf853297572ea4373884701b61d625d4cba901b203843c74ba98e36038c35c44bd8af212f25d3c36516e5130e2618560974b11dc24c45718b5a15c22cfc5a10b3d16de2b5857d0b6d156e2d6855a974704541184ba196e208ba5cfc5270a72169c5964b9d8a4e14e42d3849a8a33166428c4b9b8a1e132e2cc84ca821301740518b8d02112e665b884989723011c03c44d58b5613525c5c04f01292e1e5c585188a2b017c5c844bf810a011404a44b58a2a146c25a84bf098e15245c34b9789c2028a5c3cb8700e92e562cc854497270d341e54b91834a077a5c7c071000604125c4cb89014513ae2cc84ea971b13ac5c5c59909c12e2627184ed02092e1e00382ea966702140ad8b3289cf16a427344ff8b1a13fa5bdcb7b0a292e160b98104970716a428a44fb8b5613ea2a1c5a90a852e0627d84df8b56137a285c50b03352dfe082807116fb139c5bdc5a9098d2d060458b4096f312fc28d45898b5a1622272c51b014612fc2724b77834a0772599c04d012906d65998496836706cc0da846a96e70dec2b0849b0987130c2d245af88ee2dcc262c4c50b5d2dd623c841b092d2dce23b84ac96e31674290c5ad0a412dbe2ce849a8983167c260853305311316262859b09352db61b1837a96d70a0c2524b69890a0b8c1c84b6781a208c2250c46d09412d96229823096c711dc24d4b61835a00ca5afc55d06f52d7624184ac8a5316c429445238a460a6c260853296b7084c1184b598206092a2cac59508a92d5e282855d8b42157227ac4c309e915be2d8856e96ab15642b2c5b10ac92d4e06c86cc96a309dc13c8227040d2d3e2d08522969b040c1c94b4b865a0cca200c46f08012d261b18378968f09ec5a2c0890356081a179c06905e501e6031807889db163427641af84fe086c11d41ad835a06bc2354b4380d20d2c1794b41869a0cba59fc35501592cf619f835a9677018c18c80788aeb16a42ba4b398b52154259bc473039e101a0e5c1d3039600ca2bfc5ad0afd2cd62558b338b362cc62d885ae965f11ec24d4b2d88fa126a595c36f06e200ca594c3690749) (ReplayFast.packedGroup 6 0x143c28684eb09f604144e9826d0aa226924bfc06900c6051c4bf8017027e0252533c147179526be200898988ca0e1a267c06900c6133c4ec89e50616279a267c9dd13c20bfc4f7415d962a32540348063099e329c5cd8989136205744c549899736018c533898902ba26ba533c2ff1736018c533815d1365329e58a8c9500d2018c65589cc899f133c652c193192f0ed41e749dd860a2772533c06314ce26325cdc0630042005c239847101f2247258acc97061e0c346528069164505760ae84a480e304645cd807096272c4c1888b14994b0c241838303163a32566568c94993b156c1be4c95992a327465280631319327664a8063060e0c144c84c9580d2018c6568ca714d932360ab819e990f068c0ee4c858ac6149c11a4c5b930e297c1838a6095cf018c62d8c8515ce273a642cc5b060e321a62dc06300d22734581831116092b9e1848b0a834b069427245158416145211bc00f15cd05760108017046e05740794b2188fa2e645ad45db804a005c238846f05b9133e64284cf0bb62c8417f8063193a32b44e54b21990a133c0318021002e24c464689ce8bb7133c642806900c627942ed830b195a2762567c49118b5176e267806300d2279a267cc8500d2019c0328c97061a0c3c18184cf07362c845718a9d079a2b1405a811902da17a42ec847b092e166c598856507220da42ed83c50bd6003c25644cf86060c3415e806900ca008400b8c9516422a741e680f901ea2b1411c813f016a04640b684cf159d325e6428069195e32b464b4caf990a32760108017193a11c46464cad870a3272267cb9b099d32ae4e88301139532a62ce852116b53216642806914da01a40318ca793160c445374c85990a0c1c652c30914e132160318c85131906a60d481a70975328e25d859a9943151c5ca84ed172e002408349dd8602277264fc3dd08051a3e20d841d0d1d3276010801701f203d464dc47316d5003e107800e9933148411a4abf9526046455f4c9795f60c245804c959606324e1818afc9923130c5a44c8f88ee12a2646c4a5046e0a040794c8b854a0c7a644cc7d1399321e0348063139a0c144e84c8580d2018c4c883051315320e1328c6e971b004c0028b8c990301a4032806313420c144cd4c7f80d2018c4db8305136131ae1408c6a94cf01a463f8307061a299a63fc06900c6262c17f898898eb01940318c7498fb0c1c1868afa98f7040c32e4bc184262f0263cc28504c131d64da8c75130e01940318c77822a265a63ac065136a018c4d64c738042005c07a828301f126d64da8119023628da4daca49022e29da31ac63516d617fa4cfc99d022a26324c7c06500c6267c4da8115131d31c624684a098df019c032848f044209725aec28b16ba31b614c85370b7131ae099816298d3262c206899098cf14841184c65947610345204a3d8232046c51e4c638206318653a8a7f081a29e262fc3091545317662a82dc8deb09fc25245f18be21bd262dc06700ca0a4462cc22104c1315e2f185d305c6176262ac06900ce0f7420a4c5389161282628c0e116d9313e2668547060e0ba40038072896b12d40ef4c4d830e04325ddc35717761552625c04500f131266038094988f055404a42bb857611aa622cc0b079d310e0868260986330c462186b501c21e2a621c0d901c61c5a618c6e30eaa036c42146f58b8e175407185cc8be31bd42f880e10bed1bd606d80d90c51113637a84170de5112e225844d186131060c1869e85ab0f7420042c985920b540194c3f93762b5c1818ad897cf2f9c03a4c3d81b62db222ac4550ac20de261dc1cf08052e765ce82309873084c06c8230973f2e7c1184c378116021419b4c358116021c1e283b098670d941bd4b5989122d625aac4890206036c1c98b5506f530c61bd8c2f846230b6293856297e70d145f941b98a42082411a41b7836e06e423544b380be068c259417d841e05f45cb4c2b88fe12aa614c1830159309e0c280ac984b29841868a5c98470d4c17c4c19809201e25f8cbad16592f4e2368c06849f2fc41744247848e11341274b5780a603e2351c17317a51a7e04480ac8d0302f406189f48ceb12dc264454580ba151230ec49308d5044e0c380c9022518061a5861c8bcb2cc425440fb8aba16d207bc0fb003603da0a6c14d0cea1a7c300807f00fa179434080db06c6053c5ab837a829b05341cd86a28d4b100415e83788d3f0a040a686a30d2311b4252461d85660bd20a6c14d0d2210cc30e43a987720ea20a6c46f094a30642ce859b1662140c34f86a508ee01fc03e82810c0205340c983cf076a12a2610c36d070d307e109828b0495307616b840498370f8c0194b5f80fe020c5fe83650ae72d7c2b94c198d3e2d8c3524c15982a08c2077c0ef070d305e1f183e100653056226849a98270db41d6469f886e1a7c218861c982304cc1d74c0f887e02b2606c47b09362eb65d6829a981706740564c0983260f3a603c281094930161b483a89807038c0a74c0187be100a5ffc59f09352ff61b283a697f7017c2a48b9516f22e5c00581de97f302140564bf785560c4c1794bf5865e0ab419d4bf3854a0c245c6c2eb171a01d25f8cb8d00e506b623581ad00660f840ea410582f209140824bc385562f0a5f7c4c700e92dde0ae84a48ad700e403a43eb87da0faa28ec56b0729080e0d2820b0406)) (q (ReplayFast.packedGroup 6 0x325267fc42f1a2d325667b843b01c610bc2188d0110121f2428f83d70426121c25d4c41885e33e468542bb992a310468c82bb19fd31061b9808b027e310468c4c1b880e100c16d8c1a9a3b22bc21987d49a33325467dccfb1a3210cc47b4d19886233ee3fc8cbf885e1ff264accfb0576022c1b98c41809e325215dc281064a04cc15d83af08ca11a45a38277080a0cc4103816500463102027c2d3009e100420382810266119c5a34c95873e32fc1d7846108ca32542504d0d89260972667c3d1037a100a0d6c363199e2d6a027c2d30676100425f8467198201a423782d306761004203846508be013c0d647a18e8610bc68c47438e861e8267dccfb1a1a34746908d1905021a4421988149a4324545e987a09a3b33ec686842f1a39347e07086b09a3b1d0c14086911a1533ee6868cfb19fa1d1e3a384330f41346e0e08ba197422cb268cc4330e8d345e21887da99f7341c6868cfa9a2b33f4687c42f0e8533ee192842f0e8604cc15d83af08d20a0413b82070046310467d81628e8710c43a14cfd850204cc67e4d0d9a0e343467c8d151a2e038c68c8433102e343c3e64d19922e343c44d4d1791821f7e21987de9a2707046894d159a2a10cc68188149a2b340c48a4d1381c608d465b8525057a141c19d808d02a134466178c509a1b341c684842f1a1a038c218880d0f921f6c687cc090a45343621784311a06202a685c4311015342667c8d078f6e1eec219885e9a0b158c27b811c9a07123c13284a08f6f10bc21887b69a032d6c3e44cff8f1e10c439e4ca7842608ba15dc281194d0ae615c82ba99fb0ebc22d84a499f703446684cf981c633462258cd08a470a2c291437386e604ec1d74cf7852233d624884b096cb2d941bf4cd399a621b2679c34f088d164e2c985b899e32e2c2034ba184262e82677c19f079d33b6665849a99d703a40194b7196e21272674c3b90749339e055829681df0b640774bff88ee2ffa672c0710cd1338e03886508ccf01c43334ce1842608ca054c0250151337e5d9849a99bb03845d34cdb89060a2c2554cd9805e007c07c40a981520cba5c2c213170a2d6a66bc2d305a933560c380c90279334e145882699a3126c2ce85210ab632c2667cc2d06f533365d0849c8a47148c5ad46bd81c6038435e4ccb99321672357c0e301c21aba661c3631985332606d8ba696e70d8c5b94cc787ae108a662c2c11691330e0718b7388f62dca654cca916592e7e10980e3173d3306169831a997f0f3c0bf819e997b05fc0564cbb881a06d2313c0710c4d32e603885f4996f32141c0465980e21962651c47b09360d8c1098ca2996b10bc46c4cb3891612c2658cb6506f52e0605b8bba82eb05d45c045a1818a1682627c0b7189d05f602f817c930311ec4c049dd86122772657c0b3011d2d561b18b5487530da41d44be181662f822c2c0b90b090a8e19f82a2962b00f458a4cad83020432626c0c9189912be0c884ae98bb086c62e4cab82660ec2653c133075e11a413d4c8186a22fda63fc4c3165d317e09985da98bb09fc13a4c57971a0782573c4670829299e0b6800f8232003a518cb7d00e526e610d827f04ed12d65c684b493030d8c1ca491b890a11ec240891a92ff0c1c589468f906e233c071877e8c6b068c10781dc8bb70db41d7454f87d200ca0dac477036a12a2151c2a3063d06c60d88206858b010c18583fb0589133e028809482af007c179412582d60492038c15700e201940318c81133901c6038815700ca0c1c62f415780e2133c18183070612055c58e44cf82ae133a0aec36506f1055e2a782fd15ce01c40ae806700c626044bf8117137218d41cd81570bb626ac20686a105ae1a3a2edc06700c626fc20683cd0cfe0e344f6415785fa045c31a839b00d2019c533841507ca0bf42ed81170c6a12941c18063136602a40538025079a067c5188157066e31561d7832e94cf176c053849314ce067c5b5826894cf018c4d946358bb6009400b82dd0c6a315424f839e8c6b019c03189b90c6a10344df46358ce6038406d86349373018c4f7497f92fe0e6c573897f093e0bf40388025002e26e24c0c15d022a2b9c03882fd004a005c4c0849f073626e662e8c569303057408a897f85fa17a41cf807105fa176416b8c57071a0e3c2ef841d092e166c59884a9087617aa262c4c50951153e0ae897f022a02e40b68071060a0c1c573806314ce260419889eb0a9e01040fc89b88a9f01c41528063060e0c1403389c302ba045405c85bb068202f457381f9137212cc2a74a67807a299a4bfc07105fa31fc2ed897e98ff0c1c63f497586062c72275c17b071a041a038c4eb00e225d44bf4b1396260c341878b22992b07e42014a31814e2fac0cf497585fa01a42ed897480e313ac0388069158e0c445624a2f8502058a038c07109d60c44517815d016a00dc64a806900ca2a82038ca2f09d605740328069153a05b405a803700e128be0ae8069002e04fc0a38a31012a28ba518c15d027e13ac188814700d228c400b8094992b05b403846a389f21a8a4bcc16d016a01c24bac975061e25e258ac1470162023a275c06300d20574032899b125e13ac08a897f136113ae275806900c624bc4bfc0a70a1f1294140819e89d7057403180691362279405c84eb125e1292275c06300d201944cd816d017a019c4de897f0336) (ReplayFast.packedGroup 6 0x29ba6aec3a10279356e01a80729ab3063c0884a11810201fc508453b8a76136a6abc04701f135560878bfb803601e2272c34b05660bea175cbfb05d6003400984e49aa7017402f824c9aa30cb41d94d4f878a0eba6a6c0c5021d352e0c6811098cf03846334c7f98fe2d226a4c3f917410fce1b185a307e62e826a3c27f047d32466488b62971f016c5c74c95824e32540394a7d868a0a941744a4f88e2129251fc2851a65263e032898f14fa293c08c8a3e94fb045c08d8a7c8ca7194c145864284ef0a0413b4d4581c62d6a6a1c363072135062bc852b049934fe17282e709bd0e0607183809a7b01a40338ad9071a2b7a5f7c117022a26da542c1cf150912ce01c84b317dd34ee0328063134134e605b80b9024134de1a483c08ceb19d403a4d3580d2018c1c68119131534ce034806700ca124c674cc7708ce098230bc3dd00d2019c30b41b7836e081a650c28319d12da613f8b68989f03146564b8980ba2e222c1c05d1941093e186803b00e5000e08c8c4f060e13b42c180110006093a0dcc1b9101934c620081c9059134be1e483ce9a5b03645ce4d23878a0f3a61dc3dd187502160428cbf81160ce21f0c08701160eca129c25308d50b6e16d8b6e859f0f841678400995f095c0f8840308ce117c12d4c9589f6132263bc493082926d62908c949237015407c45b187c6100a0e9c91b0b61039e0e980e684ab095423549ad936a26b463b898684f7021c044827a969b022c5a64c7986c6234a60fc19104ed2fd601f8cae96d3086c11e4b4d855a00ca59ac0bd020d096612e8259031a0432073c28301cd04ae09581630302033a0e5c483183d04be09783ae81cf072c3fe80e70479225e12e80cd08d52016201846707c20f8c11f80e700651ff610e821f00651eee111822500651d1623b8b34898b11dc262469f86d20ee45b44617891a10522d8c47912110c8e19b8bf506462d02256c0710c2d04ce09983b2847709d411d43f1867e16c21e1c2ab05ed0dce24084ac84eb11c4603412d877204b211dc23b08ba301a11dc23b1a4610bc65f8c9b07860dcc23b84330f76201466e86d08477348c63c8c9b047609d4217869f06ca10cc1f887ba8d3f225c42c42758476348c64d842f108e1ff468d888a847712441488274838f071c11d412d86d22d32052c281025a02922dbc4810b6e12a21e1c28102660f0c011874487870a040998cfd04f60f0c1e3869e9a570a2c2c9c59319b534a62a6855298f30f1467e4897912e346c402454f87ce153a0f4c3e903d112b62b28b3106d20ee41c984ad01fa31e2693c13304ed16de2db83929a4b02e459c4bff97fe16d2666c2cb070d071e0e381cd00652ebe1788414918310c44604915901610c448a43f5975e0d5a1f8c7cd0426168c1fa83f11999205621988149a4710cc5e98815885e20522d1c47d0b4532fe2198cbe86ff30b41bf4d218ab62db248bc21301c208c21b9c42f06e50ca619489168b03084c24485809a33148427942b9869e0ae419745ab80d216aa68bc03106e9099e1338c529a2b07ec18d4d1182c6059402680f8966b2cd424d4d0b819a043a680c7b1086220ea674c0ed03a608fa667c31903fd332e164840091af11fc46b4cb781c2344264ac0e1046907a60f484148c3b11bc1ee861c96df074420340a5814a2dba2e9c0710ba531b623b847d08f2228213cc087011209e2621c227045200ca620c47d08f621ca451c36108a6228a617cc6d09552f061dc8c8e970b10545b8c35305e52dbe0c88b5096cf11bc603490b99b60a2c63648a396ce0e1a40bc36919d109d6140827504ee06c4096813118852036298829e8f9f2dc411a47c3809a0252054c04f0152013c1b683af0272317c67747478b3a14843a387c308661f3461c86d08f87226c61c872a8f5b0b5c20047ab81b2065c291476b88621efa3a2c20704f51bae0e08cec815311c460383cf015202ac67741c987c6072420146a5893606f4665469389821262304c22104f9180e1458bc08bdb03841bd404f809e0f3c1a780a981520cbc5fa801f0b523124623809508ba09ec0ce869e8b47084c2bc8b6e8a4b03846684373922e10cc40b43298862203215dc0db0dd506b66178380809f022c1928373057606b41948525009e022c32c80ac8ac30b8c20d85a28a4b06b467d432982720a4c1d78461096109b621887c2835b0aec67e8cf708760dcc192808b0d26013c1948525035a1e6430187a70ed61e0c171826d192a1eaa136c21308362e146678ccc835b33dc13680e319f2228c0d6890a8a4b33dc21d883b10a218dc413886506c60b8c64a886b16ea2e142ce83d10ab61a92194c60919fa33dc21d83730652022c29284310ac1168e2d1849a8aaf155c2cd45618bda1d1439c873f07ae121c10983630976147c65381bd1835149667b826d08621492136c0e308de1294659826d075e11942018401037a0af465b452581c61eb45ad85250a4e15842d38b6d165a200a3d6c0e319a21f3a304c325011610c467b843b0c121ee43d687b10f6a0f5c1718b85192a1ef25c2c487165a106c2d1c5a30af61042349ccfd0d2634543a346938576341c6208cf7064a022c3498d0119661a4413683af06c2038c21d8433101e1f341e9848717093406071843319a22052349ccf90d26245464accb3052602b2620cc4119661a4413683af06c2))) (q (q (ReplayFast.packedGroup 6 0x2450483111419002650482f500120d0c5058109001e25f2084ca0900120cfc5038109140a0c5c5a14009801206264be8109140a041605583170a1e0bca004c5ad13ee282417a858f13f6097c03f8001001227d40c3818913e6280408c8a310209097e2d689f714120bd412f858f13f605a400784dd1416083c500869100ee13442a085848b5b282417a825f0b1e27ec0b483a502fe060c4be89f5140201fc10784dc85eb02dc2db425f88120424502825f12fa0c5c0848a0501560bd4287c01f00f1097e2048109140a05a4055825f0b5a0bd430082ab140e280c041850e84bf163c4fd820f03b6280434886ab04bd16b62048109140a05a41898a0300762e3c04186508a1f00ec5c74109941204244f9818113ee02e40c389f500fe05a42c789fb00be0634500820f031e282c2d6897d060e143a2d6c58f13f6017c504810913e606044fb80b90682061c4fa807f02d20634500820f172e14642d686b7048635522d6ca09021227cc0c389f500fe05a42c789fb00be06044fb80b9031a2804107818f14160bf4287410994120d042c789fb00be05a408489f701721cdc1c68a0b0322062c50089f50d02083c122807f172e2e245ca8519023225f435b82fd063228342d68a028d6f163c4fd8c190d6d1cde504810913ee0d0405c80030b6d042650483410b1e27ec1d2817f030a060c4be89f51416280405b838d02111ade31a89f88d572df403b4691830606344fb811913e5003e2c789fb02d2063c0c8818513e6003c500465b88522f54197400f801e27da328c4e5140d16de1d2897c84bf060c0c6818913ee097c4f942ed871a0bb212fc25f13e9163e0f989fe8b0302dc5c742fb86a60bea2b9c309081a315a2a2cb7b00e9143e1a18b38897b018c056449f810208345cb44758116358a1f8c039079702dc03a43a583fa27fa0d2c08103490e3e000800b17cd0d960f1871e86070c0c1b2873d01c21cda1b2c0d901b61eca181c6c70d56038c35f42bb957e272a101c5450b06004600882e883cb1adc3c680e10ead078e35e82bb0eb901761b28573074900ae02e843508720ed4287802b17b20e6c34881e301f6080c68183b5095216d40f2870d0e0a1c2c377836307a6160413f86da8407235421987e683cb0ed425485b50ad2079432d8879025a23341e380ac83cb0d8c2db810310fa10cc3e041e3886a10dc46888eb11ba1c442428d0311020d8c0818b5507261e142b382830ab6314441e40fb8902235a015c1a70a1e10e40158c27057a017421a83b5086e0e6c5338b0d0796063c0c881e30e1a1c1438887070e12121407d41e3886e078c46888e111d623741b2815d090a15642b283930206194444041e383ca078c25089ad08ea034425485b30ab6057463c837c83c7079424f81e3095216cc2dc855b0a6e057446988a706c60a7c2db811506f9079646588cd06d216dc081865110f1078e23f848318b221fa07dc4a901f6057202ec20300ba069e025807880bb0e6c21a8bc700ba10dc1f8858f03220c0c0f18309060a2754101818b134e299c4df840d048a2674170838f0716030c03f82bd00c20ed468188a11112083c25485b3137214842ad8825034e0df407284bd03c926764498651891e31622c7c203005610e428780ac86070fc421a8bc700ba0c0c184830513390c0e1f88435178e0174181830713410fc6101802b0872143c0c780ac83c7143c21a8bc700ba080c0158303060e078c5e889d683c710d45e3805d06060c1c0f18245138607cc4e841e3886a2f1c02e8303060e27442878439086a2f1c02e82030056309c1818307136e05b405c834103e62cfc4e1818b1352083c03f810905c6078a181c50f0872080c0158c2713de2b2405a8b0b167e2f440c7818b16222a8c55a8119060607e456880390b1d0c0e12281f315d5080e21a8bc700ba080c4ee8237163a0c0c4f74237860e0bfc4f04203886a2f1c02e81fd04062c2c17f8b0084070c041828afc80bb017428784390406279c589802b046e02b2015c01900561b5c678423780ba2c8c10189e7016e05a40c78191030a2a845878ac702322c140f98236840701740fe8b0480bb017403c81fd00962bec1858b0280bb143c21c8c37184e10d421b865113ca26c418580b913b22c341cd83cb14ce2f440b4818f031626f44e9805d13362694107807f07e2108410189c508520cda1f8c33107e2278a586c50f078e2cfa328c50f087230dc6138311158a2c4c21a839b0ca22b8c533c1f11802340c0f7801d006300c416e46518622340c05a8d59095e2a745338b0c8a1f01c428784370cd619445ae8d030c7d143e1da80a708da143c1e7408585ae02126b7c4651add296e08b8a5a95cf0c24589446388c62b9a6b8c089010e0a443044d6f811602242164d6d8286066a6b5c38505b933c61cd82dc978b0b4c4c4ccf106751bc616b898918391b5e044808b1789035e10b80d704611ab636b86f101c61ab26b4c46d08e20e7a0d3c1a3034e08ba0f0c1a303c12e6623e8b99194d2cd60bc8b34849f02dc127479181520eb23adc6e903821cb2389c79101c21d6a13dc45d094609ea36fc6df0d66038c3894d67892609826b2cae11532091457c4d6386aa309a655c32d1955307e0c58c1e80bb016c02e80611335358625181629abf2bd42068ad4820f030c08344fb89f61542539ca73071a) (ReplayFast.packedGroup 6 0x19045ad81030512037454a8997150e0d0429c46238c4618b412b8b2f050a2eb2435c0250caa0e6433b4865850a193c23e8ba70d1a086c69344c3847a130c63a8c7317d914ce08e8d2109e5130e0538c9b033d12be261849a847b0e64012c6550c22019c032806300e2339401282bd0a6612bc1cf823d1972174c0cb85ab14ee219431f885f848a2fc2261c4c316d912be31385330caa339425780d100e2019c032865d08f62e74109863f04ae2b3c14287450cd514ce32a8ce50a66184211ec0f105060e1c234823c8a67064c038886510be18fa15dc07100d2019c14d85330b3e31dc24d84790cc900963088655004a0aec0c98ce510cb01940338257050a01c4606865c857712bc2e982bb070a0e7a15dc06500c60aea012c655073e174c03880250cc218fc032865d02060b5c54944af80ca018c432402580e218fc32a8ce50c220194031802507de12bc02a885f032621964d685d290bf11f466f44af80e21974038863f00ce2b5c0328a93048a2bcc0348afb071a12bc57f465598de0e740538c53052e1844629806900ce01c431f866b05161954250848d1abe199232ac06700ca3592308c85f0caa10cc308485f99c601a40318cc090b30af41be4851857a0c6a11bc23713de25d459147eb91c610c43f5423792fe08dc4f348498332337a1c0c2d7135d08ce0438cbc84070e040718232801f080c006800e908f01f40418a1290772cac1c3483194b62722413c089167d164603f8590902b1f9c36287c10f62146c39d43e19ade0f82129c7bb04a52016040807d14450d9640a891483c7078c1b2879301b2212a38ac8a7083a22f2370c42f009d0e3e1c7871501c61b823f7c2fd00e91e163c2841d0f491c4e14d85310a6614842cf8c148dd31ba438980db01b22122374c71d0d76038c37447df94a22fbc53f471b8e2e10bc38d47b3918a10bc464420d841e08345694233985a08ca13cc27916a118de0b58636846f0c1411b423b87de08ea3c6c34519150fc618883f08edf02bc6ad41d3892a074a3acc07d14211b9e1418804844b089444b456188f61582096c4810259168600d85a083a711dc0e946b796860cda31cc05316c118de0588d6c820f05cc08342a3868e0a8c694858c89b310a45a243e399122c0a077c2d7059e100423283e3070e03bc67542498a5a09220f6c10309b1015e0f681ba809f015c027863708e218e2027c6e710d6013c373886b00ae219435b883b10622dd42d38537079e064c14d82850962115c31c46e780ae11b431cc0a900a30ccc19b8051189115b61ca812109ee15b231bc057079e211c31b863908761dbc43588510dce10f42718c29188a340c3ac80f7104e036c081883119a628e23b7c6b70ebb12541cf473781520cda35bc39d10d61adc027c86d00ae18dc31c804f10a21cdc42c873d8772131239bc3cf015a0d3c1d883ad08b6323425246b780ae21443738399108e0e7443586370c7210fc62287590d57036c5b94691866e133c19945a98152304a027c0570c6e18e4055804f108e11c41e7869102fe0e0c16c82cb18aa12942d483368d2302ac1e78333188a05fc2ed832f074b0dbc1d28ccc809f015c1bb8691057a013c199469190a23244436405780ae21ac1da86ab0c6e18e434846ab898a21b22f2c2d705a9015e1da885107360e74423883b00ae10ec43685e50ab233145a4885f057a0b522f2c4810bc9015e31b863900ae1a461e48c0e8d030f4c20c841080af0d54223403180ae00c40ea465185ba014419b4609885e1f7a300c8b301c61dda02ac0551ad516de081824c8a37040c28d45ad840a06ea2d5cab7150e04644dd458f885e1fba29dc34106b10b0e01f82c30a76023a176c2ed08ca3542001c341000516160b6819a8b03119c1128223199515ce06c80e10edd152616984068a8b007401680f4847308e45ab41e583ca151406d80e30dc9151638c80d9108914e610785808a37036408e8d1916b504be1e3812e8a2b34c40e48c1705922dba26ec2d9070d136624e811d096b13d42d2444588f611dc481843b08f211ec48043a5805e007c079438f871e1e2406c8840871f036c070875284172a5c5308117139d069610581a4863f0a2c3a242f580660fb410282ed865a10b2139c257189a1822138c0f71359049e0238be4800f0d0c05983a3024e140427f851b09b20c7c003808e84ab086c6a341e185560bca0d8c03b061a0f2a050c05b0a722e5c5c784e1098e1464002807702060772004ca0d04aa028461b8009081a16ac50240a1874a25f4138806500ce01a44f981b113f62814184827303c2192c1228a0113fe07e44fc81a3007201d426385431706077c05084af05da282a0f0c271074a25f40348a050612019c4fd81b1048607844fc81f913fd09ce1d2897d04e201a4502830900ce27ec03281b108c609cc121849304ba07e44fc81e183c200e42a2427384e209cc004843b052d09ce1d2897d00ce27ec0348a0503622804107838f061212d2138cc37074a25f40048a09015a0bd419e8353069e0d545028a0714162edc0418549172a2de45f9803913f207c44fd817d0a2a137450089fd088a09ac1398271168d13761d2897d001205f42b98a0104860a5a202c3df08090e3e1a08a0884bf0e3c26e42558b1e27ea0d8c2f5141106260d8827c821308940668254801f160c17440098312)) (q (ReplayFast.packedGroup 6 0x15945d3866d05ce0edc1cb400586920b9c65d86851a4619ea000c09f0732037c30884790936169c29b859d0ab615fc0ed840f081a002c0008005007200ec1ff821901be1254012807100ca01645cb84e10a3207741218269150a19bc1b1837c8017027c1cc80df0c2211e424d859b0aca01c403a84c7170615d411e8b8f001617042e18b5f03ba0d8c18f83c1072508f606f861108f2126c2d385370433083c14c41db80d201944a68a3b03b331cc25241a981be11e424d85a509ea01c40348065023a048401b81a904aa29e20d4c0df08f2126c2d284f5023a048401b807100ca10345518171816e0d045dd40df813e0e6404f8025004606a411e85e902e219dc06f80d501c218ec131864d090e1714038806900ce019403180590d060d8c08181d91512264c1728a8b016e19d41ec82191a8107660128023013e06a411e85e90cee05c4070863b04c61934341810306c6184406f80d503b6121c038806900ca076453c856d04ab0f3454e8a9f06862e020ecc0250046027c0d4823d0bd219dc0b880e10c76098c32681d90206037c06a85c500e2019402c82e5081a12dc2648d3b07962a8a0edc5c500d2019c032806300b2046c08a8199032a266c4c981d903b634fc341423d873a027a0d4c39d0d4105c604f839d02e20094034806700c6008400b85e90d0606a408c81030c9a098c07c8c69130906a633b81710d060d8c2428193035215642b28c97072506a65b6868282e3027c1ce85e90cee1a0c0b8864d020614ca0b8c171079a009404f839d0d0619dc2f480a700d2019c010801704c603e431d81a909e6047411e8a55071a295a11ec069047a2504603423d881a29ca0d4c55b18a105c604f839d0d0617a4012806900ce008400b81a90c9a098c07c8170835301a4033806518c505c6523823d1495029e04f8171014e0e7430240a782e2171c2fc80230bfe0574053819f004a01a40338065165e166c12a85f10352098c63185f284ab05c42fc8b2f0b3a156c0ae8b6d0bed06a62e38611032a06642fb8363090a16f4012806900ce0194031805901be03542f8811b022a098c4cd89930be60b9c17281a903b6137a0b8c021002e057407a809f073a05c42f485d90baa2cbc2ce855b16da17c412a824b839e177c21985c882e3057404f80a7033e0e74308802300d2019c032819702e219cc33b866d18c21844011867308f21704010801701ea029c0cf802500e201a40338063020603fc32082630c5217c467688491306291c52582e5096505c6308819702ba027c053819f0042005c07a839d004601a4033806501b628cc5238a4b02e21a8411ec40d14a105c606d8611032e0094668885f0d56190c131862c82bb0e6404fc09f014311cc37a409f80e2174c313809f01b217d45b38661086612b204fc02500e2008c332809f04d219a4567866b0cba0374050873d0cbd03761da84c481431844012862700e2008c332809f0cd209a423c849b0b36169c29b80dd0b3a1484118821102ba117c567866b0b4a13d42e988490b7e029c03480670042005c62f819f197203cc4c78197077a0eec15d811d1496291c091828d014105760388acf0cd618442e9806700ca09841b982850cbe0a6c2d78197076a317c2fa40dd804601c4332809f0cd2189c2e985250cb1027e31385d300e2008400b8c83073618fc32c80f90426245c070851f0a5231ec243806900ca3194126402380e201a40338023013e339430b848d0cc210541f280dc825b084c241828b19b616cc2da8d2b0a4214b45d1824a813f019c03480250046118c30880a7013e0e742f486830d4e11041f286a918ee09a432682970516336c2da85b90ad214dc096868b04fe349c14e81970c09027e1ce8023004a10bc033806908c61a5c04f861d187609a2011c02308761a143a282851a66194a011c071004605c421d866a804710ec3088b2f0b362cc42ce855b08f6008c11e82851a66027c0ae831f0952173c1da83b90732191c3208c11187a17ca0aec15d073219e20aec025092a09a4327827f0bd6040c597859b0aca16742ad847b06c630f41c98607076a3044432868d01a2057412a81cf07ee1a6a11ec61102f31304597402388f618443498435004a125401182851a6609a41038c5c82e301c4308831f0e8a28fc31f40e5842632da06ec42f0ccd027e232846100d2019c20a4025804a037404f83990ba9027e04f80dd0b9a0ddc0108017193603d45b4409f81ba009432a8611047a039407182fd00ce01942f485d908f62cbc1b185a70a6e05e41da8257050e027c69e8a86813f01cc26685110b7601a40328171013e0d240cd8a9505120a6a143c0b519bd05c603984cd099614440be829b02e2066a12bc06900ca018c4cb838d139905e659785a70a6e166c2b2847b07220e4c14c85bb00ce01940318059050a05e41448257137634f42e783cd050e2adc56e80b50682142a144c06700ca0a1412282570b9d08f606e865519a217a206ec6550c22029c034806500c6008400b84c301ba0ddc07c89ad033e0f3411e863b0d06038451b8a5f071a298a11ec23d0a4a018c032801700420ddc07c89ad0326019c311423d80ca2cb42ce8521122e18b4081894b180d0376261802505fa1844034806700ca018c010801710d608f431480f90b8226b40c9820b0cda2cbc2ce85a70a4214dc14d828504ae) (q (ReplayFast.packedGroup 6 0xade24981eb056d0dee456841d11890de630481cc86e7231438182eb11750d9e0708361893633b45ce859d07f6114c64e42eb86c6038423d8b2f0b3a156c1758cec85eb2cbc2ce855b07ee2d22175c3fb06f90ba61dc8b31191d0b96249836108ca11a463b826105be03f41ca42b784420adc13b42c98a4a218a15bcc4d04c1091e07e8d66839b23043ed4025835e073413f8473044230dc24981eb04ba16840128247056e31da112c22504b1062621987f2813f08840c7818b03120982002c09f0736001204fc09f0572027c38542b988661b120d2c437078a16a204fc1a5086e027a0d2c2b91152239446a819703490aee23886f485730ae43bf84330e750ae613a80048563033c26e8032853302dc5f9429783020442144c0ab033d0a1e03c81fe84d705c468f423f8a8a08fa133c1970a35001600288cf08661f92000c0011075097e0008826846700041194257800218e2129c00104a503be00080ee84ab00042c04251800211d2125c0011889091e000854e847b00045e642398002305a10dc0011ac50866000851483bb000437341db80022d32073c00101cd07660008c0e838f00043fe41a980021eea0ccc001188506560008c1a82f7000416441798002302a06ac00117a102b60008b3e80cb00040564033800200ca018c0011655001600288a501aa11b437c8c070eda02840bc83b516aa340c4374005832a0354245846d02f20f140028221086e0ae419982b10ca1001606a819502f20ed45e980f7033205ec03283cd000a1c1c41a81971a2500160b8836306f615642b1856f0a12149c002803103521bbc6a286da8353065c5aa8a45038220720bcc001087e05e46594005867602340a88193032e348c00287088333065406a8bd30ef61d443588cb70426340c3af419584ce03520bdc0d517a6099c3478267106e2f4c3bf870b032e23545b68cb70ac6084c284887d02a233dc0468437078a0c8a0bcc293086e2fe439b40d582f6028406a870f0db633e435840d582f602840bc80d50a4a1d44355883482f705e421b823a82f323940bc877f0e161aac46a417991ca1c2c64d8525106d05c607180db0db505761b1848507a611520adca73148104ee1288d4a81f3340c43e40f188661ec206fc8e501ab10cc3f840a78fd6027e219858e80e300b468b4069963e2c641d18ab280cf0b2c16c806280cb1f4c3628815032e1cea031c0011aa204ec17a405980020faa012c001038d008e062810c8043046408a891c802f0d8c22a400586660f3c18e83b516510006011809f014e037c00085e308f2126c2ce857f0bb2005c0ae85d506c600142e680210af208b40128b670bbd00960348063082e21441ff4021800200142e680df0046178c23c849b0b3a148422883d707a608bc2f385df037a3002002c01701a2001200bc001014e005c01085d501e20012010c0010bb2037c01185e308f212ba00bc00101be027c1cc85cd19a21752002c0a70502000410d824b047d000606f80a7013e008c000839900b216742ad80650326045408c8b9b000a19b4619867b16d6008400b80f918d5001600080650232045404f8399000a037c011802500d2018c01080170206019c339864104c603e44c58d35159e32ec33c406781be008c02c859d0ab60004032811516d90196308802301be2ecc02cc49b165e11e433f400580c6019c00080050232027c1cc8115130a31cc5cd84a4800b000400280a7013e0e64038806700b2019406a811702b6291c4aa81d882b7019c1e68ae914ae056c0058a1e81ab019c03189ab079a2702032c001000a029c04f839901be008c038806700c605ec1c6867f0cda11e424d859d0ab6019408b80e1124e2dac316406598660efc2bb8b95179e0ba41b3837c80b301a4033806315c626f455c811714aa056c50e800b806a2e02002c06900ce018c0028341068626f45728119079a2ae2002c06900ce018c4df8ae302320d2455d83cd15d10006034806700ca0004544800506822a2a002c06700ca018c0008993004a01c430880050332008404f8399023628d411c8a81007201d4268854106ba2a2a002c0df000a11e424d85a509ea019c03280630002264c0348a8900e2047401b817115150016033806500c600044c980691512027c011807100b20534002800b14ea16742d283cd0ab613d41cc8a8b151a047433f8673016e0d041c4803701aa2e3433a82a106f10016011806700ca018c000899300d22a2430880df013e00940388021002e06640ca811b146a0e6411c80f90cfe19cc5408263165e11ec1b180390c96166c5d380750a5215942638247072615d41458d368003037c04f8023000200141cc867f0ce62cbc23d83630b3615944c083490725002e011800b01bd0016000800502f2008c30880df0cfe069623d8cde82f3184406f802300e206640ca825f041e05e433f40058002037c04f802300d20194031899b034a0e6433f8673165e11ec1b1859b0aca0e4c1a48004834b037c011812109ee169c005cb2f0cfd00160328063123e01a44cd800100e218440cc819505d606941078995133209ac252400180d201940318001133610344d04001813e18440d48399032a06640c9802501be01a403280210236000400581db0072001451d82391505076e038807509a2150406f807100d20194002835f1539002e23c849b0b36) (ReplayFast.packedGroup 6 0x125c2ce852118721eda10cc219085e1ca210ccc39085e217209bc04f026e2e846548217837a034437841df810a077a020cba1008232a20efc1a301d6010c24b859b1a1e1e0c2b286b90f4e1e6408182e3072a113c2b041dd821e00b410341c9804a1132042c085065d027e147809e800702d400141c7800a239a077c07f108d03b61b78ccc800f05dc0034085810a03ba073c0e701d9068e13a819481a7226c21987cc8083010429482131aa6034a0cac0a1092a09a4021819501ee29945d58431060506562f2819503460734654842f0f4210c45a941a381421edc0cac0a1009e179409bc0430e8e1272069c0d30a52040c5ac824d0346083c0ef8517096e0f6c1b584ba814b04e405283b108d2307a052c1390765010e0218399014a010c09b843f186e08640e4820700ca08a4149813504f904de09b82fb014904de0ca80a504fe30dc21f8065052604dc62e41958f42342467d4137840e06ac0ca40eb88f203aa052c0a508de301c09b417b82f632840e781dc82f7119c10e821f02f61002052c0a50732010a052c0a5038e04dc01280a518da08ec050836704760c7c12a41d1804a227420b88a0826f02940218137178a071e0e384170651071e1428912826f00940218bc503a1029609b8c37087a0194052824a81db0a0c5f4824101da071a0e8c1d106f104de050813683a30c7c0e6c1cd0f9210bc3e641cd886210cc44d4195843a08fa09bc04319ae010c1cc8cfb1a0e04dc5d0819507f21d0a0cac137173e341a09bc0251a121d9c2198738808707442398c07008607340e882c9087e073c59b821708060654167813708ca353a021c043014d03ae23d847d1125010e3ae81d1056e0b5c1c0840701d6010a0e8c2e51a020bd412e847903a10bd617280a684bb0b940e6825c85cb073417a841b05c90cbe16b898885eb0adc0e682f508fa07463ae82d7070203440e842f588360bd215bc41b083a073415b42fb986e10fc12583c900c90bd6012889f08621f2a15bc2b710110b9602784310f71073617281cd014d0bae57389dd13b20c2c4f241cd839a0b962f2875c839b10ec20e802504aa073418f832885a710c43da42cf859a0cbc34842558f9210c444d41d3818a2ed2012c1d30049085e61b806483a7074c61b81d883a31a94203410b839207440194025804a085c61b8219005e095408582fb05a60a5668a8406821708642498c9f087a07ac0fc810b00c909e6055835519dd097647484310fd9010e167846f186e1004232845f0085042e085825c842f00945b38239039230dc34882db05920d3c10b8c01047a07e40858257195d08e624982d507ba07ac1668b84842f30dc0198239059a10020cacc37080e0b340ca4025986e009421f806503a7124414a83c9096100961758217004a0e64172827903a60dca175c21708e2301c10b8025083a105c1cc88ab0f02074c1f5870c842f00941b081d305d6326c1b382f5042d0d9e46288af0dfe20b42628cdd076a33f445e436185d600940e982c90d220c74196836106e60efc4834361918a22bc3ba86ff116e22f406d83b900b90bae012836106ce326c0e9841706e62424399886905d623fa1b9ccdf194a131217acbff05e90d9e0128361082e22c438088b905d6326c4174361804a02840e9841703ca0d8442286eb0ff50d8620b82c90d220cb40f283610eae1b94664885685eb11dc2548ca519bd0b9645f841b11510b266798690856f10c44874285886610bc407427991ce106c4894263857a2d2212bc28f00c9091e1558b70836f2a5c08c89ce81bb1944199404384ae0e1a012c43b01ba010c01283bb165e166c2b2826303d611dc1dd8493086a1d1414282e50442359c626827904fa128c0db40dd8086091c21d837b03d603745b1859b0aca2cc41db847709261d145e082850e2a0b941d683af168631346744247808610ec0f582b705922d8c2d284f508ee1d1414282f506ce091c3bd841d0f2d0d9e383841d0e410bd626283b50e8a0a145b185a509ea166c5988477045610d45e0875d05ea091c1b3841d0b521df21b3c5a90f350bd617a841d0b521c2217ac5a90e490b261c48785072e03640cb8713050a11ec59784b5048d0ade21e8c3702f20adc64b84c4856f10ec02182b704ea0e4215bc49506ee0e7a021c043004a10d46834043808610ec15b8399059211dc17a88af0faa1bec0e0857319d90bd63578cd0859322cc38188bb118a1f8c3bb86010382321461e42b7808610ec1cc83d906e622ca021c43b087a009421a8c3700860a1415b874507790ade142824b076a0e642d7823b042f1cbc16488fa80870adc23b81eb086a2d8c2d284f507b20e6402182170e36091c3c34217842e0d9c1238796842f1c8435980e306c1010e0f582b707b20e645b185a509ea11dc17e843500861c6c123878b085e1e3a021cb630b3615942ce855b08ee07ac204836319860bd41758c6701c217f420f85fb0422085c10a8ced06fa161c6b38043096e03f4150839485eb330c17a86b487b310f461b80dd04950ade21d82b7077b0e641de847b077e0f6438f879307d7065c66f43d98d7a0d821dfc72f11f61aac3d243bd8e46149447843bb906a10744274263907a1074431402584c600921dbc8b7083a22921cbc907083a23721c8c8d1083a23ea1c4c72f083a1c42123c0d91a5a065c08e8211048d))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc0268a1b02860b0a13bc0a101ed06360c6827686df01ac0c9836e870301ac0c98c4d0b55088603581930236294c2d582211a990dee1fa8bf486f30c5c56c41d3956e074c4dd436f8b56046c1b74373954e313454341d38b56046c0e98a5286df008c529436d928612921b5c0a110850d9e246839e8227044c382877901b220ca067c2890466138c06742cf8142219c40888c706d61ea41b382cf06da0a7e0dc81510a0e14d414f436d86d61ea446381970e610d9e408836710220b5c2188bd912310dae4088b6706cf10cc48843619862073c3744349870a246a197c24302060bf419782f507860bdc017810f04390cbe55082971a9a35545638a6f0236279a16ec38305b90b5621986be84d312540128268840714842ad8202852b156c290829481f7229407d87e6840708c422985ec81f703ec21888d881f703ec21b88dc81f7080c07d8c2f051621ec10184a71a06236c01281b505620ed42d3853718120a7a101c20311aa10d465a42038472327c0de82d5057a21ec2378c070ef6179446580a1106a084c10142b189322e9423c88ea832b06540394167833209f20b2c16702ca031c6ab4299814209a20d5c1ab01420752052c281065a0a6465580a508ca0ac2194c33f0b190c0e17f853a8023139c2a1838d069200442754229803608a217dca4d1366045c53d42f58a1e0bda175c75b0da50896230822485cb00b400d81d485bf298452e82ff14bd0b4e24784a084b3124c12c42cf91fa038c3d442c98e920364369429385820a4a112c46508d20892149c2e3090a2d242af857b0d01096612c8d0c83cf2e4c34841d18442079a0e7c04100ce0fbc61b81cf082e10dc21a843904960ed426281d11026346c14942bb833a0aea0e7c49500ce02840e7407796fe01da15dc15f066e022c11e40b181622f2a15bc1d503562efa158c25f08590a661968132851f031468840678142010421b8041086a019c20b82b705620a3c6a4831f10d10a3e020828f05321da2158c067056e105c20e883911d60ac443f42b7882e10cc3ee42b187f2180a14cc435073233e4444428f808210d441241b387a61582033c067086e0102033c06708ee11f4147406783660e640d98067093210cc2ce874b0f7e1f442908c390da9019e0208c3700ce2e942cd8b310aca10cc21a82b105321f02158c2b119b61f643ee869f0fad0ac63e387cb0d3e1f12033c36d00ce2d2a0d9c495086609a407b81b28533336c3e9428f88661f42113c227051d0a56071823507fa2d92149c0a1086e21a2147c3ed0b59015e1f48056850b03b41584223827e0e3a0f3c1e70b5906ce1818a6480af088c02b407180e206ca12cc0c504b10a0e2b38394803b007404a427f947a267a135c1830961098e27c8128846f065c0a5421f846e087c4c8425d80720a62124c483095609242da41ff83de07fa12ac72d08661b4a0eec1dd0e690936219872c8483201c219890c847f20c4548423b874627aa11bc7df02360464520421d843a2682114c02f05b9087e5f789a0843b2a8c1868a9a843326ec56c81df860e2b720eec4310da5065601b8035001105ee1758236826f0f8c09b8c93139d05c66a58d59096104de63e82ff139504862ab849881a72d0405440858d5e15cc37d404181420104042804f01a6222c29286f681a71254042839f0082013c021847d092e16742908ca7037a034c24a8269080e327c2d881ef199d034e020808501a6013c021847d0426125c2ce852104622ea411d88f7122e1caa020c085092a01041cf411382e209ac3a840418226010409b81cc8083010c24a8269022602144b980411042220c67c8c070ec5010608981df010a0104089847b04da0d8c021849d0b4e14dc2cd85650b3a156c0e6829f03260f3c1da8d4307260b7c08a88590529044e089812108621b22090c0a1092a09a40898b2d0b3a1484042804312e6048448b82d2824320fc61c8c070f0d044e042811302422cb42ce855b02f6077421784310d9905ee0bd8bc519f505ee2eb817b0e3504865968195022616742ad812103bb098c59b412188fa040c596859b0aca06541b18393076a26041a485a509ea0bf4021812103b907b6103827c83bb1aac6874195810a044c09b8cfa8243040c1e78193033a07b40908111006e2a8c69c8bba8227086424a8269008625cc585811303ba0f5c10e8c070329087621886ce83bb0d8c2d184310d7d044e59685a509ea166c2b280430d56040c4c08a991a7201841a0810f0226352c0ee80bb155e2be40ba8aec843312541348b2d0b3a1484042804304321b1c36e8ca7086606f42a487168083021424a839f1882010c24b859d0ab6021402088710dda21cc0508c511035073e1348973180d010602080a119ae0872020c04106f204de0e785488083310402184970b3a14842cd8085092a09a4020897307ae04dc10c86fb19461b6210ec49504d2010c10e82190345087637f84330d8508660818a99021e044c6a580cb03ba09f209bcc07026d077e21886c0834b065c14f41a38fae10cc45b40858732021209bc6fd105230e43b8408584ea0212020c14d105e1c0402088b88257043c08880cb025503ae16b8406810b03ac04281cc81d7021415d813719fe077c15d81a301d6010c24b859d0a4204dc2cd8b3104320f5c66d821d0f6e10bc2d187210e5e0da40d28724843b) (ReplayFast.packedGroup 6 0x740088adb0016294c003813f003626ec01b804501ea2a9c1e68adf15ba08640bb83a3016e325200dc013156e00740c0801112ca0444626810d044a2a9c00d8079073a0ecc0098ab700222b6c00383cd15be2b841d180250e4d007656c8013156e2a1c00e838d02090076079800b14a62a1c05e801115b62b64152834500c2004c55b8083007e29f400e84e90a9a13543c68321074210840248adf07462a9c025813f02aa286c01e8093096e0684100820715a5012e0098ab702fe0bf45fd813c8093004c1e68ab6803b2b64543800b14a602f4003801c807f002c52980bd000e151c276801d89d6041c59a8adf154e2b5404380d480273294009805515b200740938ad6803b004c02a8ad90096077c4dd401395be2b7402a8ad9000e002c5298013137600dc05a807309a215040088adb068a0d62009c04b15ae004c0088adb00aa2b641a2800b14a6001c56e80b901ce0d5c4dd855309aa2c546258a1a8027004c008833280270bf40088adb00aa2b641a280610016294c18c8add017230dc0af84fd01aa2b540b7849f15a6097c0c580b28023002c5298013156e004450d8147007d004656e8013156e007456f834300222b6405c804916860d5c18b8077137500760088ad900262adc56e80b9017d00460098ab715ba004456b8145154e01fc0b58195035e023c0a0808b00ca064456a820d0852007410341af8016004c0a28a2e832b0bfc1a080611a4905160a0808b011e062c0324141869a023a059c551154d023e0098c09156d01260088ad705fa0bfc5a18ad88027004456b808b000e2b7400989bb00b602dc12784c709f201140248ad906960acc0328251046605a40c18adf154e2b541a185910cb60832024c00700222b5c00989bb049e13442a080b700220c0c56b40458016294c05d80bd0411004e0598a1b00222b5c0228079062e2b64570808f0026139c04580070092086c54384eb15bd004e150853d002502ce0058a5301662a9c0a2803e824f0c0457040b381ea2a1c1e68adf0016294c05e801115ae001c56e80b315b20d2c11940b385fe0d04275838d09e2152c5e740118016294c00383311436049c56c8add007e02cc0a38145156e2a9c59d89bb0432065426380f5150e0044082c3cd15bd03d60648cac817f0d44045800b14a6019407a818b030a143455384fb156d023e0058a53017a02fc1b9403f820a2b74059800b14a600f401f8ad9062e2d0c56d833f011e136c2a0835a807f2b740058a53007a0d040a08ad705fe00fa0a0c04b020b002c529803d000e26ec08281c4824f0c4c5a1410595ba049c4dd405580aa0aac082831516e1041656e805506262d0c56d89bb016e002c5298037000e2cf42cb855481eb002c5298007031e06140c58a87156e2a9c0a0858480ab2b740058a53000e2b5c07a8169020a26ec12780b7099a144402a834315be0f340c58ab7154e05040cd4055800e2b7402a89ba82c302dc5ee40f595ae2b7400380f51376039c56d808b0696019207ac3170319039e1278b7f0651014e041833f167100d607b80f500a606ba005c0350016039c35b400b80161f0a093c31115c100d6005803501e726ec56c8add04320d0405b835702be1552073c399001609da02ac24f16fe163201acb91073209da005c035143605840054035827e049c56b81b11376074c55b8035154e021c0638add01e60bf410c82ab00aa039c1a4403583a62adc0d889bb006a02bc09f8007179218da0e9c1b1027e054c55381d3189e2a1a0e9c6a3137600d405784d3011d06c60d88127824e02cc56e4127827e074c0938b9115ba2b6417e834106f5074e09f800713762f8456e41c58ede02bc5d840f38172001c07940778172001c03b415f9376001c2cc40f3806a2f7a009c2c503f62b2a003cadd02be03cc55b819f02be001c25f80f3156e060454380071376045c009415f800e03cc55b815f001506365a1833280272ccc529400781e62adc0c6817f038a001c543801315ae26ec08b8a53070a060c4b28b77137203da0e2c01303632cec56b418d80262b5c0038a8701e62adc4b2804b1376045c5298b77033d002e4b284a4800f004c56b8b3b1376001c10c80f3156e286c0c0810d004e0714005400781e62adc6278a531436313455381450302043405d801315ae0c4c5e18b4315be001c56d4049869e138a023c0c5069100fe05983f5011d004e009830b15c1004e50d82bd002632fc4dd80b301e62adc0e28bdd0361004e50d81d3003201240238acb14a62b841fd803f01e62adc0e2818d0a2614fc1628013058d0636059818c841332b454341d395c201e450d81fb1596074c29f82c505420de20e9c03f0166135c1048090838b0d0c10d8ade82eb0cf40324013802603840e240f382ea2a1c08a8a5301e626ec0258ad715ba049c56c82a105fe02e4570834103f62b2c162853f031b15541ac4175989a03cc4dd8aa7031a294c0a080bf03a6009c00d8079062e2b7405c8c0915b201841a0818f01aa097c56a817515a5074e0c98bb5079d012e18c804b03f60a1a0c6c0c501e626ec02380a11aae050e1cc807881e7064c035811b0b56294c06281d315be0884079810f021a313412c80ab154e2ef42728ad715b60e8c1518adc81e7088403581930236294c2d580c5016a2b641c08aa706de063413b8377070a2b5c61f82a10142)) (q (ReplayFast.packedGroup 6 0x932001c6bb01420154071801d0e4e30cc2b18527046a06f460082ea8003041c000859d017e000c000859d020e2cbc32240038002167459681068003044c13a8001020e009c0018b2f0cf9000e088810700ce02a4065843708f61a1a000c0a10002182c01384330c650006083822b02261484088807d010200040de8ca700060b6416b82b70356015c1988025144d000e0898521000206f411a80d101da08bc229807b070e30841b8810b0005000608981110a42000416c84051146002419680038ae201fc04180028013148416c88a30ae201fc0418339009a3084001c12708660e9c30d400182260444000832b05960cca000c1130222020c03e8003001600340008009045a10a450c400180f604440058205000201fc041800f0662290c1168aa4801b01ec088800b040a00cc074809500f604441028033018e10a4077400b84261144088807b001a025c0318759018e01640198c1d0016015a04bc11100f601fc0418081155210b4063805880c7044403d8331080a015c005803301d2025202bc063020d00361098451020e01ec378800d00ae0cc4000800b00c7073c324405781060204566822d14b1003603e8081142e08b4004400b820e0094088822700ae075c005814c8007044c2cd8b310a42044403d823101a21bc40018031015a04440868107039e192466d84370d39000e0898521020e08c4068807b025611c40888495070e000c1028033001a0cc4031800f050a0a642138108801f01ec0888205001e00ca031c07f01062aac007c131099d0036088808300fa00342148a2a801b01ec088820500661484083823101a204ac2388495001a0a14077842b02120a62006c26f149d000e0898521046203441c382d108e2166c0018c07022201f40418081144a0c9c290823101a20e1c03d812b17ee018c510800d00b200cc0f981ba801b020403e875919aa283c4028135001a067c50a400d8a4215c403f8083174600341c68c050bb900360838097001a027404c809b00fa02042c1800f05de106c51340038222041c03d807f010602041988aa9085a2bc462383d107ca016455e814d05ee04c4064847915de12fc54784bb138e0e2c001412b88d2084411880d101da13740cc412780fe020c1d386888227009c0958113025610cc093808300fe15c45fe861b0a06044403e8c03014a17ba095c57100fe020c3388bfd003a1a22089c4330c310446088842f022210cc30f41118222009c34a4111820e010c088858b0b3e1272088c10700820444089814d00fe020c0958449089e1144065859d0a4215c40998c9f037a0e9c117801d014218c2099c07f01061a7400e8689075219f2095c0830102108a089c0830102331a088c02708760534088859d0b12020c0408cc70d2904460838043093904363098433004e195a083c10d0ba202843128113020e04442828b4f1872340c31e4111821a1744050862500fa044c06c807f029d04360868111024f02843054111821a172c0868113020e01fc03e819701b205242828b4f1872340c306410d821a10cc088410d821a044c083807f00fa065c06c8433029214145a78c391a06009c324410d8142044c083810d073618aa090c4330115044e08985ef004e10cc2fe411397a6041e08386208223009c2f0410d821a14145a7855d0222038c658411180aa30f4317410d80fe01f4601814f01b7036c02a41078866009c34c410584fe0bea07cc36101eb24f425240f385921ef2073cb430669034e206840b0a39004e35680130ec203843a640cd879209ac6974035818e054c01a40cb804a126205fc0250939005e04786c9002e1b3c1cd82930d8d005e364808f087610d41cd86d50da21b1c24083d50582005c1098d030d81023e15c808e817b0abc16e40b399ae08e2056c3ed03a1023e013808b9152071c045887d011e02b44728025036902b604580f8815300945d2408f838e007446f83b901f5022e331808f076a022c05383cf0127067411e408b8116071c05083cf106e1a3c0c98522811f2d740e3408b88e2022c603877e8117022c43e88a9038e028441b87ab0e15022e0458d0311c9022e012801d11be071c5d2859b16622f0407d4089843a045c538830d14d5021e6918087030630d40ec4087814210dc1e284b108c21e4203bc0850e9d01ce0dc815080c300740694055804e0b54371405187be1eb2025c11303ca0b8c36f4049936204544cd404585c60cba013c027008a34bc1e78c37015901165b3804505b60252022c049004e0f3c0228c9f066e0d342234049804e0f3c0228b8b003a0c8a013c045079a02845b38026808b012423783df094a1b5c20082db05760b3411e8691030605fc022404987be1b5c1e7840105b60b3411e80d516ce062c34880458852059a01fc0ab030a08cc62a402781521a4200ec027003a0f8417681390479007600e80a101520c94045803e804f0074196802704de0eac25284730151009e00e832d064a0224013803f878e0192013c3af0152116c37a401d80a2116c099869080373534685812a8027036c06c881e8023312c0b2400b88f2048420940078036004c4dd800b00222b6c003831315ba039c56b401b95ba004456d801b15ae004c4dd800701cd006e123800a8027002c00883171676312c19a400b8036004c55b801d001632b401380cd0196033a00dc013156e) (ReplayFast.packedGroup 6 0x6c010878919da2e740de845306fa0b0464f879a80370134022879f003610d4021401b809a01143cf801b01661e6c2198740809b01143ca879f0f3a009c0d9879a803702843a9801b00490116029804d0736015c0cb8789008a0394681876480af014c026839b008a00540728d0310e9013602688b480a701141cd8021014203dc029805711da0034279811d024603f40358265111e084c0d682bd061e022202bc0a1073603dc022802100a6017402d806d00de099402b84f30a62159c08e810301fe040443a88850eca314465b844b06c615642b18451042a142411b812909fa140427f80590a5e0b8415f82a91a860d1c1e0807b051a0a6a02ec39b008a008409184f31a06015e010852116b6156c628888480a70bf4524828900a6261c59d807902ae0b7a029c2fd00d630940f08c5a808b340c050884d10561d4c0cb882302060e6c42082231a0a30f2012c00900ce2252010c0d901c21e2200dc07f0ec90026004824300ce028441682130eea11f469686fe8013090c02084370486019c18f87a5165a1674290800900170284431400998721cba002cd6904f60bf4237846d08e211cc002801b03e607e40fe80250016008407b8009127224ec49b891d007202d408c80750106131c09d8b83127e18d41218d59079d0086002801b03fa0094239805712460114626891f00c60082022c01b03fa07cc02b892700be001449181f9124a009400582fd08de116422b845d08e211cc22d8d611242034466c804502d6247c0408931079e0ed4043841506aa0c4c06a892d00ca098449583fb025e09141078887112a014c02e408788da11cc5f1892f081a09a41674081817224c202bc13f000a006c01281f905fa015c4a98081008a251c0438951011602dc4ac408b818605cc2ca856a810f11cc0314081894624dc0b18117189a251a02bc0050036009425181190236015c0b18c4d1269015e002801b004a046405a81f905fa11cc02289490ad6131c27c805700c7031c0ac83490675015e09f84a308e211cc688894501760492022c4a308e211cc626828e8017128c238847312b624cc045811b129e0db4626800a804b07f417e802512b624cc05a84ef09a215041af897a804b11b40018025170d006e002846d05fa25cc4ab804502d2006c49480b500ae000c2778025099a021c288813f0335015e4948957094611c423980630236061c07a800b818a002a00dc46d08e625cc237845908ae11c40fa81fb000e257c18b896d081a105416780810036072402a872907e61c6200dc46f094611b41678081004a021c00d8319129625ac08183fb113101162368973000a024c04b804503ea001c04782cf00ae0192047c00512e6025c0228043011e12f204bc46d000608f40214093800a11b44b98093008a000c021844300c9024e22c845703ea2ebc25e404592ae128c49480630236008c07a400588b2115c0028973008a0194049840905e225b420a81f103ea0d3c4af892912e209744b74093800a11b40228973047a010c032833d05fa0b3c02b800703e207d44af892912e205841f84057881a0d4c4b6404588ae11740c1818104b60674043400583e6025c04981f3012e116422b8005082a0bc40bc400583e6025c0ce81d908da015c16781f3012e06740fe81f905fa001404e809b0132249c206804500c9026e4ae840d0136258204cc0b707e213442a08098813b259c206897701370d4c223409982ea0d72002c2fd000a24cc01c8065067a2e044bd405783e6025c23682990486064c17e846f001e009405f89690b4e14dc049897b00ae083c14e87450f65025e236829908ae11745ed8bb904c1023e055823c80c7018c4a5408b823207f4499408788de128c236847108e603dc07c408388de11b42388473129e002449a4063925204644ab405792e600140fe8c8712662e0c01c84c7079501161a9892e800b258c0fc89728003001400080570fd900160138435014d0006013808b000a062404580630106011409086151a061f04145821308fe0f4c61586030b6616d42dc81c3037e0fe429085790a5a15f429b841116b603040e5829b054e04541c5816d0001020e3e98057804e0482002c027000901160138083008a020c013808b00ae023a041c02701bd01160e7808a805300a40078d0311f100a604388f311de0da400788f9073a001438b80a1108611b4041888702e2084c0818489087e10ec17c88f5008a00a417180d31511011644380050e2e23d402288ee812b10cc4164083886e122c248804100e3009c1b2402980e207ba00cc02900320752040c801004e10cc482407f9732085c5904015804e3472000c001002901f6000817c80f700040514059800212e202bc05707de00140128059086a0ac42d3853700c6070403e807b07de00143f987e508ee337405287e880fb0164527805700c607041f78005004a10d415885a70a6e0a0403dc7d3034a1cea02cc0a10dc2015c0e0858e80af018c219805708e2129402c859d165e03ea02bc05700c702840784057804a10cc03180a900ae1672031c3ef000a234407087ce80b3326406c82810e75015e4da87e480630b640184051887e30dc0668064809b065c3ca400f886e010424882911ae233d421f809f00c9003607082028017344407b40098dd200941b0400383ba000c5b382548007000c38e86d300a2))) (q (q (ReplayFast.packedGroup 6 0x284028802501ee09c45dc823e807b001c0218035004a014402780a1152a2a440258bb904e1001e02880a1004a010c00981e50012078c01a804f03ea001c01e8047081a2a6201ec025009e2a546258af5145200f45dc8ac1022a051c0b680b0808f07940258063022a164c02b40438142014401280f7009e023a01ac0a100a2009407b804f0012023c019c1e300260a2c042807701b6005200bc01f03d1000e00b8002805700ac001401f891a000a002c003000a0e6c0fe898d14e2009c1ce809300ca2d0c53482ab0ca1006e09f80328023356414b83ce800b000c1ce80050142007c53080510022006c144807f05f2012c581401b80362bf4585806b00ca2c0c4e78c4b01cd006e008801f14c22cec4e780371676273c09f8005079a00d4516833102aa006a01ac0af17622f5a008c051014201fc01a83cf178e2c0c0388281002100d60018051003e298400280a118e2012c1e78bc71605008e6388002803f007c01183850319008e00180a119b231c417b801f96062e440384005803e273c027802316860012011c00300462b0c021801f04160e6c1e680350037020c00d404380462b0c14b82d30005008e02780a1003e273c08d81b714c2011c0628043176a2d0c6268023010602ac0338cd905e5007e001839d00f2069c00f8afd0736014c581807f05ed014e0358b0a80a30e6c001402f800600cc02880a1109600b4446802f002a099c38f40338066013e1ce80028067000c05080f7005a009c019804f0e2e10cc00b404f804e00b401780150f560364443804f18462224031800f14dd013e21a826d111500ce0508015103e01540cb8d2a803307845a182f3003e0ad403c801900d900be0018033005e009c6818886806700bc00a8033009e1eac0138028809f009c38b4033804e0daa018c265000500be21987f4805b340c0014021804206b200ec02d05ca07fa00ccb4305e6006401780988033006400e80310066019404889a680672c5c1d18ab0806301cc037805c803b0074039806f13bd00764f6806516350066044806900ea025a002c071000a2c12005c3c315e601d457b400580e62c0a001c0270142002c004800500a60064029803100060094019804f032e2034281857102a2023419b831d102e0162002c00508660072040c059066d01c604080710002273a040c08113a102660bf8d5c812f2ad459383a31649024e4c68a7100e229b2048c9e9074627b2041c083160d023e532808f14ba0f0c52f800114c1023e0378a60811700840ae408993e208ec4d44087810e2b1456480711365021e043807b000226da043c9b100e62b1a024c07300020122041cb0907462ab2040c07b161501fe1cf836709410006182800080f70c1c0004075861a0002039c311000101c6184800080df0c2c000406b86020002032c30f0001018e171800080bf0e841ba401b8762006a02cc32d003500a601488fa8013014421b800880a710cc002c00500bd013e00280f2800700140014033800a1d22018c0050fc10076002881880330014401400f88320002005c00506c9002603880058016006407580630d22002c0318019001202841d28c37009e0b640d4800f04f201840568429084a076c018800504fa04d4032400f8016018c1cc8001001e0ccc5a1806a801f002c00c800907320b6400e800f03d60a1a00ec00b05b2050a007c00b00c6006400480a1074a0e6461b82d90352000402980590b3615941c280bd001e007400d806f00e602b401980cf00c600741e789ad031e079a039c06301420184348401980e6009c050801880e701cc031869103f207c426c834f04ae09ca039c009001501be39487210d3e1cba027c04f00020cec1998c4b168605ea031c2750015013e1cc800b804e013c02988af001e23ec005831f110d002e029804f0ff202fc012878b0b3a140c457800b00c61c5a027c02500a602846188cd10017028402980250016009c3aa836b00aa2d8c2ce855b187a213a005c00f0142002c3b5804e8017003c029800b07be02844258401057a31fc429400987320022036c3ad0035019e2ed801a80a70094007801d0866006c03380bf00de014c39f806d0e9501be36a806d0d91014e05f806f00a601b43f1406f817e169c29b81a480db0ba42cd406b867612fc09b4063832e0364039405f81422184012872d0f4603644618197053e202a028c48b00a101764d183a313b5016e0bd800080b302fc0044057804e068a029c4330fad00160028252809b00145f54045800a11aa020c4890b6d002601381cf001e00140208c07001101060208001113a2244597859b0aca007400d869f086a2262021c1370001006e00d8025800a301a010c2c10001006e010843300361b2a010c0270e4a006e00d8001073200940218021004a02840138854804b009402180a1008a1d4c0cb804c808b010c00d8433000214941cc87f6804b006c0218001014220ac3b98027004a22f405f859d052a0e6400a40438086006c1ce80008037011400d8043804e090200dc01b088a010c1f580271179010e00d804301b2019c05f859d0b4a140c2908433193213d406b81c300a6065c3ec4053824604740378151029602440b9826309a5010e00d8045014220ac42d819700850136050882b0087111466f4021804e1494479401b808a02843a9879f088a126c2ce855b009a) (ReplayFast.packedGroup 4 0x2d640208393072a02d4173807d09961fbc01c803b06fe3382006c00d0016002401380138e5e242c37f400d80a2002c0138001001a004600a812d00510036000800b0012009c00689070002002c0968057001b121c10983630206018c6338282801701440168027001621dc00088870de600342988025034a1d9a000c051004a03dc02a802d0012013c00d86910022001c5a18001000a064c0f18d2b0025006e3d7802701290066028802f0f25000600c800102090066043827f0092087a003c1fd000d005e18d805a801f001c013801f014200c401282890012014402783cd01ee006400b8b3b045200741f2841503ae003c0408337055a017c0228211000a004c019824903c50016002800180360004039898a8037006c4c8401d800e007c0128051004e013c14483cd003207cc20a819f08ca0f9c01f80dc803701ec5374017800e007c012804f05120f3400c801700b607dc5dc841508c608cc1f281ec801f0134267400b800e00c4050843307de183c0e684350f96013c21c8c2300221f14028802b001e092c07b801302b5001e016804f0046009c00380a11aaa00740874007804600d40278009000e0bd417c8ce700162722003c05101420094021800903c600d40278007007a011c02a804b139a2bd401b8bb9158225e4071801a808f)) (q (ReplayFast.packedGroup 2 0x1ffa001c00d009e002c00080150866000c0288010802b0034027800b0002005400684330d91005607082130041004e0288015025a180c0e086c68023002400a812d004a0062006c051001600240138001001a004c00e801b00210076483812d00ad006e070848704260d8c0818c6709e614ac2b3811f023a) (q (ReplayFast.packedGroup 1 0x1440008c23000e079407b80048007003c21a83cf000e000c00b8691055a0182001cc8103190006000800b0426003402780030116014400480130866) (ReplayFast.packedGroup 0 0x13c05080250006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17750 : (runProg 6 (evenMask 217) (s17750,get4 s17750 0) p17750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h112 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u104 := (R u120 (R u112 (R u102 Z2070 102) 112) 120)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u88 (R u84 Z1221 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s17750 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5280 u86 86) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,Z6892,Z1030,Z1030⟩,(R (R Z2607 u116 116) u118 118),Z4103⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5453,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7202,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u57 Z3030 57),(R Z4603 u107 107)⟩,⟨⟨Z500,(R Z5791 u107 107),Z500,Z500⟩,⟨Z1821,(R (R Z7746 u28 28) u116 116),Z1821,Z1821⟩,Z3449,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z6729 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3784,Z4997⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5318 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6972 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2719,(R Z4247 u86 86)⟩,⟨⟨(R u7 Z316 7),Z5502,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1663 1),(R Z7276 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3119 u116 116) u128 128),Z4702⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5966,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1894 u38 38),(R Z7824 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3564,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z811,(R Z6762 u116 116),Z811,Z811⟩,Z2295,Z3861,Z5043⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5374,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1340,(R Z7051 u116 116),Z1340,Z1340⟩,(R u119 Z2862 119),Z4330⟩,⟨⟨(R u1 Z396 1),(R Z5639 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1726,(R Z7446 u28 28),Z1726,Z1726⟩,Z3333,(R (R Z4769 u76 76) u86 86)⟩,⟨⟨Z653,Z6142,Z653,Z653⟩,(R u7 Z1984 7),Z3641,(R Z4929 u86 86)⟩,⟨⟨Z882,Z6815,Z882,Z882⟩,(R Z2425 u48 48),Z3935,(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5406,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1393,(R (R Z7132 u28 28) u104 104),Z1393,Z1393⟩,(R u121 Z2956 121),Z4490⟩,⟨⟨Z456,Z5686,Z456,Z456⟩,⟨Z1767,(R (R Z7595 u28 28) u116 116),Z1767,Z1767⟩,Z3385,(R Z4791 u76 76)⟩,⟨⟨Z695,Z6374,Z695,Z695⟩,Z2083,Z3713,Z4956⟩,⟨⟨(R Z941 u20 20),(R Z6861 u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u121 Z2541 121),(R Z4027 u76 76),(R (R Z5245 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5298 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u54 Z1095 54),(R Z6896 u104 104),(R u54 Z1095 54),(R u54 Z1095 54)⟩,Z2613,(R Z4190 u86 86)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5468,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1559,Z7220,Z1559,Z1559⟩,(R u57 Z3034 57),Z4627⟩,⟨⟨Z519,(R Z5810 u107 107),Z519,Z519⟩,⟨Z1828,(R (R Z7760 u28 28) u104 104),Z1828,Z1828⟩,Z3458,(R Z4841 u76 76)⟩,⟨⟨(R u71 Z745 71),Z6740,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2200,Z3803,Z5013⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5343 u96 96) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6994 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u119 Z2761 119),Z4274⟩,⟨⟨(R u71 Z329 71),(R Z5592 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1680,Z7337,Z1680,Z1680⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),Z4730⟩,⟨⟨(R Z625 u29 29),(R Z5990 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u102 Z1902 102),Z3572,(R Z4889 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z6777 u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2321 u61 61),Z3866,Z5049⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1363 u28 28),(R Z7072 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2939 57),Z4347⟩,⟨⟨(R u65 Z424 65),(R Z5649 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1741,(R (R Z7481 u104 104) u116 116),Z1741,Z1741⟩,Z3352,(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨(R Z673 u30 30),Z6178,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u7 Z1995 7),Z3649,(R Z4935 u86 86)⟩,⟨⟨(R u84 Z894 84),(R Z6839 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u112 Z2437 112),(R (R Z3982 u76 76) u86 86),(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5411,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z7147 u104 104),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u121 Z2963 121),Z4506⟩,⟨⟨Z473,Z5698,Z473,Z473⟩,⟨Z1787,(R Z7624 u104 104),Z1787,Z1787⟩,Z3424,(R Z4797 u76 76)⟩,⟨⟨Z705,(R Z6442 u116 116),Z705,Z705⟩,(R u57 Z2095 57),Z3719,Z4961⟩,⟨⟨(R u84 Z947 84),(R Z6869 u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2548 121),(R Z4042 u76 76),(R Z5250 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5305 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,Z6920,Z1235,Z1235⟩,(R Z2634 u55 55),(R (R Z4202 u86 86) u96 96)⟩,⟨⟨(R Z270 u38 38),(R Z5475 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1592 93),(R Z7248 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u121 Z3057 121),Z4675⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5855,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1837,(R (R Z7789 u104 104) u116 116),Z1837,Z1837⟩,Z3472,(R Z4848 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z6746 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2210 u44 44),Z3833,Z5019⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5348 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7020 u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u62 (R u54 Z2781 54) 62),Z4283⟩,⟨⟨(R u7 Z336 7),(R Z5612 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),(R Z7372 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3260 u125 125) u128 128),(R Z4739 u76 76)⟩,⟨⟨(R u93 Z631 93),(R Z6010 u104 104),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u102 Z1957 102),Z3615,(R Z4896 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6786,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2345 u110 110) u125 125),Z3881,(R Z5196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5386 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1373,(R Z7080 u116 116),Z1373,Z1373⟩,(R u57 Z2946 57),(R Z4422 u96 96)⟩,⟨⟨Z440,Z5671,Z440,Z440⟩,⟨(R u102 Z1749 102),(R (R Z7559 u104 104) u116 116),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z3359,(R (R Z4780 u76 76) u86 86)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6234,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u71 Z2021 71),Z3689,Z4940⟩,⟨⟨(R u84 Z906 84),(R (R Z6846 u28 28) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2507,(R (R Z3999 u76 76) u96 96),(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5433 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1484 93),(R (R Z7165 u104 104) u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u126 (R u121 Z2997 121) 126),Z4567⟩,⟨⟨Z485,(R Z5760 u107 107),Z485,Z485⟩,⟨Z1797,(R Z7673 u104 104),Z1797,Z1797⟩,Z3430,(R Z4803 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z6550 u28 28) u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2119 121),Z3735,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6881 u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u54 Z2561 54),Z4058,(R Z5256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5312 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1250 57),Z6953,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2669,(R Z4215 u86 86)⟩,⟨⟨(R u7 Z308 7),Z5494,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4687⟩,⟨⟨Z551,Z5864,Z551,Z551⟩,⟨(R u108 Z1859 108),(R Z7806 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3501,(R Z4863 u76 76)⟩,⟨⟨Z775,Z6755,Z775,Z775⟩,(R u112 (R u108 Z2279 108) 112),Z3854,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5358,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,Z7044,Z1328,Z1328⟩,(R u120 (R u119 Z2854 119) 120),Z4300⟩,⟨⟨(R u7 Z343 7),(R (R Z5620 u96 96) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1703 65),Z7416,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3321,(R Z4747 u76 76)⟩,⟨⟨(R u93 Z641 93),Z6114,(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3620,(R Z4922 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z6804 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2413,Z3886,(R Z5203 u86 86)⟩⟩,⟨⟨⟨Z88,Z5393,Z88,Z88⟩,⟨Z1389,Z7112,Z1389,Z1389⟩,(R u121 Z2951 121),Z4474⟩,⟨⟨Z452,(R Z5676 u107 107),Z452,Z452⟩,⟨(R u102 Z1756 102),(R Z7590 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3376,(R (R Z4786 u76 76) u96 96)⟩,⟨⟨Z683,(R Z6330 u104 104),Z683,Z683⟩,(R (R Z2053 u38 38) u56 56),Z3707,Z4948⟩,⟨⟨Z932,Z6856,Z932,Z932⟩,(R u57 Z2522 57),(R (R Z4014 u76 76) u107 107),(R (R Z5239 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5444,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z7195,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u57 Z3020 57),Z4586⟩,⟨⟨(R Z490 u76 76),Z5777,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1816 u107 107),(R (R Z7739 u28 28) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3441,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z6646 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3756,Z4992⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z6887,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,(R u54 Z2573 54),(R Z4086 u107 107),(R Z5271 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5283 u86 86) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1049 u29 29),Z6893,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R (R Z2608 u116 116) u118 118),Z4106⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5464 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1545 126),Z7208,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z3031 57),(R Z4614 u107 107)⟩,⟨⟨Z503,(R Z5795 u107 107),Z503,Z503⟩,⟨Z1822,(R (R Z7749 u28 28) u104 104),Z1822,Z1822⟩,Z3452,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u71 Z739 71),Z6733,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u108 Z2164 108),Z3787,Z4998⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),Z6975,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2745 u55 55) u61 61),Z4254⟩,⟨⟨(R u7 Z317 7),Z5504,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1666 1),(R (R Z7285 u104 104) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3206 126),Z4703⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5970,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u102 Z1898 102),(R (R Z7825 u104 104) u116 116),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3566,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),Z6771,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2310,Z3862,Z5045⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z7062,Z1341,Z1341⟩,(R u119 Z2863 119),(R Z4334 u107 107)⟩,⟨⟨(R u1 Z398 1),(R Z5641 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1734 u38 38),(R (R Z7448 u28 28) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3337,(R (R (R Z4771 u76 76) u86 86) u96 96)⟩,⟨⟨Z654,(R Z6162 u116 116),Z654,Z654⟩,(R u7 Z1986 7),Z3642,(R Z4931 u86 86)⟩,⟨⟨Z884,(R Z6816 u116 116),Z884,Z884⟩,(R u112 Z2429 112),(R Z3939 u107 107),(R Z5212 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5407,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1422 84),(R Z7134 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2957 121),Z4492⟩,⟨⟨Z459,Z5694,Z459,Z459⟩,⟨Z1773,(R Z7613 u104 104),Z1773,Z1773⟩,Z3386,(R Z4793 u76 76)⟩,⟨⟨(R Z701 u110 110),(R Z6394 u116 116),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u57 Z2086 57),Z3715,(R Z4957 u107 107)⟩,⟨⟨(R Z942 u20 20),Z6863,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 Z2542 121),(R Z4030 u76 76),(R (R Z5246 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5301 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),Z6898,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2617,(R Z4191 u86 86)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5469,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1560,(R Z7222 u104 104),Z1560,Z1560⟩,(R u121 Z3045 121),Z4642⟩,⟨⟨Z531,(R Z5812 u107 107),Z531,Z531⟩,⟨Z1830,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1830,Z1830⟩,Z3469,(R Z4843 u76 76)⟩,⟨⟨(R u71 Z746 71),Z6741,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2204,Z3805,Z5015⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5344 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,(R Z6995 u28 28),Z1288,Z1288⟩,Z2764,Z4275⟩,⟨⟨(R u71 Z331 71),(R Z5593 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1689 65),(R Z7356 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R Z4734 u76 76) u86 86)⟩,⟨⟨Z626,Z5994,Z626,Z626⟩,(R u102 Z1903 102),Z3574,(R Z4890 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6780,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2336,Z3868,Z5052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5381,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),Z7075,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2940 57),Z4350⟩,⟨⟨(R u65 Z427 65),(R Z5663 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u102 Z1743 102),(R Z7491 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z3353,(R (R Z4776 u76 76) u86 86)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6194 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u71 Z2016 71),Z3651,(R Z4936 u86 86)⟩,⟨⟨Z899,(R Z6840 u28 28),Z899,Z899⟩,(R Z2453 u107 107),(R (R Z3983 u76 76) u86 86),(R Z5217 u86 86)⟩⟩,⟨⟨⟨Z141,Z5413,Z141,Z141⟩,⟨(R u93 Z1475 93),(R Z7150 u116 116),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R (R u121 Z2964 121) u125 125),Z4510⟩,⟨⟨Z476,Z5701,Z476,Z476⟩,⟨Z1788,(R (R Z7625 u104 104) u116 116),Z1788,Z1788⟩,Z3425,(R Z4798 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6538 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2097 57),Z3722,Z4962⟩,⟨⟨(R u84 Z952 84),(R Z6872 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2550 121),(R Z4046 u76 76),(R Z5252 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5306 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),Z6926,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2635 u55 55),(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R Z272 u38 38),(R Z5476 u107 107),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u93 Z1595 93),(R Z7249 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u121 Z3059 121),Z4678⟩,⟨⟨(R Z545 u107 107),Z5856,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u108 Z1846 108),(R Z7798 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3491,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z758,Z6751,Z758,Z758⟩,(R Z2212 u44 44),Z3835,Z5020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5353,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7038,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u62 (R u54 Z2790 54) 62),Z4291⟩,⟨⟨(R u7 Z338 7),(R Z5616 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1698 65),(R Z7375 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3317,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u93 Z635 93),(R Z6022 u116 116),(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3616,(R Z4897 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z6788 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2346 u110 110) u125 125),Z3882,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5389 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1374,(R Z7097 u28 28),Z1374,Z1374⟩,(R u57 Z2947 57),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨Z443,(R Z5672 u107 107),Z443,Z443⟩,⟨(R u102 Z1750 102),(R Z7568 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z3372,(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z679,Z6294,Z679,Z679⟩,(R u119 (R u71 Z2022 71) 119),Z3690,Z4944⟩,⟨⟨Z910,Z6849,Z910,Z910⟩,(R u57 Z2509 57),(R Z4002 u76 76),(R (R Z5235 u86 86) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z5434 u96 96) u107 107),Z163,Z163⟩,⟨(R u93 Z1487 93),(R Z7170 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 (R u121 Z2998 121) 126),Z4570⟩,⟨⟨(R Z487 u76 76),Z5762,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1813 u107 107),(R Z7733 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3433,(R Z4807 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z6562 u28 28) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2128 121),Z3737,(R Z4983 u96 96)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6884,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,Z2564,Z4062,(R Z5257 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5314 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6961 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2674,(R Z4223 u86 86)⟩,⟨⟨(R u7 Z309 7),Z5495,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7270 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4690⟩,⟨⟨Z557,Z5868,Z557,Z557⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7809 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3505,(R Z4864 u76 76)⟩,⟨⟨(R Z780 u48 48),Z6757,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u112 (R u108 Z2280 108) 112),Z3858,Z5030⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5359,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1336,Z7046,Z1336,Z1336⟩,(R u120 (R u119 Z2856 119) 120),Z4306⟩,⟨⟨Z387,(R (R Z5624 u96 96) u107 107),Z387,Z387⟩,⟨(R u65 Z1704 65),(R Z7418 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3323,(R Z4749 u76 76)⟩,⟨⟨(R u93 Z644 93),Z6118,(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3621,(R Z4925 u86 86)⟩,⟨⟨Z859,(R Z6808 u28 28),Z859,Z859⟩,Z2418,(R Z3895 u76 76),(R Z5204 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5395,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,(R Z7128 u28 28),Z1390,Z1390⟩,(R u121 Z2952 121),Z4476⟩,⟨⟨Z453,(R Z5678 u107 107),Z453,Z453⟩,⟨(R u102 Z1757 102),(R Z7591 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3380,(R Z4787 u76 76)⟩,⟨⟨Z689,(R Z6342 u116 116),Z689,Z689⟩,(R (R (R Z2054 u38 38) u48 48) u56 56),Z3708,Z4950⟩,⟨⟨Z935,Z6857,Z935,Z935⟩,(R u57 Z2524 57),(R Z4018 u76 76),(R (R Z5241 u86 86) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5445 u107 107),Z194,Z194⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7197 u104 104),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u57 Z3021 57),(R Z4590 u107 107)⟩,⟨⟨(R Z492 u76 76),Z5778,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1817 u107 107),(R Z7741 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3443,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z6682 u104 104) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3757,(R Z4993 u107 107)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z6888,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,Z2576,Z4097,(R Z5272 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5288 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1067 93),Z6894,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2611 u118 118),Z4114⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5465,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1553,(R Z7213 u116 116),Z1553,Z1553⟩,(R u57 Z3032 57),(R Z4618 u107 107)⟩,⟨⟨Z514,(R Z5802 u107 107),Z514,Z514⟩,⟨Z1824,(R (R Z7752 u28 28) u116 116),Z1824,Z1824⟩,Z3454,(R Z4839 u76 76)⟩,⟨⟨(R u71 Z740 71),Z6735,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u108 Z2177 108),Z3789,Z5001⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),Z6976,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u119 Z2757 119),(R Z4263 u96 96)⟩,⟨⟨(R u71 Z324 71),(R (R Z5589 u96 96) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1672 1),Z7314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z4707⟩,⟨⟨(R Z620 u29 29),Z5974,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u102 Z1899 102),(R (R Z7835 u104 104) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3569,(R Z4877 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6772,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2316 u46 46) u61 61),Z3863,Z5046⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5377,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z7068,Z1358,Z1358⟩,(R u119 Z2865 119),(R Z4335 u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5642 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1735 u38 38),(R Z7469 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3341,(R (R Z4772 u76 76) u86 86)⟩,⟨⟨Z657,Z6170,Z657,Z657⟩,(R u7 Z1990 7),Z3645,(R Z4932 u86 86)⟩,⟨⟨(R Z888 u20 20),Z6822,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u112 Z2430 112),Z3967,(R (R Z5213 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1429 84),(R (R Z7135 u28 28) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2961 121),Z4494⟩,⟨⟨Z460,Z5696,Z460,Z460⟩,⟨Z1779,Z7615,Z1779,Z1779⟩,Z3388,(R Z4794 u76 76)⟩,⟨⟨(R Z702 u110 110),(R Z6410 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u57 Z2089 57),Z3716,Z4958⟩,⟨⟨Z943,(R Z6864 u104 104),Z943,Z943⟩,(R u121 Z2544 121),(R Z4031 u76 76),(R Z5248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5302 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),(R Z6899 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2623,(R Z4195 u86 86)⟩,⟨⟨Z247,Z5472,Z247,Z247⟩,⟨Z1562,Z7224,Z1562,Z1562⟩,(R u121 Z3046 121),Z4646⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5826,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1831,(R Z7777 u104 104),Z1831,Z1831⟩,Z3470,(R Z4844 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z6743 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2207,Z3823,Z5016⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5346 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1296,(R (R Z6996 u28 28) u104 104),Z1296,Z1296⟩,(R (R Z2770 u118 118) u125 125),(R Z4278 u107 107)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z5597 u96 96),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R u65 Z1692 65),(R (R Z7357 u28 28) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3234 u61 61) u64 64),(R Z4736 u76 76)⟩,⟨⟨(R u93 Z628 93),Z5998,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u102 Z1905 102),Z3575,(R Z4892 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6783 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2342 u110 110) u125 125),Z3875,(R Z5193 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5382 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R Z7077 u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2941 57),Z4362⟩,⟨⟨(R u65 Z428 65),Z5664,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1744 102),Z7506,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3355,(R (R Z4778 u76 76) u86 86)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6206,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u71 Z2018 71),Z3663,Z4937⟩,⟨⟨(R u84 Z904 84),(R Z6841 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u112 (R u108 Z2487 108) 112),(R Z3986 u76 76),(R Z5218 u86 86)⟩⟩,⟨⟨⟨Z156,Z5414,Z156,Z156⟩,⟨(R u93 Z1476 93),(R Z7153 u104 104),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4554 u107 107)⟩,⟨⟨Z483,(R Z5753 u107 107),Z483,Z483⟩,⟨Z1790,(R (R Z7650 u28 28) u116 116),Z1790,Z1790⟩,Z3427,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6542 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2115 121),Z3724,(R Z4979 u96 96)⟩,⟨⟨Z958,(R Z6875 u104 104),Z958,Z958⟩,(R u121 Z2551 121),(R Z4054 u86 86),(R Z5253 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5308 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1244 57),Z6934,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2663 u116 116),(R Z4205 u86 86)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5482,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1598,(R Z7250 u28 28),Z1598,Z1598⟩,Z3071,Z4679⟩,⟨⟨Z547,Z5858,Z547,Z547⟩,⟨Z1848,(R Z7801 u116 116),Z1848,Z1848⟩,Z3498,(R Z4860 u76 76)⟩,⟨⟨Z764,Z6752,Z764,Z764⟩,(R Z2213 u44 44),Z3837,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5354 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7040,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u120 (R u119 Z2852 119) 120),Z4294⟩,⟨⟨(R u7 Z339 7),(R (R Z5617 u96 96) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),(R (R Z7390 u104 104) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3318,(R Z4745 u76 76)⟩,⟨⟨(R u93 Z637 93),Z6102,(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3618,(R Z4899 u76 76)⟩,⟨⟨(R u65 Z853 65),Z6790,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2401,Z3883,(R (R Z5199 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5391,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1377,Z7100,Z1377,Z1377⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4446 u96 96)⟩,⟨⟨Z444,(R Z5674 u107 107),Z444,Z444⟩,⟨Z1754,(R Z7588 u28 28),Z1754,Z1754⟩,Z3373,(R (R Z4783 u76 76) u86 86)⟩,⟨⟨Z680,Z6298,Z680,Z680⟩,(R u119 (R u71 Z2023 71) 119),Z3691,Z4946⟩,⟨⟨(R Z915 u86 86),(R Z6851 u104 104),(R Z915 u86 86),(R Z915 u86 86)⟩,(R u57 Z2512 57),(R Z4010 u76 76),(R (R Z5237 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5435 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u93 Z1495 93) u125 125),Z7189,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z3018,Z4571⟩,⟨⟨(R Z488 u76 76),Z5774,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1814,(R Z7734 u28 28),Z1814,Z1814⟩,Z3437,(R Z4808 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6602,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2131 u107 107),Z3750,(R Z4985 u96 96)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6885,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u54 Z2567 54),Z4074,(R (R Z5268 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5315,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1270 121),Z6964,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2680,(R Z4235 u86 86)⟩,⟨⟨(R u7 Z310 7),Z5498,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z7273 u104 104),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4691⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5958,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1871,(R (R Z7810 u104 104) u116 116),Z1871,Z1871⟩,Z3521,(R Z4866 u76 76)⟩,⟨⟨(R u112 Z788 112),(R Z6759 u104 104),(R u112 Z788 112),(R u112 Z788 112)⟩,(R u112 (R u108 Z2285 108) 112),Z3859,Z5031⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5362,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1337,(R Z7048 u104 104),Z1337,Z1337⟩,(R u120 (R u119 Z2857 119) 120),(R Z4319 u96 96)⟩,⟨⟨(R u1 Z389 1),(R Z5626 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,Z7428,Z1712,Z1712⟩,Z3325,(R Z4750 u76 76)⟩,⟨⟨Z647,(R Z6130 u28 28),Z647,Z647⟩,Z1977,Z3632,(R Z4927 u86 86)⟩,⟨⟨Z864,Z6811,Z864,Z864⟩,Z2420,Z3899,(R Z5206 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,(R Z7129 u28 28),Z1391,Z1391⟩,(R u121 Z2953 121),(R Z4478 u107 107)⟩,⟨⟨Z454,(R Z5679 u107 107),Z454,Z454⟩,⟨Z1762,(R (R Z7592 u28 28) u104 104),Z1762,Z1762⟩,Z3382,(R Z4789 u76 76)⟩,⟨⟨Z690,Z6350,Z690,Z690⟩,(R (R Z2055 u48 48) u56 56),Z3710,Z4951⟩,⟨⟨(R Z938 u20 20),(R Z6858 u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2535 121),(R Z4019 u76 76),(R (R Z5242 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5448,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7199,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u57 Z3022 57),(R Z4599 u107 107)⟩,⟨⟨Z493,Z5781,Z493,Z493⟩,⟨Z1818,(R (R Z7743 u28 28) u104 104),Z1818,Z1818⟩,Z3445,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6713,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2160 u44 44) u58 58),Z3763,Z4994⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6889,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u54 Z2579 54),Z4099,(R Z5273 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5290 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1072 u86 86) u87 87),Z6895,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R (R Z2612 u116 116) u118 118),Z4118⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5467,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1558,(R Z7217 u28 28),Z1558,Z1558⟩,(R u57 Z3033 57),(R Z4619 u107 107)⟩,⟨⟨Z515,(R Z5806 u107 107),Z515,Z515⟩,⟨Z1825,(R (R Z7754 u28 28) u104 104),Z1825,Z1825⟩,Z3456,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z6738 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2187 u110 110),Z3794,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5323,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6980 u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u119 Z2758 119),Z4266⟩,⟨⟨(R u71 Z327 71),(R Z5590 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1674 1),(R Z7322 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3211,Z4714⟩,⟨⟨Z621,Z5978,Z621,Z621⟩,⟨(R u102 Z1900 102),(R (R Z7846 u104 104) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3570,(R Z4881 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z6774 u104 104),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2320 u46 46) u61 61),Z3864,Z5047⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1362 u28 28),Z7069,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u119 (R Z2877 u87 87) 119),Z4338⟩,⟨⟨(R u65 Z418 65),(R Z5645 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1738 u38 38),(R Z7472 u116 116),(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z3351,(R (R Z4774 u76 76) u86 86)⟩,⟨⟨Z663,Z6174,Z663,Z663⟩,(R u7 Z1992 7),Z3647,(R Z4933 u86 86)⟩,⟨⟨(R u84 Z892 84),Z6823,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u112 Z2431 112),(R Z3974 u76 76),(R Z5214 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5410,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1435 84),Z7145,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2962 121),Z4498⟩,⟨⟨Z472,Z5697,Z472,Z472⟩,⟨Z1782,(R Z7616 u116 116),Z1782,Z1782⟩,Z3422,(R Z4795 u76 76)⟩,⟨⟨(R Z704 u110 110),(R Z6430 u104 104),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u57 Z2091 57),Z3718,Z4960⟩,⟨⟨(R u84 Z945 84),(R Z6867 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 Z2547 121),(R Z4034 u76 76),(R (R Z5249 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5303 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z6905,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2629,(R Z4196 u86 86)⟩,⟨⟨(R Z269 u38 38),(R Z5473 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1591 93),Z7232,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z3048 121),Z4674⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5853,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1834,(R Z7780 u116 116),Z1834,Z1834⟩,Z3471,(R Z4847 u76 76)⟩,⟨⟨(R u71 Z749 71),Z6745,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2209,Z3830,Z5017⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5347 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7017 u104 104),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4279 u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5611 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),(R (R Z7360 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z3257 119),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z629,Z6002,Z629,Z629⟩,Z1923,Z3613,(R Z4893 u76 76)⟩,⟨⟨(R u65 Z847 65),Z6785,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2344 u110 110) u125 125),Z3880,(R (R Z5195 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5384 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1366 u28 28),Z7079,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u57 Z2945 57),Z4366⟩,⟨⟨Z436,Z5666,Z436,Z436⟩,⟨Z1746,(R Z7547 u104 104),Z1746,Z1746⟩,Z3357,(R (R Z4779 u76 76) u86 86)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6226 u116 116),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u119 (R u71 Z2019 71) 119),Z3670,(R Z4939 u96 96)⟩,⟨⟨(R u84 Z905 84),(R (R Z6843 u28 28) u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z3990 u76 76),(R Z5220 u86 86)⟩⟩,⟨⟨⟨Z159,(R Z5431 u96 96),Z159,Z159⟩,⟨(R u93 Z1481 93),(R Z7156 u116 116),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u126 (R u121 Z2996 121) 126),Z4566⟩,⟨⟨Z484,(R Z5755 u107 107),Z484,Z484⟩,⟨Z1791,Z7667,Z1791,Z1791⟩,Z3428,(R Z4801 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z6546 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2117 121),Z3733,(R Z4981 u96 96)⟩,⟨⟨(R Z969 u87 87),(R (R Z6876 u104 104) u116 116),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2560,(R Z4055 u86 86),(R Z5254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5309 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1245 57),Z6947,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2668,(R Z4206 u86 86)⟩,⟨⟨(R u7 Z302 7),Z5484,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z7252 u28 28) u104 104),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4686⟩,⟨⟨Z548,Z5859,Z548,Z548⟩,⟨(R u108 Z1853 108),(R Z7803 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3500,(R Z4862 u76 76)⟩,⟨⟨Z770,(R Z6754 u28 28),Z770,Z770⟩,(R Z2214 u44 44),Z3840,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1326,(R Z7043 u28 28),Z1326,Z1326⟩,(R u120 (R u119 Z2853 119) 120),Z4298⟩,⟨⟨(R u7 Z341 7),(R (R Z5619 u96 96) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1701 65),(R Z7413 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3319,(R Z4746 u76 76)⟩,⟨⟨Z638,Z6110,Z638,Z638⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3619,(R Z4921 u86 86)⟩,⟨⟨(R u65 Z854 65),(R Z6791 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2412,Z3885,(R Z5202 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5392,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,Z7104,Z1388,Z1388⟩,(R u121 Z2949 121),(R Z4447 u96 96)⟩,⟨⟨Z446,(R Z5675 u107 107),Z446,Z446⟩,⟨(R u102 Z1755 102),(R Z7589 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3375,(R Z4784 u76 76)⟩,⟨⟨Z681,(R Z6310 u28 28),Z681,Z681⟩,(R (R Z2052 u38 38) u48 48),Z3696,Z4947⟩,⟨⟨Z917,(R Z6854 u116 116),Z917,Z917⟩,(R u57 Z2518 57),(R Z4012 u76 76),(R (R (R Z5238 u86 86) u96 96) u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5437 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7192 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z3019 57),Z4582⟩,⟨⟨(R Z489 u76 76),Z5775,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1815 u107 107),(R (R Z7736 u28 28) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3439,(R Z4809 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z6634 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2136,Z3753,(R Z4990 u96 96)⟩,⟨⟨(R u84 Z1004 84),Z6886,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u54 Z2572 54),Z4082,(R Z5269 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1271 121),Z6968,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2689 u20 20) u56 56),(R Z4239 u86 86)⟩,⟨⟨(R u7 Z315 7),Z5499,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7275,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u108 Z3107 108),Z4695⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5962,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1893 u38 38),(R Z7815 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3563,(R Z4867 u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u96 96),Z6761,(R (R (R Z805 u72 72) u76 76) u96 96),(R (R (R Z805 u72 72) u76 76) u96 96)⟩,(R u108 (R (R Z2292 u76 76) u107 107) 108),Z3860,Z5034⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5373 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1339,Z7050,Z1339,Z1339⟩,(R u120 (R u119 Z2859 119) 120),Z4322⟩,⟨⟨(R u1 Z392 1),(R Z5638 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1714,(R Z7445 u28 28),Z1714,Z1714⟩,Z3326,(R (R Z4768 u76 76) u86 86)⟩,⟨⟨Z652,Z6134,Z652,Z652⟩,(R u7 Z1981 7),Z3635,(R (R Z4928 u86 86) u107 107)⟩,⟨⟨Z873,(R Z6813 u104 104),Z873,Z873⟩,(R Z2423 u48 48),Z3927,(R Z5207 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5404,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1392,(R Z7130 u28 28),Z1392,Z1392⟩,(R u121 Z2955 121),Z4482⟩,⟨⟨Z455,Z5681,Z455,Z455⟩,⟨Z1765,(R Z7594 u28 28),Z1765,Z1765⟩,Z3384,(R (R Z4790 u76 76) u107 107)⟩,⟨⟨Z692,(R Z6362 u28 28),Z692,Z692⟩,(R (R (R Z2056 u38 38) u48 48) u56 56),Z3712,Z4954⟩,⟨⟨(R Z940 u20 20),Z6860,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2538 121),(R Z4026 u76 76),(R (R Z5243 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5449,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7200 u116 116),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u57 Z3029 57),(R Z4602 u107 107)⟩,⟨⟨Z497,Z5782,Z497,Z497⟩,⟨Z1819,(R Z7745 u28 28),Z1819,Z1819⟩,Z3446,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u71 Z733 71),Z6724,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2161 u46 46) u58 58),Z3776,Z4996⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6891 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2584 u58 58),Z4102,(R Z5276 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17750 ok17750)
