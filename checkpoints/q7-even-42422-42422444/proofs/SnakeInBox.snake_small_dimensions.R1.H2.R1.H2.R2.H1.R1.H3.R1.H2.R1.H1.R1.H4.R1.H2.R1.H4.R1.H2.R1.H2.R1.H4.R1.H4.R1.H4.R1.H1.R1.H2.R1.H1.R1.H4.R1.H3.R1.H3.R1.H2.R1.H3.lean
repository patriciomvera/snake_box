import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s35886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 8855247889082935050268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516157) (lf 1026932873280389196) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 7969786161343779700768) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 1053928084040663068) (lf 112711552966797) (lf 112711552966797)) (node (lf 6715398561535624495238) (lf 8633895973994342301736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 855780694075883568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 7674728344649111994430) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801155093) (lf 100063611633675) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 981879284820557868) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 5903624713299868942348) (lf 6510223437) (lf 6510223437)) (lf 958557)) (node (node (lf 7969714099905612644488) (lf 6715425574329711493144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148048020) (lf 1053941276905127988) (lf 12148048020) (lf 12148048020)) (node (lf 8120901717) (lf 7305631310497920057364) (lf 8120901717) (lf 8120901717)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 8264866511433774596240) (lf 8412634117704157593628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5704884293) (lf 1008922872817385556) (lf 5704884293) (lf 5704884293)) (node (lf 123709622460577) (lf 7969930276531855818784) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302673) (lf 92368305848360) (lf 1302673) (lf 1302673)) (node (lf 3288670245) (lf 8486466136592473571368) (lf 3288670245) (lf 3288670245)) (node (lf 8634058124478226456714) (lf 7969660047360073564168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211023) (lf 8191246189211708604484) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087250813074) (lf 112159515148364) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898653840) (lf 5903651734897633214476) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260675)) (node (node (lf 120407060603027) (lf 8265060162915189489688) (lf 120407060603027) (lf 120407060603027)) (node (lf 991287) (lf 8634031089679745056822) (lf 991287) (lf 991287)) (node (lf 52233044189267) (lf 8191048005539336503318) (lf 52233044189267) (lf 52233044189267)) (lf 3440955))) (node (node (node (lf 1237127) (lf 702645113813434392) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1008892086491807772) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 8486511200076538052698) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369535652) (lf 7305766428382346068006) (lf 15369535652) (lf 15369535652))) (node (node (lf 3288473613) (lf 918833289358835764) (lf 3288473613) (lf 3288473613)) (node (lf 32438747504683) (lf 7527082324569524437036) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 7969714090555602108424) (lf 114912724082829) (lf 114912724082829)) (lf 1080995317913600174)) (node (node (lf 118209782210711) (lf 123153356161031) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703085) (lf 8633995059783214399540) (lf 7583703085) (lf 7583703085)) (node (lf 118761551593620) (lf 7969732107153134878732) (lf 118761551593620) (lf 118761551593620)) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 8634085116382599184408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455803985946) (lf 1080963974181027894) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122060489179290) (lf 8781505945485701529622) (lf 122060489179290) (lf 122060489179290)) (lf 3342673))) (node (node (node (lf 1155211) (lf 83572212826136) (lf 1155211) (lf 1155211)) (node (lf 1026915284316102818) (lf 7896017203845363302440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973270537) (lf 8855473108646722584676) (lf 5973270537) (lf 5973270537)) (node (lf 8121098343) (lf 8781541985277836836906) (lf 8121098343) (lf 8121098343))) (node (node (lf 14027071633) (lf 98964099989511) (lf 14027071633) (lf 14027071633)) (node (lf 8633859947400709554314) (lf 7822257251347178405932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 1677893641) (lf 128652189565034) (lf 1677893641) (lf 1677893641)) (node (lf 1080961228892078224) (lf 8486484157588052852788) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122060287959238) (lf 7674755338759085572108) (lf 122060287959238) (lf 122060287959238)) (lf 3391773)) (node (node (lf 2080595991) (lf 6641602571436743295004) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 1053944575440011322) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 6494019610548032061466) (lf 6376087639) (lf 6376087639)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 6509830173) (lf 7822239228152575868956) (lf 6509830173) (lf 6509830173)) (node (lf 499745) (lf 8043744303011894837332) (lf 499745) (lf 499745)) (node (lf 53332287299617) (lf 7674701306558673305632) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707914) (lf 810740300963545128) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8486322024707295297670) (lf 8264979106917989695528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 5460866824533992112136) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 7969885257028256448574) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 86321931657363) (lf 1008908580441292858) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 1035922480349102124) (lf 95119165653132) (lf 95119165653132)) (node (lf 7584096337) (lf 6493920523659648335884) (lf 7584096337) (lf 7584096337)) (lf 7986864223)) (node (node (lf 972865490711117960) (lf 8412526029114077249560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 8264979114614571089974) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 8191075026037589147668) (lf 66526963769369) (lf 66526963769369)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 1008894837687255184) (lf 8412670146501176623132) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042086981) (lf 8634112170965712289876) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7010528450110397169700) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 981879286095626284) (lf 1433739) (lf 1433739)) (node (lf 335881) (lf 981877085797302312) (lf 335881) (lf 335881)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 8191327254005001420868) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650343447) (lf 1053958870097805396) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 8043618184630142189620) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (lf 3482023)) (node (node (lf 120409073868947) (lf 7896161310237346398232) (lf 120409073868947) (lf 120409073868947)) (node (lf 991285) (lf 963870383869182006) (lf 991285) (lf 991285)) (node (lf 52232909905995) (lf 8191093041535610290198) (lf 52232909905995) (lf 52232909905995)) (lf 3350935))) (node (node (node (lf 2751668233) (lf 774702708119928856) (lf 2751668233) (lf 2751668233)) (node (lf 55528894275589) (lf 8634112140179386712092) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 8855464095949909688410) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927719) (lf 7010555475006696325162) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957257) (lf 981883683873701940) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 8264952087519248678956) (lf 58827831861283) (lf 58827831861283)) (node (lf 936861435992506508) (lf 6272640657369000624136) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584211025)) (node (node (lf 7896026205551489900678) (lf 1053967666459263076) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 8412670159695316156468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 7453250294686092181516) (lf 52232775721031) (lf 52232775721031)) (lf 3326223)) (node (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8265096210403906191418) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 7969876227838769135638) (lf 6241869853) (lf 6241869853)) (lf 3473749))) (node (node (node (lf 1155085) (lf 810733704162213916) (lf 1155085) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 8486313014205142695976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 1080989262948466788) (lf 5436383241) (lf 5436383241)) (node (lf 8121098341) (lf 7305766433879904206896) (lf 8121098341) (lf 8121098341))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 837764096744439852) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7969876220142187741192) (lf 14027448523) (lf 14027448523)) (lf 991349)) (node (node (lf 5972893705) (lf 6715317487938654404632) (lf 5972893705) (lf 5972893705)) (node (lf 1482899) (lf 8412724202890844700724) (lf 1482899) (lf 1482899)) (node (lf 122060220711062) (lf 7674521155976508391444) (lf 122060220711062) (lf 122060220711062)) (lf 3178785)) (node (node (lf 6375596055) (lf 8633850931400998748188) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 8412670172889455689804) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195727) (lf 7231979445490303877146) (lf 123710025195727) (lf 123710025195727)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 8633895967397272535068) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033730115) (lf 963886876543598676) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 7674728328156437577760) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 253963) (lf 837761898996252712) (lf 253963) (lf 253963)) (node (lf 22542605918217) (lf 8486421100596199784488) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 7231754255613330292744) (lf 129206375243971) (lf 129206375243971)) (node (lf 15973834922) (lf 8781560010671462629438) (lf 15973834922) (lf 15973834922))) (node (node (lf 117108525670547) (lf 1080966174479351866) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 7527091336166825705524) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 7453151215494289850380) (lf 132506252353741) (lf 132506252353741)) (lf 210014640521278)) (node (node (lf 50031738740763) (lf 6863008534118911098904) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282290327) (lf 7822338321638029361206) (lf 12282290327) (lf 12282290327)) (node (lf 123709622509721) (lf 7231979442191768993812) (lf 123709622509721) (lf 123709622509721)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 8412679153700431380508) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 981902374564741206) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459491) (lf 7969786163542802956324) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695879) (lf 1080958477897957420) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 8855464068462118993960) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 5903651732698609958920) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 8781623065464292442182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546408279848181766) (lf 117656804851798) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226791) (lf 8633913994989921583156) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 6493974566855176880140) (lf 51132995510293) (lf 51132995510293)) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 8043744270026546003992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991257) (lf 8634085132875273601078) (lf 991257) (lf 991257)) (node (lf 12765570287955625000986) (lf 7010555464011580047382) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227975))) (node (node (node (lf 83572548509830) (lf 837753102903230488) (lf 83572548509830) (lf 83572548509830)) (node (lf 125905424130211) (lf 6641602578033813061672) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436399685) (lf 1080983765390327898) (lf 5436399685) (lf 5436399685)) (node (lf 15973802182) (lf 8781442906086034505770) (lf 15973802182) (lf 15973802182))) (node (node (lf 9731940489) (lf 1026919680147488820) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 810742498980167724) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968211596) (lf 7010528434717234380808) (lf 114362968211596) (lf 114362968211596)) (lf 1657386792661942320)) (node (node (lf 1677910037) (lf 125352379449355) (lf 1677910037) (lf 1677910037)) (node (lf 97318390276241) (lf 954862085102796852) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 7674638245168773726220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 87971467575436) (lf 1053925883742339096) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094124085) (lf 963872582892437562) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 6493974574551758274586) (lf 6241820749) (lf 6241820749)) (lf 3424599))) (node (node (node (lf 42334217805837) (lf 954848891969896476) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 6863008542915004121128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 729169) (lf 720652914045222924) (lf 729169) (lf 729169)) (node (lf 8120999977) (lf 8781505959779352690736) (lf 8120999977) (lf 8120999977))) (node (node (lf 1220755) (lf 981884783653765174) (lf 1220755) (lf 1220755)) (node (lf 26941055082509) (lf 918828890037256236) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 7969885227341442498568) (lf 13893198023) (lf 13893198023)) (lf 991351)) (node (node (lf 88520954929289) (lf 8855139800492854706200) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532067) (lf 8486529193584326639668) (lf 1532067) (lf 1532067)) (node (lf 66526426882133) (lf 7010456383720266088468) (lf 66526426882133) (lf 66526426882133)) (lf 3309861)) (node (node (lf 12819112095) (lf 7527082315773431414812) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 8043744298613848326220) (lf 4228341815) (lf 4228341815)) (node (lf 122610245099727) (lf 8781505947684724785178) (lf 122610245099727) (lf 122610245099727)) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 8855274910680699322396) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624729795) (lf 981901275053113428) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 7969885240535582031904) (lf 15101321425) (lf 15101321425))) (node (node (lf 647215) (lf 1053934681110429736) (lf 647215) (lf 647215)) (node (lf 2751782921) (lf 8265096200508301541416) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 5682263782215928414216) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8781623061066245931070) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 1008918476045942860) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 8264961099116549947444) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 8781316788803793485836) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3162371)) (node (node (lf 87421711769747) (lf 819738703118647320) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421721) (lf 7896161326730020814902) (lf 3691421721) (lf 3691421721)) (node (lf 119311374647448) (lf 8191291198819703324692) (lf 119311374647448) (lf 119311374647448)) (lf 3522869))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1351843) (lf 8634058096983858167836) (lf 1351843) (lf 1351843)) (node (lf 125358554316997) (lf 1026938370838528086) (lf 125358554316997) (lf 125358554316997)) (node (lf 13134604253569890156580) (lf 7305676356389798494246) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7600842271574581133446) (lf 819754097288069172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 92919873962120) (lf 1053934679835361320) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249052440094493458444) (lf 7010483398720960593928) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 131407411994799)) (node (node (lf 100615985504407) (lf 1053962168901124186) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 7453205258689818394636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244301)) (node (node (lf 18143888236557) (lf 8265123213309972791320) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 8855464076158700388406) (lf 33539064422427) (lf 33539064422427)) (node (lf 14899962058) (lf 7305766419586253045782) (lf 14899962058) (lf 14899962058)) (lf 3244363))) (node (node (node (lf 106507) (lf 1008889888743620632) (lf 106507) (lf 106507)) (node (lf 125905692598437) (lf 774711502937882664) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352519) (lf 1035951067651424352) (lf 5973352519) (lf 5973352519)) (node (lf 130857387475110) (lf 7969849217236121141290) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10805715081) (lf 1053941277911760948) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 8043600165833586163756) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 16174948529)) (node (node (lf 1677910025) (lf 126451891093515) (lf 1677910025) (lf 1677910025)) (node (lf 797232803100295312) (lf 8634040095779488186420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881991) (lf 7674701295563557027852) (lf 122610110881991) (lf 122610110881991)) (lf 3244315)) (node (node (lf 2214846491) (lf 7822176177757792567324) (lf 2214846491) (lf 2214846491)) (node (lf 499757) (lf 8634103149472806371386) (lf 499757) (lf 499757)) (node (lf 53332690034775) (lf 7453205266386399789082) (lf 53332690034775) (lf 53332690034775)) (lf 3440987))) (node (node (node (lf 81000834017453136398098442) (lf 1026906486007955484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005338443943) (lf 8043600163634562908200) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 999876090942701580) (lf 1663051) (lf 1663051)) (node (lf 925737) (lf 7969930285327948841008) (lf 925737) (lf 925737))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 11068316686594672459788) (lf 8486457131592242069548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 119307817394325) (lf 756688308335345688) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074901) (lf 8634112153373526245428) (lf 4094074901) (lf 4094074901)) (node (lf 5973401625) (lf 7969687075554907602964) (lf 5973401625) (lf 5973401625)) (lf 3260711)) (node (node (lf 14966579355) (lf 8264952078723155656732) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192414) (lf 981896877006602316) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926708973726) (lf 8191327230915257237530) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 810733702887145500) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 1035940072535146572) (lf 516145) (lf 516145)) (node (lf 53332690018385) (lf 8191147090228696973344) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 774704907479523466) (lf 85770967646236) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8486285992611741450374) (lf 8855256902879259574312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 972881980969123902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 7969876249829001691198) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 29139004465157) (lf 100064887242806) (lf 29139004465157) (lf 29139004465157)) (node (lf 792728653582860428) (lf 1008900882584829996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 6051198665889813790732) (lf 7583965261) (lf 7583965261)) (lf 958525)) (node (node (lf 972865490711134356) (lf 6862999526919656341528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499191) (lf 1080962874669400116) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 7453205263087864905748) (lf 5973385241) (lf 5973385241)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505688) (lf 8486421093999130017820) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6778626117) (lf 8486529211176512684116) (lf 6778626117) (lf 6778626117)) (node (lf 15101272225) (lf 8191327234213792120864) (lf 15101272225) (lf 15101272225))) (node (node (lf 1433745) (lf 810742500255236140) (lf 1433745) (lf 1433745)) (node (lf 2751766537) (lf 963862687287787560) (lf 2751766537) (lf 2751766537)) (node (lf 8634058123378647646346) (lf 5903633718300100444168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 7969930296323065118788) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087519248530) (lf 1008922873824018516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 819754096281436212) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 6272586616372495335436) (lf 5839167571) (lf 5839167571)) (lf 3293443)) (node (node (lf 120409073885339) (lf 8412634115505134338072) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623129) (lf 954863184614424630) (lf 8120623129) (lf 8120623129)) (node (lf 52233044189259) (lf 7010483406417541988374) (lf 52233044189259) (lf 52233044189259)) (lf 3473723))) (node (node (node (lf 1368199) (lf 702645114081869848) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 8486529180390187106332) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 8634085152666482901082) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369535652) (lf 8191210143922015158310) (lf 15369535652) (lf 15369535652))) (node (node (lf 5435957261) (lf 954862086109429812) (lf 5435957261) (lf 5435957261)) (node (lf 32438613270563) (lf 7822230229749414133804) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 8191075019440519381000) (lf 112713566560397) (lf 112713566560397)) (lf 1080995317645164718)) (node (node (lf 6715326495144419672198) (lf 123154362990688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672337) (lf 918833288083767348) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295793812) (lf 6494019602851450667020) (lf 14295793812) (lf 14295793812)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 8855446045267516456984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1414163272302936090) (lf 918836586618650682) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510321755) (lf 7305793441184017317910) (lf 6510321755) (lf 6510321755)) (lf 3375445))) (node (node (node (lf 1269899) (lf 756690508633669660) (lf 1269899) (lf 1269899)) (node (lf 1026919682362613922) (lf 8043591156435308150824) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 581641) (lf 1035953266674679908) (lf 581641) (lf 581641)) (node (lf 925799) (lf 8191264189316566958122) (lf 925799) (lf 925799))) (node (node (lf 14027202705) (lf 98965107179572) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695816810634) (lf 8264979109117012951084) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (lf 974931)) (node (node (lf 5972893717) (lf 131950456012912) (lf 5972893717) (lf 5972893717)) (node (lf 1499317) (lf 8634058110177997701172) (lf 1499317) (lf 1499317)) (node (lf 122060287959190) (lf 8191327223218675843084) (lf 122060287959190) (lf 122060287959190)) (lf 3440925)) (node (node (lf 4228112411) (lf 6715389547731715719196) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1080966173204283450) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 7010528444612839030810) (lf 6376087631) (lf 6376087631)) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 2214797329) (lf 8043600157037493141532) (lf 2214797329) (lf 2214797329)) (node (lf 401441) (lf 8265105231896812109908) (lf 401441) (lf 401441)) (node (lf 12986944728738600517712) (lf 7969849211738563002400) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 253969) (lf 810740301231980584) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 837761897721184296) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164155175485482) (lf 8191246185913173721150) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516071190675) (lf 1026922978950807610) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 1053936878858616876) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298487312) (lf 7010429357724455305228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7449862207)) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8412553067204515938358) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 7305676346494193844244) (lf 8120901657) (lf 8120901657)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 8486457122796149047324) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1035944470581657684) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 7305676355290286866468) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 1695883) (lf 1695883)) (node (lf 97318121824421) (lf 8486511172588747358248) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 7674521149379438624776) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 7969930297422576746566) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 1080980468130512980) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 8264979113515059462196) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 7453178237092054122508) (lf 48933972369477) (lf 48933972369477)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 8043735262827291246616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606761) (lf 8265123229802647207990) (lf 8120606761) (lf 8120606761)) (node (lf 52232909840411) (lf 6494019608349008805910) (lf 52232909840411) (lf 52232909840411)) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 810731504870522904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 1035913684256079900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 1026940569861783642) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 7305703380186586021930) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288604689) (lf 981883684142137396) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 8412526040109193527340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 6494001586253917896712) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584210993)) (node (node (lf 7896026205551422750854) (lf 1080989264223535204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526761) (lf 8486457135990288580660) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 7969759128750899150860) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 88521223348365) (lf 1026904285978066968) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550758555) (lf 8412670162993851039802) (lf 12550758555) (lf 12550758555)) (node (lf 6510321749) (lf 7674737329858134196246) (lf 6510321749) (lf 6510321749)) (lf 3490133))) (node (node (node (lf 24740957921293) (lf 819740903416971292) (lf 24740957921293) (lf 24740957921293)) (node (lf 88859811084653856798556166) (lf 8633886966795087544360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 729157) (lf 1053968764695822438) (lf 729157) (lf 729157)) (node (lf 925797) (lf 7453340386469849055280) (lf 925797) (lf 925797))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8191237149027105013768) (lf 14027448519) (lf 14027448519)) (lf 958565)) (node (node (lf 88520954929301) (lf 7822122132363240767512) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532087) (lf 8486511179185817124916) (lf 1532087) (lf 1532087)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 6375858207) (lf 774704905868115996) (lf 6375858207) (lf 6375858207)) (node (lf 516155) (lf 8486457149184428113996) (lf 516155) (lf 516155)) (node (lf 123710025195679) (lf 7453340374375221149722) (lf 123710025195679) (lf 123710025195679)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 123705863954589) (lf 819740902141902876) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 8265123246295321624660) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 7969876233336327274528) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385035) (lf 918826692289069096) (lf 385035) (lf 385035)) (node (lf 2751782949) (lf 918826691014000680) (lf 2751782949) (lf 2751782949)) (node (lf 129207314784459) (lf 7453115184498247565320) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 7969930293024530235454) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283283) (lf 102263642062906) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 7822239241346715402292) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (lf 210014103650366)) (node (node (lf 85231410240267290920763402) (lf 8412535036313332006936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 8043699250522946633782) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493337) (lf 8191210134026410508308) (lf 123709622493337) (lf 123709622493337)) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 6644129827) (lf 8634040082585348653084) (lf 6644129827) (lf 6644129827)) (node (lf 116561924366530) (lf 8634085150467459645526) (lf 116561924366530) (lf 116561924366530)) (node (lf 1876069) (lf 7231979450987862016036) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 94567060668460) (lf 1433759) (lf 1433759)) (node (lf 792726454291169416) (lf 1026913082071089192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 51132458639373) (lf 6051225685288554807304) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058063) (lf 7969930299621600002122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 117657073287254) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 837768494790950964) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 7010483400919983849484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 8265105198911463276568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120508441) (lf 1008906380142968886) (lf 8120508441) (lf 8120508441)) (node (lf 12765570287955624935450) (lf 7305703369191469744150) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260743))) (node (node (node (lf 92368641532038) (lf 918817896196046872) (lf 92368641532038) (lf 92368641532038)) (node (lf 125905692565667) (lf 6715389554328785485864) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973270597) (lf 8486529217773582450784) (lf 5973270597) (lf 5973270597)) (node (lf 15973802150) (lf 7231979454286396899370) (lf 15973802150) (lf 15973802150))) (node (node (lf 10805715085) (lf 1026919680415924276) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 6863008545114027376684) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 7305676339897124077576) (lf 1695823) (lf 1695823)) (lf 16175194321)) (node (node (lf 18143619768329) (lf 125353654681700) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 8043744285419708792884) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 7969786150348663422988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 86321998758028) (lf 1080947481506611224) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094124077) (lf 8634058113476532584506) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 7010483408616565243930) (lf 6241820701) (lf 6241820701)) (lf 3490135))) (node (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100616656707747) (lf 7527091329569755938856) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352457) (lf 792710508083281932) (lf 5973352457) (lf 5973352457)) (node (lf 827433) (lf 7969876242132420296752) (lf 827433) (lf 827433))) (node (node (lf 10403111059) (lf 1008906381418037302) (lf 10403111059) (lf 10403111059)) (node (lf 11068316686594672508964) (lf 8043735273822407524396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972619) (lf 8191246156226359771144) (lf 14966972619) (lf 14966972619)) (lf 974951)) (node (node (lf 119307817394327) (lf 702645112806801432) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532051) (lf 8634103146174271488052) (lf 1532051) (lf 1532051)) (node (lf 6510288983) (lf 7231817312605183361044) (lf 6510288983) (lf 6510288983)) (lf 3162407)) (node (node (lf 14966595743) (lf 7822230220953321111580) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 963882478497087564) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 7969876230037792391194) (lf 122610245099679) (lf 122610245099679)) (lf 3424613)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 837755300651417628) (lf 123705863938193) (lf 123705863938193)) (node (lf 111063963566275) (lf 8412724220483030745172) (lf 111063963566275) (lf 111063963566275)) (node (lf 123710025113761) (lf 8191246169420499304480) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 1080956278874701864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 335911) (lf 8486457129393218813992) (lf 335911) (lf 335911)) (node (lf 129207314768067) (lf 5903624711100845686792) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 8781650082664010203198) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136348821) (lf 1026932874555457612) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7231799293808627335180) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 102815008792731) (lf 8412553050711841521688) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623157) (lf 8043735279319965663286) (lf 8120623157) (lf 8120623157)) (node (lf 123159866687640) (lf 8191327227616722354196) (lf 123159866687640) (lf 123159866687640)) (lf 3309881))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 981870488727535644) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1035945570093285462) (lf 1630279) (lf 1630279)) (node (lf 1876164) (lf 7453250308979743342630) (lf 1876164) (lf 1876164))) (node (node (lf 1187857) (lf 819754091852234763) (lf 1187857) (lf 1187857)) (node (lf 96768366002312) (lf 1080956277599633448) (lf 96768366002312) (lf 96768366002312)) (node (lf 12249052438445024641036) (lf 7231844327605877866504) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1080995317913796814)) (node (node (lf 118208171548823) (lf 119856096542810) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703017) (lf 8265060178308352278580) (lf 3288703017) (lf 3288703017)) (node (lf 119311307415701) (lf 7969714092754625363980) (lf 119311307415701) (lf 119311307415701)) (lf 3260685)) (node (node (lf 15944730714125) (lf 8412697165899917639704) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1026920778652483638) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899962010) (lf 7674701301061115166742) (lf 14899962010) (lf 14899962010)) (lf 3342667))) (node (node (node (lf 221195) (lf 1026904287253135384) (lf 221195) (lf 221195)) (node (lf 125906229469349) (lf 6715425583125804515368) (lf 125906229469349) (lf 125906229469349)) (node (lf 663623) (lf 1053965466160939104) (lf 663623) (lf 663623)) (node (lf 7584145509) (lf 8781505956480817807402) (lf 7584145509) (lf 7584145509))) (node (node (lf 11879456905) (lf 1053941278180196404) (lf 11879456905) (lf 11879456905)) (node (lf 129205167055019) (lf 8264961094718503436332) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (lf 132507124760752)) (node (node (lf 48929945346057) (lf 126453166309478) (lf 48929945346057) (lf 48929945346057)) (node (lf 1080961229026328744) (lf 963869284357554228) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881943) (lf 7969849200743446724620) (lf 122610110881943) (lf 122610110881943)) (lf 3277083)) (node (node (lf 2214846487) (lf 8264898035527627112476) (lf 2214846487) (lf 2214846487)) (node (lf 499741) (lf 8855464078357723643962) (lf 499741) (lf 499741)) (node (lf 6510338139) (lf 7969714100451206758426) (lf 6510338139) (lf 6510338139)) (lf 3473755))) (node (node (node (lf 95118293082253) (lf 1026906486276390940) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875314855) (lf 8264961092519480180776) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829174317131) (lf 855768599447978010) (lf 58829174317131) (lf 58829174317131)) (node (lf 991273) (lf 8191327243009885143088) (lf 991273) (lf 991273))) (node (node (lf 46732801122323) (lf 1053942377691824182) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292645) (lf 954857687056285740) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (lf 7986667575)) (node (node (lf 119307280490633) (lf 6641602569237720039448) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557072917) (lf 8855473082258443518004) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 6493974571253223391252) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 12819095703) (lf 8412526031313100505116) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 8412724216084984234060) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 7010555469509138186272) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391851))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 2214830105) (lf 6863008536317934354460) (lf 2214830105) (lf 2214830105)) (node (lf 516129) (lf 1053954471044661324) (lf 516129) (lf 516129)) (node (lf 53332690018337) (lf 7231979448788838760480) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918820095555379338) (lf 85771236081692) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8486322021408760414342) (lf 819747499211669544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385855918090) (lf 999903578733396030) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 8781532989073698357310) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46731190509573) (lf 918836587893719098) (lf 46731190509573) (lf 46731190509573)) (node (lf 96768634470564) (lf 8486529189186280128556) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192781) (lf 6124985642184786214924) (lf 62128917192781) (lf 62128917192781)) (lf 761917)) (node (node (lf 972861642219094152) (lf 7527082313574408159256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309031) (lf 7822257256844736544822) (lf 4228309031) (lf 4228309031)) (node (lf 8120967257) (lf 7674566191972782178324) (lf 8120967257) (lf 8120967257)) (lf 3326251))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505680) (lf 918820093944234012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6778691653) (lf 8855464092651374805076) (lf 6778691653) (lf 6778691653)) (node (lf 15101206689) (lf 8781650066171335786528) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695889) (lf 819749699509993516) (lf 1695889) (lf 1695889)) (node (lf 3288670217) (lf 8265123222106065813544) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478159274122) (lf 7010438362724686807048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 8191291225207982391364) (lf 7449960551) (lf 7449960551))) (node (node (lf 954862087519273109) (lf 1008922874092453972) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 7527109350565335220276) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 120407194820755) (lf 8855355973274968883224) (lf 120407194820755) (lf 120407194820755)) (node (lf 434217) (lf 8043744286519220420662) (lf 434217) (lf 434217)) (node (lf 51133398278219) (lf 7969714098252183502870) (lf 51133398278219) (lf 51133398278219)) (lf 3506491))) (node (node (node (lf 1630343) (lf 756688309341978648) (lf 1630343) (lf 1630343)) (node (lf 55528894308389) (lf 8855464061865049227292) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1008926171352268890) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 8781505954281794551846) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 954862086377865268) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 7896017206044386557996) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 6272631650169745866760) (lf 114912724033677) (lf 114912724033677)) (lf 1076488969238724782)) (node (node (lf 7895918115861830975622) (lf 123153356161035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703081) (lf 8043735278220454035508) (lf 7583703081) (lf 7583703081)) (node (lf 118761551593620) (lf 7010528436916257636364) (lf 118761551593620) (lf 118761551593620)) (lf 3260687)) (node (node (lf 85837127663780156267462668) (lf 1008889887468552216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325099) (lf 7896161328929044070458) (lf 12819325099) (lf 12819325099)) (node (lf 6241869909) (lf 7453367393773962166294) (lf 6241869909) (lf 6241869909)) (lf 3391829))) (node (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 1026919682631049378) (lf 8264952085320225423400) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973352517) (lf 8855491123045232099428) (lf 5973352517) (lf 5973352517)) (node (lf 991335) (lf 8191327239711350259754) (lf 991335) (lf 991335))) (node (node (lf 7674638256168252833928) (lf 98964099989515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913990596238000266) (lf 8486340038001930223660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (lf 811091)) (node (node (lf 2214797321) (lf 131950724448368) (lf 2214797321) (lf 2214797321)) (node (lf 1532085) (lf 8855419039062914973748) (lf 1532085) (lf 1532085)) (node (lf 118761685827734) (lf 5903633724897170210836) (lf 118761685827734) (lf 118761685827734)) (lf 3490077)) (node (node (lf 6375596059) (lf 6862963500321660567580) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 8043735291414593568844) (lf 4228341815) (lf 4228341815)) (node (lf 105784551419033653416149022) (lf 7305676349792728727578) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 6509830169) (lf 8264961085922410414108) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969645944864) (lf 8412679184486756958292) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944728738600517664) (lf 8191210140623480274976) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 385041) (lf 819747500218302504) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 7822338313941447966760) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 5903588682303826657288) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 8781541996272953114686) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108257235091) (lf 1035930178205564986) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 1080958476622889004) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (lf 210014640652382)) (node (node (lf 50029859676187) (lf 8633886957998994522136) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292327) (lf 8486340043499488362550) (lf 12819292327) (lf 12819292327)) (node (lf 123709622509781) (lf 7305703368091958116372) (lf 123709622509781) (lf 123709622509781)) (lf 3522861))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1053958869091172436) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 7969759141945038684196) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 1035922481624170540) (lf 1302663) (lf 1302663)) (node (lf 92919941079177) (lf 1008898683561574440) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 7969669054559328321544) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 8191291226307494019142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 116557293224020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 8412553066105004310580) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 7969687071156861091852) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 8265096191712208519192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 335897) (lf 981884782378696758) (lf 335897) (lf 335897)) (node (lf 50033349713947) (lf 7305676347593705472022) (lf 50033349713947) (lf 50033349713947)) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 810731505138958360) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119098552483) (lf 1053928082765594652) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575865442438) (lf 1035947769116541018) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 7453277332776530870314) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088337) (lf 1008905281637974068) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 8486313016404165951532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260748) (lf 7010510420318724866056) (lf 114362968260748) (lf 114362968260748)) (lf 62129856716849)) (node (node (lf 1253401) (lf 125352379449351) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 8634031088580233429044) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 7010555458514021908492) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 720662262378037388) (lf 1035911485232824344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155389082) (lf 8634031091878768312378) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321741) (lf 7674755344256643710998) (lf 6510321741) (lf 6510321741)) (lf 3539285))) (node (node (node (lf 42334217707533) (lf 837755301926486044) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811120682653817520134) (lf 8855247895680004816936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 1080990362460094566) (lf 5973254153) (lf 5973254153)) (node (lf 7584129065) (lf 7969849220534656024624) (lf 7584129065) (lf 7584129065))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (lf 958549)) (node (node (lf 84122774184073) (lf 8043483061248158040088) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499299) (lf 8634085131775761973300) (lf 1499299) (lf 1499299)) (node (lf 53332287348821) (lf 5903651739295679725588) (lf 53332287348821) (lf 53332287348821)) (lf 3178789)) (node (node (lf 10805829787) (lf 6715425576528734748700) (lf 10805829787) (lf 10805829787)) (node (lf 516151) (lf 8855392030659290234956) (lf 516151) (lf 516151)) (node (lf 123710025162959) (lf 7969849208440028119066) (lf 123710025162959) (lf 123710025162959)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 7822257242551085383708) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 8412697198885266473044) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 8191237162221244547104) (lf 15101321433) (lf 15101321433))) (node (node (lf 385055) (lf 981877087072370728) (lf 385055) (lf 385055)) (node (lf 26940786663433) (lf 7896161319033439420456) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 7674476113383164837896) (lf 120410416439491) (lf 120410416439491)) (node (lf 15772237994) (lf 8191291221909447508030) (lf 15772237994) (lf 15772237994))) (node (node (lf 99516339658901) (lf 102263910498362) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 7896026217641687826484) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 7969660049559096819724) (lf 132505178579089) (lf 132505178579089)) (lf 1974497)) (node (node (lf 85232590831888008332066826) (lf 8486322012608304431128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465886920854) (lf 8265060179407863906358) (lf 104465886920854) (lf 104465886920854)) (node (lf 123159866687700) (lf 7969876226739257507860) (lf 123159866687700) (lf 123159866687700)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 963856090218020892) (lf 11208532131) (lf 11208532131)) (node (lf 125358017388738) (lf 1008923972329013334) (lf 125358017388738) (lf 125358017388738)) (node (lf 6778806341) (lf 7674701308757696561188) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695903) (lf 94567329103916) (lf 1695903) (lf 1695903)) (node (lf 96768366002340) (lf 8855473075661373751336) (lf 96768366002340) (lf 96768366002340)) (node (lf 12249052440094493458500) (lf 7010456377123196321800) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507192058031) (lf 8191327257303536304202) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834835) (lf 1008926172627337306) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 7822338320538517733428) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 7231844329804901122060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178765)) (node (node (lf 1286173) (lf 8412679151501408124952) (lf 1286173) (lf 1286173)) (node (lf 11511308763640348606488) (lf 8486529194683838267446) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 12765561280206010400794) (lf 7674638250666331865110) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3342663))) (node (node (node (lf 92369178402950) (lf 954846692946640920) (lf 92369178402950) (lf 92369178402950)) (node (lf 125906229436579) (lf 7527046293573482151976) (lf 125906229436579) (lf 125906229436579)) (node (lf 581701) (lf 8634103170363527299168) (lf 581701) (lf 581701)) (node (lf 15503769766) (lf 7453340383171314171946) (lf 15503769766) (lf 15503769766))) (node (node (lf 11879456909) (lf 1035926877187244043) (lf 11879456909) (lf 11879456909)) (node (lf 102815948431523) (lf 7527091331768779194412) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 7010555456314998652936) (lf 5436465227) (lf 5436465227)) (lf 16175194289)) (node (node (lf 2214797335) (lf 1053968765970890854) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833297) (lf 8265105214304626065460) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 7231979437793722482700) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326231)) (node (node (lf 87971467526284) (lf 6641584557038233780252) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094124061) (lf 981886981401952314) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7231844337501482516506) (lf 6241755165) (lf 6241755165)) (lf 3359067))) (node (node (node (lf 81000833945388945089052676) (lf 1008892087498440732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127004935774371) (lf 7822239234749645635624) (lf 127004935774371) (lf 127004935774371)) (node (lf 663561) (lf 855760902866583564) (lf 663561) (lf 663561)) (node (lf 991345) (lf 7969885249331675054128) (lf 991345) (lf 991345))) (node (node (lf 1237139) (lf 1026920779659116598) (lf 1237139) (lf 1237139)) (node (lf 11068316686594672508940) (lf 8265096202707324796972) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714443) (lf 8781541966586139164680) (lf 16040714443) (lf 16040714443)) (lf 974935)) (node (node (lf 119307280507017) (lf 6641584554839210524696) (lf 119307280507017) (lf 119307280507017)) (node (lf 837769598329962642) (lf 8855464075059188760628) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 66526963769431) (lf 7305604288900155785236) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 10671579287) (lf 7896017197248293535772) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 8265123241897275113548) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 7674755346455666966554) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457381)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 123705863905425) (lf 7822338307344378200092) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 8781541979780278698016) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187979) (lf 92368037412904) (lf 1187979) (lf 1187979)) (node (lf 2751782921) (lf 954855488033030184) (lf 2751782921) (lf 2751782921)) (node (lf 8043708269824413548682) (lf 7010429355525432049672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 7674737355146901635140) (lf 7584211051) (lf 7584211051))) (node (node (lf 810733705035423890) (lf 1053954472319729740) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 8486322028001467220020) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 7453160222693544607756) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 120407194837147) (lf 8855274908481676066840) (lf 120407194837147) (lf 120407194837147)) (node (lf 450601) (lf 8265096208204882935862) (lf 450601) (lf 450601)) (node (lf 123159866671256) (lf 6272586621870053474326) (lf 123159866671256) (lf 123159866671256)) (lf 3359035))) (node (node (node (lf 581639) (lf 100064886702087) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 8412724189696705167388) (lf 1368227) (lf 1368227)) (node (lf 6912925767) (lf 1053959968602800214) (lf 6912925767) (lf 6912925767)) (node (lf 1876132) (lf 8781415882289246978086) (lf 1876132) (lf 1876132))) (node (node (lf 1140957193) (lf 819754097556504628) (lf 1140957193) (lf 1140957193)) (node (lf 96768365985928) (lf 6715425585324827770924) (lf 96768365985928) (lf 96768365985928)) (node (lf 12249052440094493409292) (lf 7305631303900850290696) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1080995317913796782)) (node (node (lf 118209782161559) (lf 1026943869671735392) (lf 118209782161559) (lf 118209782161559)) (node (lf 26941055115281) (lf 8412634130898297126964) (lf 26941055115281) (lf 26941055115281)) (node (lf 14497259716) (lf 8191075021639542636556) (lf 14497259716) (lf 14497259716)) (lf 3293453)) (node (node (lf 51129237069837) (lf 981868289704280088) (lf 51129237069837) (lf 51129237069837)) (node (lf 1414164371881812010) (lf 1035927977907241014) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 122060489179290) (lf 7969849206241004863510) (lf 122060489179290) (lf 122060489179290)) (lf 3457357))) (node (node (node (lf 352267) (lf 1053925885017407512) (lf 352267) (lf 352267)) (node (lf 125906229502117) (lf 7527082322370501181480) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399625) (lf 1080987063925211232) (lf 5436399625) (lf 5436399625)) (node (lf 8121016421) (lf 7674737340853250474026) (lf 8121016421) (lf 8121016421))) (node (node (lf 14026940553) (lf 1080962875676033076) (lf 14026940553) (lf 14026940553)) (node (lf 129205167022243) (lf 8412535047308448284716) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 7674701293364533772296) (lf 5302214727) (lf 5302214727)) (lf 974965)) (node (node (lf 5972893719) (lf 1080992562758418538) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328720) (lf 8265123228703135580212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 8191210129628363997196) (lf 119311441649815) (lf 119311441649815)) (lf 3293467)) (node (node (lf 4228128799) (lf 8486258964412544385052) (lf 4228128799) (lf 4228128799)) (node (lf 4094074925) (lf 1026922977675739194) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 8191075029336124031002) (lf 6510338135) (lf 6510338135)) (lf 3490139))) (node (node (node (lf 112710479126669) (lf 1035913685531148316) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298467) (lf 8412535045109425029160) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 855771897982861344) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 7305793463174249873470) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 1080963975456096310) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 963864886311043116) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 5534689831825006821388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 991351)) (node (node (lf 119307817394313) (lf 8412490000317058220056) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363716799950764670996) (lf 1035926878395613236) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 66526963769429) (lf 7010483405318030360596) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 14966579351) (lf 8486313007608072929308) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 1008918474770874444) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 7305703374689027883040) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3441003))))) (node (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 7527091322972686172188) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228259873) (lf 1080976068808933452) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 7305766425083811184672) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828891648401546) (lf 774711504212951080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8486322024707362447494) (lf 7822257249148155150376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291233317385788735498) (lf 1071961172771455038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 7674737351848366751806) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 981886982677020730) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 1026915281094344748) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750395921) (lf 6272559594774731063308) (lf 53331750395921) (lf 53331750395921)) (lf 208914994659388)) (node (node (lf 972865490711134344) (lf 8264952076524132401176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309015) (lf 8043618185729653817398) (lf 4228309015) (lf 4228309015)) (node (lf 6510288921) (lf 7969714097152671875092) (lf 6510288921) (lf 6510288921)) (lf 3375405))) (node (node (node (lf 873787397950750854) (lf 3441021) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1008894837821472912) (lf 8265096193911231774748) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704818693) (lf 1026937271326900308) (lf 5704818693) (lf 5704818693)) (node (lf 1013431976446263456) (lf 8191102056431446442020) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302667) (lf 837764098019508268) (lf 1302667) (lf 1302667)) (node (lf 401449) (lf 8486484150990983086120) (lf 401449) (lf 401449)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 8781587035567761784900) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 1026937272333533268) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 7822257255745224917044) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7231817308207136849932) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 120409073901723) (lf 918817894920978456) (lf 120409073901723) (lf 120409073901723)) (node (lf 434201) (lf 8412679167994082541622) (lf 434201) (lf 434201)) (node (lf 51133398212635) (lf 8191075027137100775446) (lf 51133398212635) (lf 51133398212635)) (lf 3522875))) (node (node (node (lf 1122313) (lf 756688309610414104) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 1026906485001322524) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 8486529214475047567450) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927751) (lf 7969876236634862157862) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288473609) (lf 963869285632622644) (lf 3288473609) (lf 3288473609)) (node (lf 58827831894059) (lf 8043591158634331406380) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968260804) (lf 7010501413119470108680) (lf 114362968260804) (lf 114362968260804)) (lf 1974385)) (node (node (lf 7896026202252887867526) (lf 123154631426144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695639569) (lf 8265096207105371308084) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 7305676342096147333132) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 85837127663781805736230924) (lf 8634103130781108699160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325083) (lf 8043735281518988918842) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 7674728322658879438870) (lf 6241869901) (lf 6241869901)) (lf 3424597))) (node (node (node (lf 1663115) (lf 810733703893778460) (lf 1663115) (lf 1663115)) (node (lf 1368103) (lf 8412526037910170271784) (lf 1368103) (lf 1368103)) (node (lf 663621) (lf 1053967665184194660) (lf 663621) (lf 663621)) (node (lf 843817) (lf 7231979457584931782704) (lf 843817) (lf 843817))) (node (node (lf 1204243) (lf 98965375615028) (lf 1204243) (lf 1204243)) (node (lf 8633913991695749628042) (lf 8633913990591875072044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (lf 1666396741098553426)) (node (node (lf 5972959257) (lf 6641530511643681980440) (lf 5972959257) (lf 5972959257)) (node (lf 1482915) (lf 981883682867068980) (lf 1482915) (lf 1482915)) (node (lf 999917878962077846) (lf 7305586274501646270484) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522845)) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 8265096220299510841420) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195735) (lf 7010555466210603302938) (lf 123710025195735) (lf 123710025195735)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 8412535038512355262492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 8634040113371674230868) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 8781505950983259668512) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 647185) (lf 819747494782369803) (lf 647185) (lf 647185)) (node (lf 2751782949) (lf 8265060171711282511912) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 7010393326728413020168) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973834954) (lf 7969903271426765963326) (lf 15973834954) (lf 15973834954))) (node (node (lf 99516339626131) (lf 1053944576715079738) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 6863008549512073887796) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 7305577262904345001996) (lf 132505178595533) (lf 132505178595533)) (lf 210014640652350)) (node (node (lf 50031738724379) (lf 810731503863889944) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292311) (lf 837769594302578742) (lf 12819292311) (lf 12819292311)) (node (lf 119311441764505) (lf 7674638249566820237332) (lf 119311441764505) (lf 119311441764505)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 954848890963263516) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1080980466855444564) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 7010555471708161441828) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433735) (lf 1053936880133685292) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 8486529186987256873000) (lf 97318121824393) (lf 97318121824393)) (node (lf 51132458688525) (lf 8191029983444245594120) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192090831) (lf 8191327255104513048646) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517438318590189256710) (lf 116557561659476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 8486340042399976734772) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 6272613637970259607564) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 954846691940007960) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 991273) (lf 8412724203990356328502) (lf 991273) (lf 991273)) (node (lf 12765570287955625001034) (lf 7453250300183650320406) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3547567))) (node (node (node (lf 756688309946753158) (lf 819738704393715736) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 99517145063587) (lf 1080949680529866780) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 1053962167626055770) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7969786166841337839658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 1008905281906409524) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 8633886968994110799916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 6494019600652427411464) (lf 112713499443340) (lf 112713499443340)) (lf 7583965233)) (node (node (lf 18143619768341) (lf 125353386246244) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 8855392017465150701620) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 7305703363693911605260) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 87971467575444) (lf 8855491081263790243864) (lf 87971467575444) (lf 87971467575444)) (node (lf 499771) (lf 954865383637680186) (lf 499771) (lf 499771)) (node (lf 6510321693) (lf 6272613645666841002010) (lf 6510321693) (lf 6510321693)) (lf 3359063))) (node (node (node (lf 42333143932933) (lf 918820095219302428) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811120685952419553286) (lf 810740299956912168) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 565257) (lf 1080992561483350122) (lf 565257) (lf 565257)) (node (lf 991333) (lf 8191210149419573297200) (lf 991333) (lf 991333))) (node (node (lf 10403094675) (lf 954863185889493046) (lf 10403094675) (lf 10403094675)) (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (lf 958517)) (node (node (lf 119307280507029) (lf 8412417942723020161048) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499283) (lf 1008905280631341108) (lf 1499283) (lf 1499283)) (node (lf 5973401685) (lf 6493947549655459119124) (lf 5973401685) (lf 5973401685)) (lf 3195173)) (node (node (lf 10805829783) (lf 6862999529118679597084) (lf 10805829783) (lf 10805829783)) (node (lf 516143) (lf 954875279242330188) (lf 516143) (lf 516143)) (node (lf 123710025162911) (lf 8191210137324945391642) (lf 123710025162911) (lf 123710025162911)) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 8633913981795782049820) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 8634058127770183745620) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 7674737335355692335136) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647199) (lf 1008898684836642856) (lf 647199) (lf 647199)) (node (lf 3288670247) (lf 8043735271623384268840) (lf 3288670247) (lf 3288670247)) (node (lf 129206509461699) (lf 5534689829625983565832) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857655943338) (lf 8191327250706466537534) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117108525703317) (lf 981896878281670732) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 8043600170231632674868) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 8191020978444014092300) (lf 132506252353681) (lf 132506252353681)) (lf 1966304)) (node (node (lf 85232590957989897410068490) (lf 8855256894083166552088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450613) (lf 918834387595395126) (lf 450613) (lf 450613)) (node (lf 1008925627905638552) (lf 7969930269934786052116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473717))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 11476967587) (lf 8412697168098940895260) (lf 11476967587) (lf 11476967587)) (node (lf 125358554259650) (lf 8486529212276024311894) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 7969849213937586257956) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695919) (lf 819754091852234759) (lf 1695919) (lf 1695919)) (node (lf 792726454291169416) (lf 1035920281325846568) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12248998395249496195084) (lf 7305604282303086018568) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994831) (lf 8191327260602071187536) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118207768879251) (lf 1026940571136852058) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 7896125296833490157620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 7305631306099873546252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195149)) (node (node (lf 18143888236565) (lf 963853891194765336) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 8634103147273783115830) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7231979443291280621590) (lf 122610245001371) (lf 122610245001371)) (lf 3195211))) (node (node (node (lf 1138699) (lf 981868290979348504) (lf 1138699) (lf 1138699)) (node (lf 99517413531813) (lf 8486276985408123666472) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294601) (lf 1026943868396666976) (lf 4765294601) (lf 4765294601)) (node (lf 130857387475110) (lf 7674701312056231444522) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14026940557) (lf 1035926879670681652) (lf 14026940557) (lf 14026940557)) (node (lf 129204227498147) (lf 7822239236948668891180) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 7231979435594699227144) (lf 5436465223) (lf 5436465223)) (lf 132507191877809)) (node (node (lf 48930482233367) (lf 126451891093511) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030800529) (lf 8412679166894570913844) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215052822) (lf 7453340366678639755276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195163)) (node (node (lf 1302559) (lf 6715371533333206204444) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 1008908579166224442) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 7305631313796454940698) (lf 1826911) (lf 1826911)) (lf 3391835))) (node (node (node (lf 81000834017446539126980612) (lf 1008892087766876188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617059377319) (lf 7896026211044618059816) (lf 100617059377319) (lf 100617059377319)) (node (lf 729097) (lf 936825696159399948) (lf 729097) (lf 729097)) (node (lf 8121098281) (lf 8781541988576371720240) (lf 8121098281) (lf 8121098281))) (node (node (lf 1269907) (lf 1026920779927552054) (lf 1269907) (lf 1269907)) (node (lf 11068316684945203691532) (lf 8412670155297269645356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972615) (lf 7674755336560062316552) (lf 14966972615) (lf 14966972615)) (lf 974903)) (node (node (lf 88520954912905) (lf 6715371531134182948888) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 1026919679140855860) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 7453178241490100633620) (lf 8120901719) (lf 8120901719)) (lf 3227943)) (node (node (lf 12819095707) (lf 8043591149838238384156) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192430) (lf 8634058123372137234508) (lf 105015844192430) (lf 105015844192430)) (node (lf 8265145767599913156766) (lf 8191264180520473935898) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3506533)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 725166411895472272) (lf 8265060165114212745244) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5704818755) (lf 8634085149367948017748) (lf 5704818755) (lf 5704818755)) (node (lf 15101272273) (lf 7674755349754201849888) (lf 15101272273) (lf 15101272273))) (node (node (lf 1187975) (lf 92367030124555) (lf 1187975) (lf 1187975)) (node (lf 26940786647049) (lf 8265105207707556298792) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 7674512142180183867400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211047) (lf 7969885260326791331908) (lf 7584211047) (lf 7584211047))) (node (node (lf 954848893111279762) (lf 1080976070084001868) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 8633895980591412068404) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 7674521151578461880332) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3252619)) (node (node (lf 102814874558611) (lf 837753101628162072) (lf 102814874558611) (lf 102814874558611)) (node (lf 450585) (lf 8412670160794827784246) (lf 450585) (lf 450585)) (node (lf 1794139) (lf 7010456384819777716246) (lf 1794139) (lf 1794139)) (lf 3391803))) (node (node (node (lf 1122439) (lf 9329115143) (lf 1122439) (lf 1122439)) (node (lf 1400995) (lf 8634085118581622439964) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1080981566367072342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369535652) (lf 7231979452087373643814) (lf 15369535652) (lf 15369535652))) (node (node (lf 2214731789) (lf 918833289090400308) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 6862999537914772619308) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 7674566185375712411656) (lf 114912724082885) (lf 114912724082885)) (lf 8855513644349823500462)) (node (node (lf 118209782145171) (lf 1053965467436007520) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 8486421107193269551156) (lf 62125695672361) (lf 62125695672361)) (node (lf 14497259668) (lf 7010501415318493364236) (lf 14497259668) (lf 14497259668)) (lf 3162383)) (node (node (lf 18143888187405) (lf 8412724187497681911832) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371881811994) (lf 1053942376416755766) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14698496154) (lf 8191210135125922136086) (lf 14698496154) (lf 14698496154)) (lf 3490125))) (node (node (node (lf 614411) (lf 1080947482781679640) (lf 614411) (lf 614411)) (node (lf 810742502202319010) (lf 7822230227550390878248) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 729159) (lf 8634112179761805312100) (lf 729159) (lf 729159)) (node (lf 843877) (lf 7969885246033140170794) (lf 843877) (lf 843877))) (node (node (lf 11879587985) (lf 1080962875944468532) (lf 11879587985) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 819749698234925100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 7969849198544423469064) (lf 6375989323) (lf 6375989323)) (lf 958563)) (node (node (lf 2214797333) (lf 128651921129578) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026295952) (lf 8412697181293080428596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 8781505939988143390732) (lf 122609976533143) (lf 122609976533143)) (lf 3375389)) (node (node (lf 6375612447) (lf 756690507358601244) (lf 6375612447) (lf 6375612447)) (node (lf 4094074909) (lf 1035930176930496570) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 8191093043734633545754) (lf 6510338079) (lf 6510338079)) (lf 3539291))) (node (node (node (lf 112711552868493) (lf 1053928083772227612) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875364007) (lf 8486322021404397453352) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 855777395541000234) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 7453367415764194721854) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46731190542357) (lf 100064618807350) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 8265123224305089069100) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (lf 991321)) (node (node (lf 720660063086346376) (lf 774702706844860440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148056213) (lf 8855491096656953032756) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332377) (lf 7231844334202947633172) (lf 53332287332377) (lf 53332287332377)) (lf 3195179)) (node (node (lf 14966841503) (lf 8633886960198017777692) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 8486529206778466173004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1004422578034032798) (lf 7674638256163890004000) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p35886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c760328f1c9dc30114770449d80ce1272044c0610111021e03080869d9b010c766428180860a0224fc067093d128e03384a28513010c144428580860a12141c04305050a1e021828685cf019417342df80ca0b7a170c06505c10b8e03282e29dab019476a42e580ca0b92224c0450891050e0208142829301040a4414b8082052a042c0610109051e0208146828b01040a241ad80c606b20d5c063035506c603181b088970114225444d808a1132223c045088d3c1620c8f049d87010c7614fdd81a23da27b1c1ef008205ac7b14fdb84321c5a3c5c8110f15360e6c181b9036e34426c1cd390376360a7dac1e300760e2c7da45e38bc2178c7c74fd98c42147a7ebc6170445113e022844e9f1b16fc2fd47bb87121cca3b4c7a90f751cfe065805f1f1a18243b4873e829f03a40a7812c9fab018c0fc881880a700fc0294fd381de009a7e8c1ef01713f3e0b685649f9b0cbc36245ad8b5a169c76b474581b23da2028c03f00a1026e3a2809a9f1b13547c640518b2201427e5c0e31f9313ac05c481981c61d3e27680b88e870fb4502471f806e026c01b873f0e86207440c872b0e9e012c096828b07060a020d9c0630e3e06ca7b6cf6d01353d5e18b8f569f8f038c7e247b7903e1eda7e2c065064602e2250c06709413f0e1aa80b89edf026c7b7812e894b019c2524fc180860c9405c4fbd83c6016c7de4fbf87161cca7dec0eb07163e3a7ddc51501711d263a4809a9eef00dc0a9812e9ec31cfc04d4f599eb209aa148c037052200ac025477b82a6031414a83110e6700dc39987e10ef609a400680051ec11cce01b87330ea63dda7b6cf6d04dd3ee67b887589ecb004404d8f650e391e0e3f087828f6b1ea43da4fb7846e097a3a0c74101351ce639787389f6b03ac09642cb87760b2a7d9c5c30a4e17642d8480f8086203a7d8c32707f5311e623847d17fd3ebe02e82ca9f5b07b40ea4fab90661e7e412879e8f8300fc06d80528e7b1e0c3f0873c8e4f1c9c3e04fa9864a0a02407c325101d3e9e41987d7904a1f5a7d2cf710f011d1e3a3809a9f471f4c3f688388f8b20943e24fa187522f827cfc6f50bba1c427cec1f707fd3dee01f8f7a9f370fc41df4f9989de02e27cbc4fb0bf53e560688f828107028405380829f27184c2b24f9184621934138477790321dda397c8190e5d3e3e01c809b1ede04ca7c6c0cf01351e76418879c9f17038431082268f1f105c2684737903e1cda1a4c78f06913b5e37387071dae204a7c4c82f0e213e1e3748f49105f1c1c76b882e9eff017401d82311efe0b343ba877f903e1dfa7b6cf6d0eed3e1601d8f7e9f070184041472781361c9c3a44f818e86026a3d8c8190f613dfe118826a9efb072c10f4f7b829a01427bcc4130a9e10fa38fc02105cd1c6e0ac8804854b00e406382a502b2026c39f87430e361c7c395874f1eef012c001812c9eeb019c27480b89ee73dbc04d4f5d9eba026a7b8c8190e9d3dbe3a78f6d90321d0a7aec7451e1a04b23a5c81d0e953d4e01c802b018a054c402c04b01363d4c395475b900a1d6a3b9cf5d0ee53dae0f0812c9ed300fc0284f67903a1dca027c03f009d1d5e40f87569ecb207c3a047698e361da410741af80c606ba7b1c0ed02851d463a888050ef13d86096804b1ebf1d2c7aec81d0e553c0e0338f028e4b1c943bd4f5b90661fee41287fa9eb31dec04d87250e8d3d560318f549eaf08c41344f5581e606ca3c7c09b0f1e3d4e40e873e9ea3010c198880f846a0a0202ac03f00a91ca6394880e9e9f176c3054f4d804a097a1fcc06303650fde1fc80b307ed3d2e0c781c09e931bc43884f47842e07523c9c8250f253d1607082249e871be421e85509e6f07fc1fd80b70bf9183e383860f1e6e208a7a0c239004d3cfe37b87109e7b046c29f4f3b8c163ce63e28f37904a1f9a79ac2171e67045c0e74f318b1e3c1e08b853e8f2b1c1c78387949e5f15cc21e8eb0902b205437347c790361f1a796c7dd0fda1e92795c7c30fab20c43ea4f2981be0d62793c6e70fb2206c40a4f258aa21f0c3e7c8310f9d3c8e1e6837105c13c8640d87949e3f01f410d81d09e3b0cb416f480b8926131a290c82f1062202a28cc519014a148278dc6ed0ade148c2994f19804610ca777c4191ddd3c5e03384f10832129278acf1519f2116c6784f1588e2117c6774f1386921dcc40e878e9e23028405285fa9e1f1ecc786c8050ea13c2e05580b1004d3c2638387f31e0f206c4134f05808a13c42234f0389e6129277cc03f01c23be2780c4fb01713bfe0118efd86fe048a77dc0d9007e3be60be80509def03b408f4229813e02b41124223845202841114ef581660892779c03f01b60ac40294ef186521b0a777c06709e21272776c25b0c853b8e03384171dc53bae27585f9808a105422445f58bf202d42fa4ee9807e03740294ee783e6186c27685fa9dcb00fc06e80509dc712fc274849c9dc313ac2234edf84aa009a76ec5c708fa3b6e2d78ed98e0e1f5476bc83110413b5611d82de8fe320943f84ed385e63b46383878b102220a2767c5c708fa16d2766c64f1d853b2e2e185b09d9320c44174a19879e0f6c50c4ec784b209745364ec587ca3a6e1e783bc9c873a6c745864d1c853b0e11d832b05113b062e185d91d7f149c2d74ebd8b9a12d275dc34105e53ae6281850917f9) (ReplayFast.packedGroup 6 0x3d7c09650ff864a08d41558282a1fb04f429e85630aca13dc2fc50fb8d4a1fb441990e4a1f30b1487bc82121eb1e741de50f39d8215d42ec90f18fae1f9c30650ef80ba0c3c3a350ed8c2e17f2875c4e10826193421f50e981d63dba754ce05037237a270ac31d03d63e020adc15b0261355e25484b11aad384e70986030c123852709cea90c0e384a873c1f7079206aa872c6f30e1d438e06f81f30171438627c844ca1bf0c8c17d90dd846e0b7a027c0d9009d434602090d0a1b7163479e50d98c5609a286bc4ab0952343286acd1502b633f2869cfa70b6143460228566a19f03840698d12a19b0bb4039873d1f5d432e32782888e731ce403950c98fd6209a863c065065a02e2862c6911e2d03a607480eb19fd430e07b83f89edf00e47b750c1845e0bbc7d750bf814a028c36050bd814a014a85dc1f501e6052a85cc559216f13dc226495989e225627b9c1db1ee604c285ac3c91e3942ce370870c86c30354043435b86c2028c1ad50b181020752855c409215542be764870c942b0f6c50a50ad8a4615b429a50a58a464292855c7050ada17747cf90a98c1a429e3f58838a14b15b47cf853521471f1c41a50a187da3cfa84fc0ef0355427634e870e8ec31d843f3509b89261a3a84cc3d9102d256620c844891ab23544ac509781020c2a84ad08d0a71424e06b8086a123130c847c417086542363e58826a117176c2e1860ca113124c81e508788021c3a829c08120a5421637487eca10710c42a1508190421fe4343507f827a15a283ec25b070141ee40b88f98ffe1a2246ac3a9074223541b188f8a0f3068c83bc4930b7d41d62188640a0e7175c2dd50718d3a1a1a837c3eb078141b624985b8a0d71d9441350698f8a1774833c7e70c15419620e853ca0c704f42c78562a0c3068c2dd505f8bb616ca82ec7d920b71f1c29a5059865a0fea82bc7f9104141562be85350a6603e420e905383aa134410184ff0c213f0e1a68fc28b6b17142da50518436084c05c475f8f3a1d7a827c2d90d214136410879d0785412e08d8380a09308240e1451789da145c05c50478c561a222dac5250b693e7619683c91f39368603080d301711e3e250878f0949367e6cf81e1208d367e6d08d9f03d237ba6d0c1e703c607ac6d0502381c2408a81dd03b1bdd411e0f281e31b7d41160f980e10e9d3c3e01c854f103a3c3c099414f805e00e405f9045029e1d2c39a5045837e01ca821c5f10b7141060fa80f303551dae1c3812c841f01cc3b5820ea07f03dc1b281aaa07b179c2dc503b8b7206ba81cc0b70a3920b618b823107760e2c41650378a9604ca81ac32706b93ed61c58fb50ea201da819c1f107f540c640387d90b5d3e967d282ce905b20b4167502f89f211223cac79506f940b602081fb017140ae0fe81429eff0c5c118805d00763e043a387770f063dfa7bec16b1ef93f460208fd0a05318a41345027816e146a812c0df0c4a146a811c61b044940861dd81e30325407e1fd901d86d60ff280dc32703fe2062780c1ff1e014066078811ea02f1a5436050158d5e02e2809c0db1ed1404610780750ed71cdc3b5500f8ba21c1a806c4fb1fe5402e20a84469e030cd4780500987123dac803c75104dd401627b8446a0070e247b55001896201d27ffc02504c53ff6275851a9ff710542ac84469ff310542194ff7804a10d2130c23904c13c4e18886490d963c4c1354ff58a9e04ca7f9c3350d853fc612780269fdf08e412f4fed87060fd27f5c415089d3fa639e80729eff01dc7bf82ce9fcf151c322844e9fcb08e4132482d905a1e027f1c0ed02853f863d687069fbf13e405c4f099e1209a27e5cf570ea23daa7dec7d30dcd3e4606880529eff0e0c1db83f49ef3105421a4f7781ae13140434f6d882a10da7b0c04b1ebe3daa7acc33507f93d4e4138ebd8fd6182a75dc0e10a3520c625a87bf104d20b63bb8f568e3f010c38f45e383d6178a415c03b1eb120a601d8f6c904b076c7a942cb80ba0b2a411c31d1f79207e01e8f90903b137c7bc414f83b6053a40dc0451f9520560ed8f768ef7076c3bd4639862e3dfa025c037009509a637586388327016c0c94077807609a202cc05900ed0b3602e82cc832b016c0ca419780b6065a039c05900e5120e02f8482887f00f421f426d807609b2138c03b04e109ae01d826a84df00ec1374133807204ca097c039025d04c601c8130825b00e4096448180be1202242c05f090901d602c807480f3016403c48118a0a3af21bec6ef06f914e637685388a6f1bb429b45358dda14d2167c05d059d121e02f84868a671bb4299480987b23aea403c81b10291f4640d87d08fe7206c3f947ed904a208a3c4c8250f111d8641287608f5f20747b04719903a1c623d6c7af0f591e9e3d787a68f331ebc3cc478d8f5e1e323b3c7af0ecd1fae3f687ea8fbb1fb43ee47d38fda1f4a3e5c7ed0f951efe3f687be8ecb1fb43b247ff90221ffa3dec8110f791fd640887f48e4720c439147f990621fe23d4c7a910111f8e3d487e28fc31f84403479b8fc21e6a3b8c7e10ee11c7640f871c8edf207c3b74707905a1c1a413c82b0e0d208e411870690432084383481790521c1a409c8270e0d1b9e40b86e68e47204c37340118e460042390c72100211c7638e80108e331c640084f5780763d5a7b5c0eb00723daa7d4c0431f51)) (q (ReplayFast.packedGroup 6 0x8b414780769bb713ec69dc1ff0bf50d1e1188346942b0f3c50a498387620ea44c14d2d8852436264bc3df07c22b424d5cd2d1a76376a4b5c9ab0b9225aa0b1c163192d3c5633586630cea318a3d9cf1508c61eca8dbc107214946d633c867515651ce60148738a3671d4409851b1845a0c7403b51af81a202128d6c1f9213d3d2e2e48f4aa35710547704739817a1ce40254f7d83de034c7be51a982ca031402551a789e616dc2fd51a589221a3a35ec23505111aee35d80b70d793ee616c83049ad73ee40cb4ca1994205646b551a380b603ac0f08f64a2cf19348b351a188a233ea8cfc5c50a4a14ca808c02f2021432686486108bef184c2cf85f69edf076c0658f6ea33b0e0c7ce519b8a8e20528ccc7c50a6534b60df81b71a59465e058809f098a146c38a851ca32b07a48c9c54f025d464623784751d3943460df80bf00e924c68688930a02306fc808518f997632fc2288cbca31b114465550e988b643a2393c38b0ef5142e393850aa3170b147625189818e0a5418887af1ede1cac001804aa30f117c2358ce2a30b11bc23b8e9ea30708c44154f85862e3e1264accf7095a32526d7c5c51b5d1ece23a84771d551ec63d987b11e1a3e04003812ea1d311546734dd7863a3efa69bcd0103b633f2694cd291bae06ec69b4d29837e06dc6944cb18e9604b264dc6f10e19326604084d0991b07848744c8b9916326c64481b91931322e6458c8d037632c2645c1bf036e322a8bac0ad013e053411391748df318a437c51818f8a1f9c8bfc5cb0c1945f679c8538a2eb010401f9174a2f7170c7c451798a4614ca651c15d194545d66b2917502be45de0aa8c96a2eb01046b2803f22e7328c0a88c9a9acb05940b081591ac921061388751026504060808840a2e33cec299488984ba1902422c845075a0e9c444484590960e944224fbd808a010c32a46f98df23ef47a1516f862220aa3ddc1590f7545b607b80f1039d45ae1b582e6a2d308b48b3c31f04d54596785844892cf25cc1d48966a2c7029405186c4a2c3130c866c41709391cee11e828080e70eec17680730326000c00690cc80e71d743ad87830e760b2c0028072a2bf16ac0cb50cd861e43328aec1e101d604ca8adc09f013a456620b80268f0b05ac0a24347862e09c21a1c1e702650cf62459042859b017c3408231059a20ac13586390efa0d0c3d486aa859b0cf416687850efe1ea43a083470d550cf619f833d221f443c3555157875a0e9c537515583a2075407783f8a2a71b842dd85b9031611e41df8d250d05454640b87ff0d0521563ff87da9083210442a8107109504068a88867020221c28a8c0ff01fa230a4cac9950cba264a8a7c13d0b7225642b4514d83e2431a8a5c6831eb61c32296c6e50a5a09a2852c5cb2149450e1f09142a293021c0e851478f7e1fda8a2d08f0c75450e0389141902e1ef425e513f891a133289ec4d10c3e14f289dc5c30bb616ba89cc081060d44de2c9853ea26b01840328308a2670184032825d061144c62e586ed224d44be31486eb1dad347e03380630b79346e8978d1f0952346a897c4ab095a371a896c5e10bba24d2895d0c90c1944a603380650d291b9e37387cb0a65449e1f888eea24b1a6438751238baa172448b47978fea1e5a890c2590605447e07c81d2a22b163429f510f8fc21d1a883c7070ece0712717c2ef05d6353269fcd3f05da38ba87cc06700c214442664e3b88fa16ba6d7c5250a6934ce162847d1caa36bc1c58e3a98f718ac162847d0d111f363cc87cc91d300a402541059a66041488788e9014e02a41fa8903110a31ec2e48dd3a07624ea63dc88507aa019c0318c7b0f4e0efc0c785bf127531ee1ea883b1ba624ec0c78c7a9ba7019c03185c10bae3cfa63dc06318f61c1a699c3eb11d134963ff87a291d70f9447548f3a0ae1a12478c82f0e1d23be1e990f8917b205c39486d090d7095c184483d80c2018c1f4cd331a49041688788e90036029c0a1814b015222f42c8817311e20fd408283a100c621ac479818f0412374a082c8f10036029c0a188bd02e605d40b7814b0b1e16442ad910f11d20534033806100ae018c88a910710d620f4477818f04120f9c1f48d6d1a4237646ee8cb1075e041426f80bd1009441e1f888e89bdb14942ed8edc91e340ec47848bda07622f44784d33a20e35f40dd8d32917b029c45e853f221e23a4054806307ea0e8443588ef031e0fac2c08dec9a4b34946e948bd814e02a41ff88bc91f7147c26648bda07622f447d88f1874223c247dd10f11d20e8405580a900ce0194031886b11e6063c38a901711fa1a4c1f588fb0d3a37c245ec01b014e050c07c903b221e23a445e8119074221ac47788f10b9e063c292857d0a6a1f0c3ea911d8bb616c288dcded1c1606e46ad503b80ce018c2df48bd8c02019c053910f11d202ac03185bf223622f44658869031e3e341f885db2075446e0338063221e16fc47485850c02019c05580a700c60e6c43588f11f1a063c2ed8df8a2330184031821903a1445e1d083a9117944561f288f2a227240c888c39711cd443e0308063221a3d8c0e9510d80c2018c0e8510b80c2018c0e95109900e20d282dd05b1025423684685329a4b35c40df8d24a20f06dc0dc8d0a9a7706ec69d48e991d22452882c5db120d23a61d088e8a2070cac11d8282a203) (q (ReplayFast.packedGroup 6 0x479251bcb6313fe2db49378b1e94631bbc1eb91e50ec628dc52390f314611d8e1eb8107038e1d8c3e390ad075249ee1cb8ba8946728e452690f3146527d690f927b13ea49b44fc49f5a4f649b44fb8a0321e627d293dcb6316da2e048798b58a4f30e941d48ab8a4ef35f488352759afa384a4eac3af13a949ce17e86d909a149c63ea87e4a4df176c10483ed1c1949b61ed91e516be2da45bb8b5724d708248795269875e2992931c5110f1d23e61d48c4a8fb718ac47c87da8203498c08052678dde478c5ee526380ce123c83085bb0342498c040830b064608fc1735265a3b22e02931c2372489498600b80af05cd497e1d4925d872e23fa92dc3d71fc33f842065259964e0f3c8f952578166089a92ac3a917b9040608085baa4a7488c3455251a3ca3032927c715183d1a2e31686a50d1548361f58bdca10347949069080a49b3e7c853917ea497107427f84d0a4930fac87b52479d923e7a922c2e7015e009a921c3d724571bbc91552418dea3e2291fc397177548f61cb8bbea47347c41d49238a4770e845075239948e46dc61c5237a46630b41d08ba0a467486c1d49232a46b0e845085233949a46dc61e4a0187b62802918cb7f0cd22dca343c687241b1a745ba51df8ffe20dc387504d87b648324b1cb7711bb0e8458d4101857e11e40c581010e2a23744b186ef07ae477c82b818b209948be1d48c2ea09b0f5c15f83a90dde41345f151df87520f5c37782bf1185258e4f7921f08f20afc8ef896320ae2e0c31e922d875e3b1a4b1c63d170209648ec48dd91ba0f5c46e82d503521c54247806708f2258c013522ba3ca415c907c3a918d1258e37782bf241e415c1d48962a41f0ea44af48dd85aa06a438a848f00ce2374907802691bb0b540d4848f057e019c23c802711b2238c46e86e920ad489e377904d1799488e40387fca43f1ba43768b5094db0ebc53651ff8d3e43928efc9ef23e61bb48ef51eb83da02e2080c18b0916019c080921f208247fc90191eb244e488a914c3a91841489e1d48397072a2eca912c6ef20ad488e15f8b2b13f22d1c1ea86ed209948863d383c2a43f123c0338927119a48761d489429ee70f5c7b9521b8752316a7b9cf7323e30ea462b4f738dde4792629c66518a536561cd8bae98ab316c1cd8bb0947f28fc62a8c33020e10942b78d9490f300e47b9410190f247c40805219841243228f8c4bf0c7521e643c810109fe062c15f847923e2366c50a86ef241247941d48c26a4130ea461651f188f21bb42bd921907ae47c41eb92091c25486637689ef240e479459689fb04120fac30883c10f3a1f92903cb730cde2e028bac3d107be285a43cc101097e18ec43c484b808200fc8ba817f1095249e16a81a9004d21e616a81a9091e0afc033847910f2249c013487985aa06a4080848b091e019c90388790a3e027c01351f1a3ca482488349318ad615f42b6893090f31bb427f818b09160afc03384790a2a47c4907857b241221e2903c2d50352123c15f806708f2481c0135217884a4362903c6ed241e2342080c10111db019c2479206918741345f04101891e019c0d483c905aa040401380410086230c1ca839711d9040616a81a9091e019c8fd8027013e4044020803f0af604040bf859c90ff0f6c4fd487990f2479443f521587ae0f6c4f951f396922d34494c6eb23c9249e461892910e2249c37783df23c9365e8f98101808200fc0c081011b2d484e1ed89fea42308240e0520f87ae0f6c43348d191a2479446c5209820e4822906ca0324170e844f65209841218443b081c0a40f08fc17380af240b03dc013520384760cac1734d7d820e08246bdcd7b080635f2900c1070412361a8ffc0a301420b9c01081aaa3fb30b41cd8ba0a3f703bc09151f9970247de1d08b1ea3eb2c841d08b82a3e705fc2cb51f185a2069c05c4875919a21d47088922a3df0ea45174f2f8d4a3cba8f6cfab0e1d47ae19690e703ee005405c4d9b969227cc5938b4d0dd618ac1ea907a9b2f361c6cb86071b3547a64c783a11301479e1e8904ca3cb18ac83d51e38c5647861eb907aa20f0ea45234e1387522932708c6ed07be041c8834d99865e1b02297c56b1b32180c3048e130a5e36226cccd991d4a181470851df90421e743fc906f0d1218ac1e18b2ca0df41bc59851dd8afa15b45ad51db91c60e8445c49ef87b60f3c4f751d9875e29aa8ebcb3107aa27fa8a1cb831702415e82b90709b3314bc6cc86051b0940460f6822480e70c4c039420f8baa450a05fc0bf041d38be05f90108f770a643dd4d3f9c5e34fa70ac03b1c2943f62c790fc9e1f07a47874fb5863a3ed2789c2971e253d2e1ea8f4aa1d3118c874518588c646128afc1e522bd455e1d89156a06f07a481b500181864002876c1f321d91dae0f3876aa0bf170c82f42cb86320b2a40fc31b103d207601e881c809f05f402751a783f2469a868c02f21a11e160f78784a1970ccc86551d583fe3d62856c5cb2159408e0f990229dab0cac76a42e185c2021a8e9c49f23a3105c2a151cf886a14f28e6c1a30b790b8605180a505c2009424f51cb89f60cbc05c4ffb89ee3fea8e4c7070ece070a8e3c6ef07a2205a8e2c24705ed470e76882f4a3831bd438651bf8042098a8dec0ed004614fc21b4285846a0a128ddc1531bad1dce13787730095203e155880ea373) (ReplayFast.packedGroup 6 0x326427484a50032008c5e6505d8dee0fb43874b2d965a074282bc3a11625414e1d08b16979b074c0e8812101c21f6e10880b88e07234438182d505a23c5c15f8479179a414c3ed8b49168a18ac34487ff106e415c38a8b46a0af176c850916b16251f6e38a808108f2415c29287db0de22f645b4862b24461a223edcb770fb62dba82bcb5f16ce19c41d08a630cba2c5c5b0905584f6195a829c4f5094a105c3698c98979b2d8c5e68b4c91a30b541688f17057e11e44688c1724de414c90f928b2285414e23c8b4d16fe1bb433a9142982f020438a863b085a305c7d0c0b1094928b65b18a2d1699305e033842d094a009c05280b5033e074c0e88109044d234604082bf08f247cc376879311a247948408b7717b22f6e38a8b6893130ec44c44bd98a4a35f43ec87d70f8e1f9c82a48d188f20afc37687930a4a2344168808100ce204c41087c70faa16d46be818b16da074c0e880f920a214dc274841d19312f3623c871514592cb610c8a4587622632516cb8116da305c2be8d7d20ba10743eb80f90fce414a47cc19b01711e4e5b191e516bd1a2e3c9868b0fbf0f5c4f747a5a2ea475a345c1010f260afc23c8b2d0d161e9447c92210dde479482b8c25148a1f7c5ed48f9857e11e491283a918a11e960808793165a23e470982bf08f24884516818f07861e943ee85b5244d28b63778bcd24ea2f6247cc1010f262cb415f8bd30dde4922345c6ef245e480c78b82bf08f2488451691e511f23e845e58a29031e0f0c3d187ff0d16195c6114fa1a44228b423c82bf0dde479447c922f24063c5c2928fa124a6195c5214fa188f20afc37791e50fbe4952516c2bf08f226fc7d08bcd145a063c1e187a50fba417c9274fa1937e0afc70984790fbe3e82943c7cb0fed48be27a832f14012cb6080879324422cb2915ced90b6948866cd82e7016e1294837c4170c75366e11b863c965b0afc23c8d9b0dda41bc8f28b2d16be27ec3efc18f0b6a48843ef506f96622d8c4ff922b031e1f7c3d3906ea4572cc45b189ff031e16d2500c2e7004a12923c9c101057e11e43c9922b245e485450083d7250d4a66292857d1afa0de43ec5287a506484c83887fd0f8e4a342928581250d4a5e1ed89fca51b0f6c4fb528387ae48ca500c3d7140148be3c982bf08f24a0c377928d245e0ea494ad05718594a4e2c88560a51b4a0c3c9810107524a32948c13d0acd4a3637782d124de0b5415f8479251a415c948528f87da4a3a948c397251f45ac5df528d8dde3c5c23c8c6f18a24a343288c6ca51b1494929c62d0de6494a941c479057e1e4c080921f22860b449378f1725064a2e82b92898ca219945bd52878a664a1620e863aa50711e415f921f22860e841b58b1ea5030fb458f527f86fa14dc93ec241083a190258ec3a1163949de1d08b1896430e84590522b8f26040415f847924ee48ac93e86ef1e5d49f690f908124660f6c33489faa4670f6c501522ba4fa48cc1ef922aa4fb487c8f85277a46248241eb83a90dde319c6278a4d24eb149408388130f8e49ce2128536a46348c45c0526f89ea1b02928c56b0ac10de63e383790a6948ee8db8c4ea0bb35f4292857d20b91f6e3ed8d7ca46b1bbc8f29106a4671bbc8f18a44a3fb062c90851f1940247945ba51b79db235f28cccd7d0a4a1f643e3857b0a6943ce104860e9e5f0f5c82b4c098bb617746044a658ad20dac0a1479394ca1e4a795c3a51565390e3ee8d7d8a4a44ea614c5330aa211443054a65891202c45324c1796c62db45c085250afa305689d8f2b0a65299616a806714930dcc0134a3f98563cbc6084a39947646dc6184a3394ca0ebc5b749bf8752313a3c9c101137e1e4a4faca4918b526fe252841724e51e4e08084a5082e18ec08084a50796105c00c8f1700ce26fc12082ff146628c423c82bf24c6080c4fa86ef094a008c091841705aa0b4478b84d109fe45ac369865114720f5c8f2879318a6315a3c9c6ef07ae479487983d70f2528e62ca83d7241228fc3c9c57b0c221f9c3c9837d07520e5c0838a12946328c416880b903de15a2519c2ff24c612940118123082e00641688f17057e019c23c8a310172134451986ef14720f5c8f291f108f20afc37783d723ca12940118123182e28a460a82090bb634f46ee81bb1b11305e23c82bf0dde0f5c8f2806705a2129400c80b9082e3c5c93b83f3182e48ec5234c178412041c6c084551afd28e690d8a3907e647f47098209020e0ea46c48a498bb6313a51cc2d505a245ac3698651051228e45d08c171c8630a251ccd7d147228445248e438bb60fb47214a33894a498c20b8a33243e11e416a82d1057e45ac93e4a33969a2d8c4ff8b6d16e62e0429282090afa134427f86110fce10948cc4a318a2a13424dfc2d50202129400c82d11e2e0afc0338479061601a403f80b90e2a26fc10181ef22d615a44fa86ef14660f5c8f291f10dde479451890f3982a309c87992509467482490d87638ec628ca4dfc4790202129400c802302460f2c185806705a201fc05c8715078a26fa5d8d235149927062ed8209225526fe16a82d1057e45ac100927f0dde27041eb91e51762306c62b8baf07da0ec491c813b137d2ec693b8a29182a49bc5cf49c1a4ea307c62d8bb107da0ec4919813b138149d693a8ba1182e49bc516527fa43e28dc93ec963209a)))) (q (q (ReplayFast.packedGroup 6 0x318a4e0c22906e606b2498c5e11f0d248e37783a9183230442ed924090eb0e944ef48718bb63e22425ca0313822d9a114c10100ce123c24585bb0352069c438871510ea08a48fd884b243a248c1d4892c9247019c247848b0b7606a40d388750e2a24c46cb48759f86009c129830490e304042dd81a70352062c245848f00ce1c544f7887510e2248c60d8c211f86009c182824d0ce22a62438d2150dde2f4c4389081041201a48e44bd380ce2f4a43ac1010b761c540c58e23045247ec84080690986130443a852f1b2d420600b830706120d4c1314d978b7647ec02280410ad2365c721c4c10db20c1a6cbc229008200fc6cb4e2380ce040424585bb034e06a42478bd39f86009c11c830493df019c24785bb03520dc41b591db004d23b631591509187028491347a5897e14f237cc7150f4a230c47686870ad60afc23c86f913de0ea41eb892924ce421c5238c57031e441a557c67b0cca2aba4f7d16b1c4627bc8f246f991da1a1c90387a5118648bc9018f170cae15ac1d486ef18b6319c61e8c4f18d6177429386f8918723b434387a51c863e842c7823f23a11e9692288ed0d0e0afc23c87a5248627bc84047a58f4a48fc1d486ef17a6230c5f0818f1499491647686871c863c5c033853d097e105c26184a5248a029411b830b06a6014c3d94a659e2e1582343c8ed1f423c5c16a8687010228c49278c990a8644f427481170222496460b859b0a3e0284532525991da1a1c7d082d5010228c49278543022e44f42cd88ed0d0e3e8416a80811462493c89e85670e2d28c6033853d0a7e105c08880268acf020416a80671f420b4478b8567249e326427485150172066c51881d0a49f019c20b853b004e067c0e94687a44a1a1a619c24106f91a1e15f84791866493c38a8686a4ab17842d7524fa4aa1c5a619c2d511da3e84619924f0b264962944c6f524ff17847c4524f80ce3e8429e853f249e105c2528027014a02d4086821ea3a3019c013811d23a1159e033853d0ace105c8de8026a4ab0f2c16a88ed24aa49fc2cd82d524aa3e840338a4905a23e8403384170912150c0bc816f02f64a241e28200a4db0e9c4e552559f42019c92a853c9c4745ac93689fa986723b416a82d108f2481c619856b0752388a944c0b91f8601fc28a80e4a4ff3e842c7925986e64962619cfa100ce14f429f8c33082e088c93ac10d004d496608e9258a4c702d41fe525980ce150c92ac4171491388e5268c4f18b6082494785db0c1a1f9c3f287d71d9244ec371871098673e84033853d0a7e105c01380ed0ac630cc1d48a4d189e316c10485db1c4530ce6198c5b0ae630f2929c66f16e51a1e92983d70d0e19d49195253a48642027e9c0670a7a14fc20b8fd2a49f14f425f8626a47f1a1c3358b72a4270f5c909523183da0894913c1ad014a008c2525107a20e0ea4625905f0bb608248785225886218ea910c3a918cd420684089290dd22dda8b5c6e90dd62dda476c5bb22d623b28f8c3a9247d30ce2c28577186545ae24780670792249c0218041072a1a2e92f91da8d0f2e0c5bf86e923e106ce05a8142820304043458687036602045008e4307f2074c0e88fdb02413cbe37688131e421f1c93f4e438042008c17380b70949280605980b5140134960fb83fa97a70f5c9248bd2965b1f5c8334a5f874a2aea3c9c023024106ce080868703661e4c1d492210dde0afc23c8c2d184e2cb45e74793857e11e491092588e070ebc52f41b382021a2c34387030752488423c82bf0e2a06cc37687030f260f5c8f28b4f18ad2cb61e891e48f2748843c94b299a4a0ef23c9c2bf22d51c0e040871503660afc23c8b2d0f262f64381922116d11e4e37682bf08f22ca41e792210f252cb638a81b3057e11e45b3870324422dda381c6ed23ca411c1e788011c862caa0d9c1b30752313c15f847907ae2f8462d83eb1afa3cb41de41b3810211e45168b8124c62cb405b80b503651a1e34581010d0e23441d48702979b0e845dc47038d0e1bbc15f84790e060f5c94a8c2e8e07489434382d505a23e8415f84790e2e1c0c7978bcd20e20e9c4e94f2f8dde3cbc62850878dde421a912d22507521a1a381c08100ce086485887030212187c013841719311c0e03381d10e06189a7d0c0191f4148963438c4f185a1bbc04084792446316c1eb88210faa16d40c581d104320e9c4e852238dde47ce6be87d523c70f5c41051758af6109429c853306f614b2468c1010d161a1c16a82d1057e305c468917507521bbc23c91f323c6309a8f9c479179a411c23c8b4f23af1c5462b4b4f8a4a176c6be87d90fae1f1c3f3857b169d45d616a8c17057e0ea48b5c6ef08f2421e8f18c4a91a30404345868711a2482478b871516cb020423c8b6517b2486a5b2c52508f2316c2ed913b0fb21f743eb87c710721f9c8508bbf0afe2d3e3068535040603e4858457f8ad615fc2b689d1252230f2468c9bf0d0f0b5416882bf08f223443438c1722862d948b58b4f210e2d428b5d26f1e2e11e45e6916b20e24a228b5d07117052d965b38b65210f41c434e86f10ffe20dc843514396fe23e633a8b808e0713a428988f88d0f0b4415f84790e0648c48a18687179a2d245a7866916a11a1e344862b0d0d450e5af8b670cd22d925e6c5250102019c23c87fd10021f1c3ee85b50316074c07c8537083a) (ReplayFast.packedGroup 6 0x47be08383df0ba61bb438a8c5722ff1c1c3b391d12421451e28383a912c7481c1b58962983b1a945be49638e2a0f6c4b14af986ae0d3c05c49638ba61bb423c896323ca23b438388270f5a1d9c3f585bb031630745918ad116de0fb457c4c1d983a451c1f68b18a28f15f4104870b22fd307656285d324ee2be6104904905da103225cc4bb228e09a207fd06101fe12e48f780ff0972175459a83a917dd12e683085d10ba627c483085d30ba2485207fd06101fe47bc07f84b924122d3225cc0ff209a141c23c84b920de127c27a8651254a1bbc1ef8af90e0e205c3b387ff12f62fac03887150b764a5460e4af9a5362be2952cac31696487c1f0929a897303fc28392ab16a21bbc1ef847915f6209c3df87070f1a309c12388ed0d322fbc03884b905f213fc95252ab87524a8a954c39b17214a9e1cd8ad6a54b0ce436d52a38cde2d2207fd0610a0e03fc9518e130a0e418407f92a30dda413423c92a520de127c27a8651075227ac52583dd25354a96283906101fe4a8c1d492a313d60f7423c8a252542291a951c6ed209a11e44f089ff254641bc24f84f50ca227f484cc97b0ffe4262951c9ff08f227c44fd83d9254310a43768827102647943df87f309760bbc696529f92f62c2294ecc032537205c3ff897a9c230e6c56a40ff81fe141c1d4929b0dda0f7c3838767020e1c542dd818b1c2201c49088bfca5371bb41ef87070ece041c8fec7150b7647f4581457f848e0df207fc6ed0a0e4a6c07f8c970e0e1d9c38a8b4315a216ec5b78071252903fe376904d01fe0f8441387bf08f216ec0c587150afe01c494284ba8aff2cec2be83a10afe2c4207fc6ed209a0f6c38388270ece1fac07f4ac587422af24bdc62d0d4a1a0a07fc3db0b76062c38a8ac90afa082430692110742177407f8abd158a41fc4bd529ba536141c64b86ed08f2209c3df8b7716862b44214807109754a6e283866f036a1bb459e8acb10fe01c438387670e2a16ec5b4929583164122948c7f31a594a3e8308a4c944f08640904a1f80e2209c3df84ba916f10cc32045078a0e16ec0d18715116e287c2e791ee943f48a45a348b78b96174c45b4a1d943e4a3c50e85cd144d4a3e2e785d517cd287e2e885cb0ba6287a946ca2f0baa2fba945d05724ff27045a850578752415a8f7d1ef13e5141e2839267075249ae1b589c0a4cf2d441b590568f2f1e5c1be52598752248a922c397176522de38a88b71481141e38a8506946728cc921c3a9126149061cb836b177d365e04283068bbf0ea44ea45078a0e365c2ef515186a6096418245df86e20dcc711457f84120f6c3b287eb2422183407f85dd130a41fc59b4507a2a2365c83084790a0e15fc62d83a916d915fe376857f18ae29045fe83db0bbd15fe2bf88b7875227e22bfc3db07521bb45b485df1675141e3768d97209a418423c8507242622dc6338b81180a29340838429104e20843df87cb1d9212d429c857f0c0642845df48b78752494a283c6ed22a2365c83084790a0e49045018a47144a10a41eb8827102e1efc3fa88b6a4831bb41ed820924821c1c08387ad0ece48440e3818b00d20f3418383e3247149063768b771686177e413881708521efc3fa84bb0bbe436291fc0d7010948e619c840c8a0f365c83083a90a0e48de1b5920a916f34b425d85df848201a418445078afa1bb417486c708f20f6c104836b07422c6c58888bb116e24a447687072256432418d84db075e1eb42ef870b0a0e0d242065235872e2e5a918c3a1162148be2b48561027a1672913c35324430af48d7830aa43b0e94549521587522892797c6ed07be041c83d86e51e5d47460c585ba9c4718ec20b8e22a3930ebc52e5181835216ea29ad2210dde41ec41386e50f9614d40839234a15b17748c090aca2a30f2c2dd5107841242062ee912aa09b1064278849e9e4f2ddc91989291701388e785849e9b2f41841144bb1872e0ea45d14ba58b2a1eca4e0c397174524c61d28aac92470e5c509484b872e2eb2297ca6f073a2c8a114c52f04523e84033837106e641bc013452f8e2a04041148f1708f227041b5852f242a212c37792091262248c6098c1b1842302c31586f10a4e3b5a498c931147307ec2b44931879a07d42b44923924624c41f68a09174649ac5cc493187da2e6a425cb4516262d1c5a885db0ec70fb47c3452f8202270411480b5094a105c72184d100d20dac78b84790dda14bc3b183d71262212c1f181fb0ad228dc29292390c563b5c37886f7176528de1d48c4492630f5c1b584d100d2212c1f181fb0ad21bb441388210fba3b246be8f9f14720e845d2484b87ae0dac1e6818b0dda384441387dd0b6a282c1d08a3a8ec704041b582291e2e1d8c1f181fb0ad248da3b1c0b5094a105c78b8479079a07d4721856909a2486c034876304122ec2297c229138202d425280230246105c0808f1708f228dc1f181f103f60fcc72185690a5e27e45b78b5d16aa0f6c498452f8a5e41344254bd387b6482a425c6ed104e212c3ee8d7d20a528de37680b5094a105c78b8479079a0dac0c5923103ea390c51b856909a201a45e989f916de2c645ae8b5507b61bc41f6927e97a71bb44b1862b17a648cc94686f10a4a3c9c6be4bd38dda1c1c41387670fba16d482489f6938304044e083cd06d6390c7ac83fd069a1b6a4f7c6f10de6)) (q (ReplayFast.packedGroup 6 0x17342e789f09d4f100470dc6a512f63d6c8724c179736170c5ce4af395e6170c57a41018bb62d9207fc7150202305c07f86ef1e2e11e41eb83a9183230842ed85c3104e20843ee8ec91d824284608922f1745384e03384891491310e1a9830a982f04049334b6592f63d6c6f64a2d8a4a27862918c30937f0f6c1ec89e091a348c45a1453592f627f2080c715020203fc29a847911a118d631a8ed691a328b44df88d116ca486a4dfc9bf16c52d963768e1b16160f7491d4b17a4f2499229ac0ff020228b429a8c16945b17142e58c428a6b03fc23c81010a6a2c5c5168f1716ca26fa516d1991459305e23c8c17137e486c60b8bf52445305e5fa8b6311a32e044688b6c962f384c4ff4a3788524232124c8331bd9040638a80ff0492040478b906f094a13d43288479162e305c2e28a36982f11e458b86ed1d4e3dcc9118c1718b13dce60b8c4c9d4f11e41d48b16982f0f5c94d4b178dda466458b8c171afa176c46887dd16fa20e46f64c17959242645b54b61880a183258bcac721322d82080c2490dda03fc78b8479162e0ea460b8c4507ae171408084a109ea1944410921518b1305e37680ff1e2e11e42e581010942128c27484f5082e194460b85251afa176c3ee88391bda300c1eb8edc9bdb1a94379870c982f31345fc86a5084214047534b17849203fc8cc8101228908a6292908c820308a407f8c1702020204129830895b30e6c56d470987362b62124c24901fe3c5c23c8b170e1237b270dc5c50dda35f494c8ed88e1314942e286ed07ae0ea47b9862b11da20843ea85af0e123b5a6f6cf1708f237b451bc5cb146d37b61eb86ed07523dcc4768bd90d321a9462683970cae09ec5d64b17a3322c5c3768ded15a22dbc1ec91b69bdb149437686f111a22da4564862b07b23b5a58bd1990dda2d7c5b38ac707b223b432e867107421a645b08a6320aa2c5a696c3dd24112d3e1ec882691a31bb46be85db0fba20e470d8826849314d407f8b4f04920ea46968a41188a1714468913906a624c2696c6ed01fe11e42e58229020244e41a991f317b30e94554424985d20edc23c8bf507522f6462b824917f92f6617486ed17b247cc1248bf897b31bb46258c0107ae37b2124c3d704912d3e07f84791a5a46641148bd916ce2d3c5b751998b8a172c5ae4bd981fe11e41148101010244e41a98e2517b249a2712c3af14c534b678b8479094213a427a8bf51c4a2ddc5a18b6716de1494696856b0ac247725fac5c50ba2172c5fa4e259c4a2da459d8b5d0a4a16046964e25a332484c712867123c9484e37688210faa19c46be91e58db60d4c531519996be4ab4712cd7d0bb61f7441c8e1b88023d22696c4290a661f243fa87bd0ffe34b425d9047048201a415f83088a6b03fc29a91e520de129427a8f170ca202d405285d3036a11e438a82251c36041c1d48c4f2332316a70dcb6316da2de410485db1c36191c71251e5836a14d490980ff240e174c3768479075248ec38a8c5a9e5f062c1e645358ba647941ef86ed01fe3c5c23c8f2f0a6a41bc25284f50ca21c5441087d50ff225ec62c8d7d189914d679785d3036a14d411491e501fe1c5423c83df020e174c3768f731026208479087d50afe2c046be8b029ee71bb462b91b718953cbe1d491e48a6b03fc2518023094202d405b91e5036a4ac415f85350ba611e438a8f2f07be174c49486ed1802312c6f68f728a6b06d425084a3004602d405b92b10e2a0afc2e984791e5e0f7c2e982bf125206d429a857d1ee5479607f91e50ba61bb423c83db10421f5438a8b6f1afa2d9a8f2c66f23c94ac60d68fe8a3cb174c37680ff1e2e11e41ed88210faa1fe48f2906f094a13d4328871512f62d846be8b6aa55b1bb441087d523cb2d7c6be8bdaa03b25ec3288b3e9fd340741e646a98a9e345a124c4290ba21bb4476881723ca1aa43fa87bd1a5a12ec25a82492182030c7f452a58bba1c3294ac5d1102d48262e892a092c7172c50645078752284a07fc96301fe141c1d49061145d141e83089f281ff03fc283896300ce46042479295075224b431e802704a2482294ac96324cd141e38a8506a4130e9454e450788f2141c4b19208a4530e6c5ce5209a52a48a490483db0dde4a9495688170fea0ea46138247255f11ac86c52ad95f64aae2c28af4a54b4a94914c5cf24514a9690483db254a1bbc40b87f50752309c61082470412436423390c8a54b0ea457d529587b62d345a48b4716a2487c2e7820911da161491cc699104e1fac38387ad0c2244ac27f870b24721b6a8bfc20d219130a63f587d30f961bd4614496392c603fc830917f0752460424780671106482e1b880269853148c2ee8c28a2ff1c544b1920b22fe47f61cb836b176545fe0838507192e08242e986ed23f9258e07f920b12c64604247806711c645fa926c5dd2499482e1d4920aa51f0dac8fc520b92c603fc247918100ce0e841b588b922ff3d0431e49638e2a258a8a3c0b3043d4236376908c92c7451c4b1928f228e258c283917f20c2280c4f58247241548563fc897aa4170f5c3768a410b96205c3fa9216a2ff418452351478752258c1b590612415258e2838963228e0ea438a810707be174c376917f18b547f6383876723a207028f7c13d0ac5451e2838963228e47bc1ef86ed0ba61c1c3b388130fe6041c8fe8247242d) (q (ReplayFast.packedGroup 6 0x159c3438e430386020489c8c9906121b543b2823516ca195c5be41c39c862d9c2ed85c32466280c0e182090a7a150c268856b01f201a43068761038d159e43f808300b22b441ec8b6f16ce176c2e188c322d61fb441990a106d62c8a041c08312f6020407f80591f423a9c07f92251dc6159c3d24ea799320dc43b2497b81fe21fc02c83d70dde0dac461897b0c562fec3f688131066212c92280fd048e2b7c709c5db21412fee42585c3248925ee6258c57094a2eec2ed86f713ed230e1b8897a8203312c62b810118c5129662585c318ad020e07f887f00b211e456680830d0e0dac1eb8acd0dde20843ea884b248a176c89d905f0dc6062c37c8f8881072b341eb86ef0fda1f9c7d0836b0106105c25283711c25020e56680670a7a212c9228bfb09a2020c7c180a31186388e1fe8f2297f715ac27f8f4e96bf03547c14b1b8bc2176c61a41c38862070a566c981188a172452049818b86173c51d48839676171c5ae487f8e2a0ea402c8acd0946105c25084f51e2e03fc43f88830a86045c32e86511315248e1d88980910718ac2518023094213d405a80b70dd23c5c23c88830e7a3a9c328929690ff0ea402c8acd0946105c07f887f0a86045c31d898890ff01641d48acd0946008c0128f1708f2388c43f892293170ec44c545678a86390c08b85670b352b3607f83a90cde48941b588dc94c30ebc53049f787da3e224f8c3d9159125ee7d0906f1c261292491c6e9110620843ea8b5f13f62da42ed8ec104122d5c928912a9107220c4fc85c916b9220e2e185cf13ed219e280860a8ecb493c518473da5620afc83d46f987c60f3229ac6e51db912e6238846b08be3a720e1c417098612941838309016e02d41a991bf2561040e40980fd9e421fcc1be886704d1016607f85bb031646048308059038614d438a84b90df2280c08180fd14062dbc1048b4320de2b4424f8071014a02148088c708df303f4377904d08f241bc1eb849f09ea194494e882710421d943fc9099253e46dc03890488a6b03fc91280588387016407f81c3244a41841d489f0838b094431e41c380b2070c91280fe838701640e183a920c241343748479038a41bc4df849f104213d43fc86510a6907168c080fc83870ea407f91810b761c5437480590316040e826847907b6209c41087650f7e1fe407e906f038a127c82484f5203a1944038897b159903f631e82531c45030e129863c80b303fc2dd90610df2248c0e180590186040c4418b1b20c211e438a8a410c5603f434187ff106e1cf45edc3a712cd03f683086990d4a292c1d283a7072e259c4ef80fd14251cf62c78a350bba42841b58a1289731c548f9410381fe1be449190610b76070c02c87150b9e47f207ec58f04f63c1432b40c3a0c2291c2e791d680b303fc83086f90b76248c0e183d70dde11e407e84b90e2a016452089eb048e204c476865f0ce61fcc34c8a4b13be0e5c86c8a13083a11ac233827b0a7a432432b820d1e0a163c4b9405988f216ec38a84a707ae062c1db91fd0dde204c41388ed12521fcc3b2831b2092484407c81030a7e150c2b5841d24324364061824721821cf402c44b981fa03fc83086f90b76248c0e183d70dde12e451289eb048e204c3f9842321b112e607f90610b761c5407e862b0df2248c0e1847917b62c0c5fe824700e2108c25c4bdb8b76062c8f24bd3872e2b7a07ec0ff20c21be42dd892303860f5c38a9061148e1bbc2dd818b18ae209c1048765242203e407e853f23ba15ac84041c3831611e456889bf0e2a23345018b7722d62dbc40988271e4e08243f987650382070c07c82ef0a86107486c492780e2209c3b290489247248c1d49061246e173c4934b1b86e23f4a4f8c71513e1248e1d4892293ab14f44a7c4170869248e8308923126319bc4fd49238df203fc83089bf1246249e3378bda92471ba441387650b76062c23c8209242203e429f856b0742248c91c88ec92470dac58d41c595922cec03884bb038a219e20e80f90a851be62dd81a72302418403387151246123c24588670df2233449885cf1106249c7e18027060a093443a49318916123c38a81a700ce250c4938fc3004e0c141268930919b2dbc2e78a028df3219c491848b091e03fc2dd81a72302418403386f91c8623341eb86ef00ce11e44a788ed0d321b6c1b5839711fe3f0a4a7c94f1f86009c182824d1e552336471920a90cf248c2dd918120c227541d4848b091e019c46685cf10ce482a466c715034e23344938fc3004e0c14126926893ab248c07f85bb034e062c8c090610df20ea4245848f00ce2f4c4338fc3004e0c1412689d497a7390c374848b0e2a019c23c83db17a623345b48fc311da1a6436d4bd387b61ba423c820906d6237441388ed0eca48e4908856b17f5248e07f87150b76062c8308bd320aa248c8f9d1f3144a173452051f38baa173c5fe492386d6491449191e58dde0f5c41387eb0eca204c3f98209242203e407e853f0a8615ac20e860d0bba47741bd90d8a3bb272c2c78c38a36f25ec525509992f6316282ac3a917a53dce2748c1d89ea1b6a51eca3d0b9a173c5104bfb81f214fa51ecbfb0baa28f25e9d04d0e2a418423c916b13e22f4c5bb923311da1a643288c1c97a741848b5836b0e2a27c446e8bd3209a11e447686990d4a194458e49f193e22cec2ea89f893e3) (ReplayFast.packedGroup 6 0x1c32384c7ed10661c32017c98b0e1200ba390c7ed10661c4a384c1a320c216fc837863189e6127a29ac4211e350de627f85d70c1507965fa8be4805f262c017853523d20de48db863116862d445b38b810a4a11f40f24631805e262c29a836b06f247a43189053236e48c429284210a0207948cf847d0f8a22fc8334631805e262c29a8379243e14d45a28b35169a11f456183d90df114ce596913a86f347a459d888316ba2d1a017c36b131600ba0f2c4210a0214cc25a87bd0f9100be29a8ba117ea00bc0f283dd06f22c045858af10c5f149423e857b084230521bcc3dd0e1218bc292857d0bb60de43f488668c5f0f7470841e58dde0ea441387cb03ca2fe42bd84210a0214e4864914101f2080c03481d483cb1bbc4108ec9104e1f7488e81e50af6108411441e58dde30145cb86f90dee176c2d6867f0e1900be29a8ba1036a00bc1ee8ad9160500be5fa86ef076e209c3df87cb0fba47f45d98bfd128a25049118c4518b64a0421086f71dba3b5c23e84bb24320794318862f005e03ec0c9875b0e4147f691c8bf50dde209c3e5839b172a2eac210919e974348a45d08b9b073630625d0cba107ba4a9c57d4ba18dde2e8461691fd17dd2e8637792a9073647f45d05229a45230825aecb5d084227c4114528197fa488c6228ecf18b549c60e781d301a6021a934c5251d9d2f9e012843297cb2f9c2e685c317c92f9e5f385c71825499e2eb8deca23b149488e4a9b8cca2a6a932c42d0c81497e1eb83d915a149562c19084a4a30e841d78a5a953719ec54d524f84a21902920c6f70e1d0cfe19f82f2a47715ec5d95239873615f48ee52378b961714622523396fa199c5375223988a14946105219988a30842e28536a3d347a45b7857b16a147a62c28581168d47762c08b9ca3b70ea484cc397213142164e2857b135d3d3e1d289789d6b43048f44a3f8b2a308451f8c2c9d4f029c7534b5389da122c2634ac789e617f247dc06100ce027405588fa9583148c846498b86d62b0431d91db13152326031801322fd16ce464857b0b0a16ca464cac70b02232259cc5c318312cde0e790bb03052b1e605857718412b061b5863b24be262e2168987a092018c05380a907fa45fa464c56f186916ce2b98c108a6b0d9431d853520c2068c2df84f3210d14d629a863b085e10c41b585b31e62182446888c9130d23467de9048919323444648b8116ce2df42ed8f4e919319944c548bf8bb62d8a2d9c63b085e10c425185350bea488c9048ed90b66062c79a86090b36412475a88c911b211f445f45b39db248248db8ac10a022b1c5a98b5908fa16ca563c60b24321f9c5b38ac721092b0659c8b370a4e2b0276cc5850ae62d6a560d1b716862b048ee86e91db1488e5ae8b5516762db45b789f10a4e17843748edca4333ecc2ec8b2c95830f645604ac787b22b1a90ac98f073e2c8a2d9c5c30c1649c42d952138cea198c5be52118caa194413c86c0a41317742ed8b52930f261c5b751fd88fa1be24c3c3b1130d47765a091dd167147960f881cea3bb3ecc7678b36a3af19d453651c1a37e166c29e51bf822e150a8dbc5cd0b862ce28c0c365020545fe1e6806520913a5603180650799182604e80a7044e4432302c58b0aee26ca301c6031d2a182470646038c0a180c704511f9c163a4c3038e9683673c5c25081b30ad143061d48397074e2662856c1cf03a6034c1134f35822e074c79a8086a1330e9454245358a6a068c2df906109e618ec843c4312023105c24f45358c7610c420e8f230752404429a504986e6482a808c6ef0d0e0f5c4108ec920222fe4280914100d241244de81171e620754618820320ab17742b9912aa093161c8bf50118bb61be423e836b21422e5a29ac3a90c7610c479185352022313a75ec8270bba15cc75e5011883a1bbc2ed83d710421f5480885012282183c034820303a2062c2d886e3203b10147c4501188623012797c2bf1e5d3f4e2b5853c9f4309ec3294f4f88fa2d92795c5e123813c9e277851e9e470dac771c3a924893b0613e8ead8caa194c27c84469d4f02cc0ff8f228df3170c41087d5102e1ffc2ed905f2276062c37286e30d123e2415f86f89d4b0e644e24e438a4e495267dc69d0d061b843874c65840610325fdc6ef1026205c790878b06fa0bdc5fbc069223d25ee15f8808918715b4856487f8a02083a3d2c6750cde31923b2c36b25011d860a185688acf3a94756845719f514d62e685c317ed040e02c928f00b20ea492041018b9e484207fc5cf2431020e1ee82470205016638a80590106128427a887f1e2e11e407f8b6716de176c5b2865116f903fe02c887f01061a1c2518417004a128427a8f1701fe11e408085350a8618ec2b382bf0ca21bbc1eb892920f618b46314567816a02dc2b3835304c60c240e48fe88e7b0e9c4de46878d0e171c2e18bfc8d0f31142e68bf88acf02d405b901f060e07241e6453580b2020c25086ef0946008c05a80b710fe11e456692b1057e0f5c2b38929210e300462b873d0bb614d22b3c87f00b2020c1eb84a3159a105c07f86410482150c07c86ef0f29040602c808310fe03fc251906f094213d478b84790ace040432886ef07ae205c3ff88130c564a7c12380fc82031944080456786d62fea0e1c3dd13d5020e43f805901062d9c5b785c301fe3e8478b84790bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x28c05083fc8ffb0d94264802f06d61ff2491cb09048e2df2441d27917011ff62c985ae8b53045c2d745a5882a112a2d1c65f18d91326017871506d60d9426483a90cd22c822d0c32707f91326017871506d60d9437584c924be16942bf85a10b52212c2928229085230145cb8c070c56168a2d4cb4317022b448598b668b4b00bc1b581a320c216fc2f5861d00ce074471180a3010d16863758afb185a2d445d18c2f18320f7431586f70d3a168c2d485a50b42452a2d4c69d0dd61fb447688330b52220a2d1c69d0dee2fec76b87fd106a1a0c2d18882899300bc4a28ad906d60d9492f927f0992248c42544c9a4be2e045c18ad116ce171429284c89587068c561494586d60d945d589c1128a3154315923c98ab497c375884b073617143cb8ed6928b0dac01781a320c216fc2f580671c4602bc4a24bab8dd62d445c08b8316b62c8c315869d0a461bd45d54be58dd62d9c5a88b8116b62c8c1cd85c50c5648a25d5d10920b92b662f39060958f2c341238b82958b4a1c8cf44c98d3a1322513ca2703a5248e2e2928091c70e9c5a848dda4ba238a45fc8350e2121c60cd8ea690ab2f9441044c9899218dc84647978dea1bdc5d446fd814a17fa37cc82f20b915fe2bf85c50b8e2fba2bfcc190ba22fe21cdc5250a4e30421ccc5130a1a02e2017c399005e0e6c2bf8c568b5b2154767457f86ca0dac6ca8b6884931fb4124439b87360e64017836b06ca154e1d488dc87370e640178b0706ca2ddc1ee86ef06d62eec37b83ed0736312c25288708737414c563439986ca0dac1cc839b18aa2db21cdc39b07323c8a1cdc55307320d945b7839b160618ac1b58bb31286251c1b98371010615fc34380270856150c08b8ea48aff248c1cdc6f907320dac2d692bb15b215fc1cd8b9d0be317145d5457f8c561bac12383dd0736205c4108813173a1bf43fa87231e4214b42bf45ad8df2154e1cc836b06ca49da1ccc5ad0f2e0e642b5853f022e16142c389d0873322fc1d488bf0f2e16b41b586eb177e2c2c1ee86f70be2313c2e185db1f12020c409838707321b943e889d10aa6488a2f8c5ad16160f74123895f12c21e5c1b983710dd6068c56390610b7e17c496280f90f2a009c2e6848f180922fe2d683650dd62e045678ac516c622fc2e18bf4958b1e5c491d149158d1e5e3cb83a90df11e5e1b586f90b5a0d948fb4763848e0f743cb90d8836738440d945ad9db216b41b587631e624304798836b06ca0e844914763a42a16b41b58365158a3b648298365168a16b41b592b5257a15f458985db07b21d8a829c36522924a4276cd215158e16b41b5836520a60d941b585ad158e2b1490486eb1db22fd2041c6eb0105414e2e19052a42b0ea42d6c6f90b5a3cc41b590c10df216b4798836b06ca48528a4cf310c120dac1b9837120c2068c2df85f31c4602bc0518027044e123c8a445ad8b5a0dac5e985ad07ae1be4315836b0dd6091c07e88130b862b1c42552c58a86074c26191d28b5b0d942d68ac716cd4b0e1d389c4a58309d432a4b558aee2d5295fc42b0a854af6375926b8bb62fd27a4cf871e9220e43f587dd881218322d7d0c1242916b62e186eb17022b445ad862b07b22d3c2ec85270fba16b42d7473d8e7a2d9a911cf31187929e61d08a789e5f0e8453a4d2d87fa0cd419886568df300bc37c8c270dda2c1c62b85cb06ca2ddc1ee87ed10660dac5dd92912142176c62546f9a4d60d9437c8c5b16062dbc1ee836b17661bdc31586eb1a5a48dc9118ed69a5b251c4a181a30b7e11e4696894517f92fee37b88068df349ac2e583650dd64aec37c8ad11602176c1eb87ed106642841b58ade8df34aec935836506d64ab42e592a90dd60f6441087d5223a062c292862b1dae1be479786f70d022fec59152bb86ca4a460d1836b06e62b1c83085bf207617cc71180af014646dc4a2904d24e2021c0e8817925213e9e2e585db223a3e9c79f526b86ca49ac5a852b987522da295bc3a9169149169228b6ea56b0ea482952b397a62b42956d23d170148d691a8b42a553212c5b352318dd648c2953c43b0ca14a1e94390d8a54311e427f84cc89931bac26488eca53f1bac264869d11d914c631586eb0a461c8c3f7879121b214c41be50d38dea149c2f090d30e2127c61eb89f0a36f089c8db52978df6201a854c5d71f113ece85487109eb74a5c7ad871295970f6456545ad8b8620843ea86f50b5a3eca859c47d25413b2e3718eca9e5f176c37687ed1e5e20cc859529d883a133a797c5db0b861fb441088330faa1fe4389911d0d0a0f8c79744c988f20d041ec86eb0e0e1e3417c80691012205c3fa90d90d02107426488bc97f7091c5fd52998b962bca4d8c5db0bba26c28efd1df252f18ac342529182d61592563c1a320c216fc7538ac6968b172c2e18b44a51f15ec212919ea503109411444c989fe13227efc0451fbd48e60d185bea4634a4440947cf8f9e2082914c6fb1dad48662b1856509ee17ea8fec503096946de09081cea0d30ccc39d4f3b814a17f2017c365005d3c6e05a851a917b0d041ec88bc8a67170c2994e1189e6128260ac42d1dbd2fd637883d9203a44aa5f2c7d50b612e862bd90691e352d7621085010af63cec8cf47d98fb21f1c8cf4b3588424232596c69d20b92b0e2df8945891e41224a0c5cd0b962cd2441c69d0dee) (ReplayFast.packedGroup 6 0x29441d48a58a5671a5435882de9f6f1a547db863ca4ff10bc911525d8a5e465e6e18e2386da4a426e1c043015e371a585cb030af62bea373cb0b16122b445818afb0c5a1bcc37792990dcd2e8611f82e4947f2c0c2ed8b00908b18f417f8301108a424410d8f73210d086e10d8690908b18f418082ff04a6097403d80811f22018434a87150a5e49fc51f842f108a2e8436d919725212e8692a8ba0908b166c4228e0097432e8436280b51e1604d46e14ba1815e0cd47118026947f28cc20e84330b2a105492885b903ca4acc36d84ff0a3602dc1418ccb24ba2e8454d8a3ea5671ecc277851aa4ff14bc030927f253e10bc798884525214a7e2198415245d49fe297806125021b6c27d86c524fe02bc217929186de009a93fd2810a5e3e4403084330032105493f92878b3a1eca940c4ed0a3549fe92a8f0122d949e636286daa4bb2a8c3328aa0a4ab0ccc14152518bea16fc0ce85fd09f613b436d42cd863e0b32921c70d0e261bcc1f58bdea31300ec8c4523d86660a2291dc23f060929861d48a609863173428086109813177461849b3981226ca842d255210a161c610522d87d60f3c3888fab078148a62fa8c550bf9488e1b48367004d48565f086a517bd388e09a839498ab067410881ce970f1b5418241998332042410881cc944f1c3c5c3870c8f0b289c356821b05ae0b4c4e087850da618ec31e842f04b2097417f902f050610bc0328c551c0200fc3d94e01804e044429f4c558a7607540e981ed1a4a0fe40798e228f0b289c38a86ad04360b5c1698699138218ec31e825904ba0bfc1418c5523ce437c78c841d03ca4824297897923fe03e486085390f863b248fb83e3080610141ca916d0f0a3802904c3af0752199453451ff83aa074c10883f898ab10cc20a8f190b2a2fec1fc81f918aa14ba8f3d1e9075247a4860857b24852e268f38bce970f41741f58b890bb62e1a8fbc71321ca31342ed8c58a3cf10845e14a27944e473612c863ca33f0204266516d827a0e528abc115070145562ce907f0b29426637791e69e9f47a41d483971d3748ec5d14e6f8de62ef2706d05d21321c3a609c9bd0bc226da605c403080a38024dcc3eb1d3526ce60585e1182526c64d889b90bc226ca701ce030806102c7064e039cde1014701498f92ee0eb24bcc98f22ae3d3a4bad157075e25d21d6c3ad073a0e7c4bc43ad93320eb4542497787620e841d78976a2932a8c1d28b5aa1832a741d28b50a1670fb484cc3eb171d2f1e1e78bc6944f289c31e5053833a16fa5eacbcf17aa2f0c5ae8bd6978f0fac1de8fab0e252f165e285e1178d3c8e0fb81f50729289e12e8f23144d332e15482a70536332a791c36f0a5d1e5e37887969587029405a82268fb7085c3ed4a2784360b5c0328a2715863ef40134bfb83a605e40904ac39382086c03282d304820bfc51386b70c760064216842f15861c5c377905103aa03e41d283a915162a7454983d10ba21e52561c25d17f62b0a0bcc1d102f2074a76cca9d0ade2a8a607c4150ca9289e10d82ff1382097434682d705a61b0c05280b509de13ec78584f90c7610bc02985b907f2289c76c8c0f20fe2e9276cc0b5014a0484753c2270399289e1fc8a2722a9086e4e0869500ce13d431d863d082e096412e825304361ab435882831d4e127436a83071db201ec01380b9034216ec0f9916c9db3371c2974ea78daa44e210dc21b0e2d3a9676487129c470e542974ac384ba48b45c14a3187d647fa2f5c5011585086e34a84f500ce270438a863d04b2094c10d863b082e127451886b91f7a17aa518c7150c76105c27a849d00ce1b0c0578027034216ec30a8a31228938462e392889b8f01040568dc387f60e522f5d051004e17ac0d0807b03a1329e82880b900f645522f5c0b9033a17ac2dd4c55828215a210dc0812272124c194835f0142086c8aa4c0f84ba14ba5fdd1d70cf229ba297c78f0a5d270616c86911382068c2dd83cd066a2f960ff901e958710842bd8ea293830b64348869509ea2b0c24e841706d6190412e8259138214be84c852e95870b6434a80670d22020489c849106120ca436a825904a60d7c04f80df004e067c0e849c185b21a4434a84f5093a105c320825904ba0dac3c749a980f60c1a3c7c3a924a1084e1b58212891312242664213805e1c5410944898f1e122478142138992084c4d48365005e15ac70887fc93530d9410984c90b02415a4c3c5770b02162c4d4484b8b0215dc607421389920d94959856b130e084a37cc66b187d084e956862b24be1bac017821315b249fc37c8247109614942e2881317f64a7c5e046f997062c8c5b3869d0b8a1be2109c56b005e27041098625194d2706956862b24be2f9462a89c08427068c109923900ce388c0578ac2842700bc75382130c4d365629285c510a9329e01781a303a2186426091cc8b0736542c18ca69b2b30442bc89ae994f15bc4db45a99b8e329c22e8dc2899313242d4836b1d4a14fc08b8d949d9f159481585609d4b13242d48365005e0dac7524e119e62045c10c8e112176073a75ac65d0cd22dea752c5930ff936561b287fd87623ad22d4c36b09920d943fe85a91e6216ba2d4cd950b5242ec2d78e11822e060a2d4c5a9039d365601782190b5d261e29e842b11ba261a5d5c9bd0b8e269a590c6f31875263e8ab898e928b)) (q (ReplayFast.packedGroup 6 0xa1431d863d085e227408d910b1f7a488a44ec52f0e76097c7988ec0850b14cc4ba811b07020d8c98c8285007e4bfc665889d074222324bac53312ea10c42a181170e771cec4bc49758e2a14cc90489791e62497c2978a330fb217341b5923326361bbc1d283eb1042491c551492d8b9a22ce28088838bba3d4a39dc3a912e914ce42285330c764af438a892d0e7610b4441802f06c622cc1d6492d908a14cc95e87150c7624b42168883005e0d8c4598976925b14cc95e873b8c7610cc00f8019082a1cea459c63b085a24b47de931291071ab471680430ca51cee39d86b50ca114ce42285330e2a29c44418a3f171200bc1b1892d11664c049894a3f94e214cc51f8b8986c60eb251fc88314e221142998715005e2f5408a836322ae4c440e981d525e6080c51f91450b7128fe85983f72616175c8d38b89147e20cc41d83d90f5a1fb42068c7f05da31d2441c533108a1c545388c1511060d8c49683ac97ab0d8c5ea4a718a661c545388e31108a14cc38a8883125a0d8c4bb4e318a661c5460a8a71805e0d8c5384c158a660d9445bd145116d24b608a8e4f22ae442c0298369030a18ec0208c14910716748ab836906ca2a042498e308a6714cc38a91e68a671c5429947d9a43a2d0a299c95f0a5e2114519920912f243042e593150a6600bc44187d917b224b45a787eb25d24b5c950860a8fb3220c86085cb24be176c96b8479253a08a2299cfb708f2124c5ec85250bb61f64925853297b32f645b347d98fb235f298aca33241243042e5897924be257c2979315005e220c41387ed0fd620cc968932125d3175c2ee914f17a20fac97453219bda182c2808c02a5a328cc86085cb25a14c562978ea51b8622dc83780671c45043e0ea81d1021e4c52716c63d22524c3c7168ede957f0f3c55f531f8bce16ea98ec117226d4c6e5ef866715150f0615f818b07812c9659385d116494c6608d910b24fe150a98bc42f0a854bae3568690a0cf2a0497692eb046e4bba51fd30b15d22bec5818af1147e1bb41e785010b721fb42eb9066a62b018c0135313a62640ec91153138b3a4c461b48e30a61f1ab43488ed50ca522de54088b6a61b0afc59046e795f62c0429286e6a6174c2c61085cd17dd4c2e2e585d117f920c628085cb10614c2628085cd219145668b186da9a8b34fc7248d4505e238a27b9c3f903a13d1e03391589c9f04547a34e31822a47fa716c19f021e074a6a9c5b91a973dcc97d4c1d8a1e30726a0cd411c9e354c1778e309a83350417582f11a9535066a082ed1c594c1e1f683eb15a54c161f583bea60704541135301885a18ea97fc09f015e0d6297ec1a10b754bee837849ea00302dc80052f986460ca434852e18daa45143474bd5a5c23a6c1ce8bd4a5ef0b141de4f1b81423c6a97ac19b039940060528358806700cc80052f3846e0b92650cca102c2054465652f183ea03cc0a148b7916e1a3a959c5f503f20fe40799218916f4acc01288b6a5df02dc16f52ed8d221a5435792eba0de127290fc3d107792d7619682e6947f2bc45808afb147e2d72528ca5115a1477608d85429cdf16148ee4b898e223cfc73746fd81421bf2590c6990d21278655b83a516f924b652c83a515a115fe2bf892d1f11257e377921e92871bd4590492d8afe4b241f589e117124232459c92d1286257c48988ff226222ca974cbd111de2bf2973c4f708914b562a78c8c95031a3c34a8237256529c637483af0742294c5388a7514fe29ec54083d925a94b961e98f9aa5c7123c26352e1875e0e842c08a74a5bf0d8c1fb52dd88aa33c2785c1a11e164b6e31885be93c30e6c4f04f0b8b7216ec24f81a11e1506762f9819d0b752116422863aa5af4b6c1d292d6a5b72d9455b52d796ca2df2968d0c111064b441d28b430c5e2d9a968caa90c5e2a4a95dc6ad0d1d21164228f7786ca3a961b5852e97ab2a742bd8aac908b1c54422473b86c6488c39d8c0e908b2f544228f771f22018475287b324bb01149684ea597aa4af4422c8450c7a01841298ea5085e3ef47004ea5908a18f4180807b01023a94359851b1f2210cc851c4150f652f5631e806117aa10c421790a3010e027c11c922304bd428e5ea842f0c7a018412e925c9d4b1b6c28d84eb0ca12f56422863d17aa0c0406a83590d6a0c943294bd5908a3ef431e806117aa097412a83631eee1b6c35a828125a219525eac63d1fde211431e85951f7a16742b5841d00c2020403d82530866105432886550d321ad4359828101724a7c0fc82110bae17cc0e781e501f2428c8608bd50a720fac3e1cea50f85428e3818c9b214614e2422c84505d24b5c31e825525b63ddc0308431085e046c0439271013e029406a80270db606848b1849d25754b6e96b8061108a0ba496d80d506b2021c057842d24454b6e030884505d23ddc96b863d2122095496786950db6458c043842d06d2488c78580af0d894b665eb85dd17a14b5e42282e925794b562e592c4a5a71fe43425165882a4592968c41524454b3e17292cda5661a3a302c5850c094b2e1d28aa28e070ea438152c987d62f3a963c0a301420fea962c3eb21f5294659982c517012116030884514a203540438359085a02bc91192bd9fde18f2528c8451eee1b6c7c88a510c7a095492a8ccb14b2199452b52bb8d2a366c9594a519f2218f412f82351996) (q (ReplayFast.packedGroup 6 0x5ac6cf80730b6647bc7a740738156029c2fd80a907f601840318073225a1b9c8f788c7075224ca373ca7112c224544818947125e44c445a4137843600640e2842d004e042452e821b003207142168027021218f412081991316298c0e981cf00d2131409b85950b66388c2fa83f714e22e248598e96826f08441018027083a04dc90c8e230ad63bec37387890fb62a0622286b30ca11e261a786b50db51b9e538925f0dce42cc3c483390db648f415d4789881a1eac3c482f894e3257c82b8b250b960ea41d092b524d62af2531c21b00320714216920494bb06842df909103a5066600c9225043600644c581c50c7618f45409091097e123453180b100ce3d1c0cc80b90fb60d5c52e4a63869e1ac436d498b93160062464c0a70152407c46440198436473438a801893e321841d388e692f30ec41d4884c8d1709ec75640d181a2021a058cdc30d15006600c80b1005e25e46e189b312ea388a4d9c42f0c7525e600c821b0b5e045c98b868b038a2b0a27ecefb03a902c610d80190c7610bc058903b09fa250e1b5919689fb006410d80b1207618ec217863d038a1a2c2d78e012092009c08b8f3115024bf40d0849921da17f40e681e58142021a058c63b085e18f483392ed00ca412401f804301620aec86686d50d1d006610d81c5003218ec6cd914525761c5478c802f06e905e66058e6d0816382a00cc715043607140bc8019005e13f4752897914c6370c4a18bc90b6607924a1cd4b1aa6494409e8a710aff1594114c4150c750796531821b003213f4752802f0c7a25e46a581c505ca05e45e492510afe18ec017841d1e3210cc20a91ff128626cc00f822903c926ce8ff80b304ee0fe415d817703a1250e05082171ee515fe4af857e84530ab40bb816d072a34940e841e5805e47fc07c81e51b8606d44a180b507f60fe40e8820302d6367c03989b30a721ecc3e284ff0fce184433289f104523102039cd631cca39ec6fc8e97018201ca5e4d1ef027a4acc90c821103a12e960118374964b3b8c93b44fd843600640178357069e021c531863b1b863c64219801f164a048427e8bd4964b086c0bc8019005e0d5c1a78a631b8618ec219801f0c7a0ac44a184fd8436298c1a78019005e05e41ab8dc30c763c640e28f470866007c20a8b250c7a0ac427e85bf0b723f543d94b2f87d63e2227ec5f50daa1b6427e494381721f6c09c81868aff497c5c489430afd2c965d2922f0aca4acc09e8141236d298e10d8019005e071431d8f1906e9006610d88b70c76451400c84330d1e1a5400f86af0d624b845314ac98792380a531c36b1d860aec53185af8ffa16ba531c04d010e146c53141798c763c2c10d8ccb1d4a16740bc818b0b2a15ac20e8433082a3c8c83f8e310bae085c02680e503aa13fc07c802f12be2b2492f930b0fda208440987e70f3a1f1c30593050a722f22564c6f107522cbc5928941245a2b241628b6c965f2cbc4f884011e912cbe1d48f8707d619945974f2384363c64785802f038a0dd2665c63b04360d3c785802f038a3c6421984150c7a0aac66583749e17167410d88b70c76451400c84330d1e1a5400f86af0d624b84785836b1d853c2e3ed82bb1c9e013404392f501713b062e282289c5b16142c58858958725d49028f3492f338b456180a312f13a96043909322b13a6e37889429cdf149429b4e4f82f60aea00cc019086526461f589909c6310cc00c801f253e4a0436d8f0109f645b413b86c49c5b2b0c92b89789b3709ec7fc8654999716742ca915522da31fe0ff83fa97ab02e47d681d2974b16e42df904303f202e2531c7db03a2066c05c8a5d809a0392142ce6f1d35086e142821b0a67097431e421b8436489410d85330c7610bc297873b022e3ef48858e22908b31fc183453384363a94297873b1b86045c38a8543050a086c4ba8845085e030c75280270222074c0ea81a101e6297405b834d1d76127418386db0a663f3252ecd2505060e524bad10b022e182210dc285108a14bc10d863b0c7a094c7de8975085a0dac52e8ba514c60c1a5d2d20318fe194a531c63d04a63ef431d8c1d06de3d1a52ed129252125d610d852f050a18f4129863b108a10cc20a836b0ca231fc36a830684371c5442282850e7625d4752852f1b86086c531830700ca440c6cd8a5d065a0e5409a9301004d298e297873b12ea3a9442282851b86086c1a68a5d06123bcc5318c1c94bb366c173421b843618f24bac285108a2974183830b046e3a9438a889d108a0a1439d8ea514ba0c1c8818715061614bc16991450a6625d42df8d2522d92976142884506aa0d3452e863d0e2a3bcc87f86d90c7614bc6e1873b0866007c20a8ba50fb602e479181d0974b1cec29780b507f645b45d24a638e7614bc033895917aa48bc2ca86d90f6529761428715138228cc8a2923925a207941d783a90e06298c535862f14b931fe35686b505cd307636c84cc982b07b41fc4ac383aa0744077812092f32b0c75d92788437094c10d82d30c76019486f842d004e25e40cc850f1f7530261b783f897ab13cc8d387db03a12e2658d8c09188929c681d8f0b004d28fe61586a5185925e68cf86db183a1a347e649778a1e44fa44ed0df05ce028c05b832f113925d610d914521be14cc92885b8913b146c36d478586120c2c1a682e68a671e1434742858a66) (ReplayFast.packedGroup 6 0x18f40378359048a20fc1a988b512b644a44b0806505560ac41648c8f858a0dac48a483f92b6198c4b243598022228404e80a906b244cc659424580de0044054809d0caa09ec122835f002201bc32886550daa0916122827b00c2019431e83072252019400e825f06ca25844508915116a0b141538cce858f32cc450424584f60912037c01100de0b1c8999112858f02a404e82c706b10b26669864b19910b1e0399112818334a46ba407980c20194183406f9c520044894806700c2015c032806319da20fc48189611ba6041448a8cb707ca32d46688c8f19b6335465282c7058a0b2406084dd08260784075807901363d9423e875b00de06526e9c90306ca444265bc06500c6334c6e98cb699db240c676839d114133b667682ad0c7933b648182b504b64442663c06100ca4482008c011198e33b26a2c0a9014e0fd2676c9530cbe256c6768d451c5302a405383fc9a8b0194481806107da195415782ad0606351445a4ced91420e744814cc78022254c1228cc712ca196c968895a998f254c0328cc725d61dc2663c011048a2584663836b122a0fac1b1806506d62454030801d19da0994158830699db01840328ced06a60c0a676c065116a45641628e28998f02a40538cc586d60fea659c3a511cd1dc632f895a848b02740294011a59600440538655071a34b20b5c53b086d0046676803d0152019c030805700ca0074031816b11ce0d9448a8245120604141f88ca5191e336c65a8cd101d60e242098ccd05020a2c6598cc7006208bc17780110ee2092a659c06519a2018464782ab04ae335417688b4848b254c9688f8c82d7254c032801d00c60ddc0b5836b25a224544508263048a331c65983bb19894b4613d86549f1b19cc4504dd387763362676d12912c20194669806719da1a0467a80ab01523e3480b90f91ba54b2e4ad91098cbe254a6e9c92108fa374a7c6c0ab014e019c0318f8d00c632dc03391090b8224ea95ec25722ad4986184830b24c23f12959c023212316fc84885b8a54328bc2e58a40a53f10ac29e861f25c54a4601381a922fd49e624585e90b713ee616c8fb924ef0c24935c0d50109495e12b8304a4ab0f842e787eca4a30cd4348523da47a2d4275ac48d0d1d198675a8b710cc22dd2925c66f16ad491e1d492caa47b10a45a152339f82194a917c72b009548b62628084a453040c2dc521d984e15ec62b4c1b8b02161460d5209858a0f0a8ffc6f707e20f5447851ef86a20c2a8f3c07b061546de2ac8f04a36314fc8cbc5bf235a16e28bbc4310a79262e27d898a9e4b04f42b245458b261512765d1790a463c9271dc3f1077937562938e3a92d31a7434244c18982424a41bc511098d20be4b983a112d11b7e18e826e8dbb0cbc17346838dba1ffc3418cfb0dbe20ba36ec837102e1b743874d8789d6113269ac5db1d921f54765870c9a4f1bb42e987ec836f349c0dd81b71a69349e69381bf1ba935d66ba8d0e9af334546bc81b91b0d35d66c081b91ae945ae8b58ab30cd62aea8b5c6790ce631a28acc953116a091c47350e38056438a656c15502ca059c6564c0b852a302a896c01f0869447e11f82dea21333cc2d58ceca207167c0d650e3853e012a866c0e30a39432605080b50a3940462749010a15b11e42dc4d6788ba359a848c1f90355057e0af82031aca45da833c023086920b66858cfd19fe34144168d06974b00945d24d538712354a82bc63b04c5180e301911e9feb08ec19582809fab42b40f781ce829305247e6c0a11ed13ef62788419089d3eee15780529f6f3f741594faf81da051a588c3a107522c427d6c13d030d3dce08c83809ebb3d247114f4f84fa097a577c5cf225529565788a5515dd2b5613c80b894ab01cc52a8363073a2b527a4c4430ca92bbe3378aee9e7f44243884f2d893616e2791cec305693c2e1ea87ec9d4f1e741df4ea59e06299273dc1171e6248a2736cf2d0b61399610383d5219138c65de839716f91cde16d82d1005d12060f681aa80f3104c26e803d00be07843a487410ed21dfc39b84811f5e063c03c4df984be0d9478e474f81ba00fc0ff874e9b8f1a3c1714d9f83d23fd26ccc0dd0c264a0246ec68d1b3122e606b84c1010902c605883a9015e010c1d088b906d6371a058c8dd06d602c26b1c3d1077d354e1c38e409a971e7c1de45398ba614e2665c7c522f13236327925482030f6c0804c438102133a4dfc3d7137d3106377916a983f00e47ae47b180721ec21c2c3852361302e3bc8731009600141354bfb80b632325eac5110d5a127a305c60b214e1c425e4c35304ae0af2561c6eb0fd929c678c811e8a6b174429a4a63823244da52ec3d9068210324c5c32921c5212e10485cf0c191e2642585e70f11231e942908c8f1316042c28c1e8dcf176c79f4659816602d4360421b8d223b5432c401984360064039c25b0c79006610d801900e6020412c8c4280e71c5400c922500e506660308067099d01ce4c580b100e618ea09fd18525ba33a2090c13f0aca4b9c2b140738436071400c8073085a048400d8e230b5d0486013812100c6018404e80a71d4d01ce00c9225131602c4039863a826f018c03380a71f1a347a039c0191316086c0e2819905ca04dc030806700e613320b5c397120501ce05580a700c6019c2df85fb01520fec030801b036a2fec8ff81d10db2)))) (q (q (ReplayFast.packedGroup 6 0xf740388107038d0bd681d83b91195088629188c6821f0d4c663402980220d9433a89108027043c00983b9040e237c014863c840f19d40084029821e004c12d8028821f004c1d9801080270bd4886903b05ea0ee4009810f040e1624110836500221ba403380630ce2197433b83db102e1ffc4238a55115e22a4424884d114d211e429884710b5214e0328063122e24144298897031e08146e7484780c2018c038885f108e21744878205031e348242fc06100ca215c48382051a5d211e038806700c231ec23e8851040a34e233bc87310da21ec437888110ca0f3c315847d058a41ea338c0110cee211c43d867110c5211e17a801100ce018c42d8671112a2264448884d108d216e0338063126e242c42d8949109b063c102847d1bb11976030806510d508861b280110dd2019c03292eb0d26088434c83db0de223c4008884d0cba0fac485484d87d624322c4c207021e0ee417a80110036019408e88d30b12197497588d6840f043c1dc82f5003644a4103811d0b11081e894810f05ea0ee400980110dd20d94899884d040e21b4437888110ca0b1423e83d30e2a21dc410907b0faa1b9489d420786ca0bd4033806310be29544578849114e11f40c78dd9040e1c54455485f86ca0bd4033806110be225c038889310a2243c23e8d39040e1c54484489385ea0184031818f058a348442e82070e2a224a44bc905058a247242fc36500ca018c42f890510a6063c6e782070e2a246242fc06700c2019403180711a92348c23e818f121d21361b2806100ca215c4398917115201c44838d2f040e1c5449a4589919621a446088db08fa217a087c3b905ea0044030801b00c643e4087884d10d204744678589095e225c46987cf0b39225e3378010821f019c03084cd002243e40878e2d09fe0d9417a83b900261ba433d866f112e21ec4858e6510b5225e87c80610036018c3e7811f0b3a12bc0398862895f26ac6bc410f802219ec337889700e624f2009c01300c2007c00e903b119212bc08788730b8e170c47644af919612bc2e190f9119d23b643790f910ed23262e785c9224643e449a48b5a2522262449d129127d217e033806100c6360c42f8dd9037e34aa42fc06700c2018c6c18d76907f0f7443247cf886206623b8c2410c791a6e34d89190b86245a34dc5c70b9a24d233bc011123619c444944af9196171c4604047803a011c13143b98752004217ac0a7013a089c38a82f487670ecc33483b110bd0ece1d8885a85eb00441d8867510bd0b0e1e78fe08443004443e865d10f500a600880290cea226a014c0110cee0ecc42f40118052004409b893a8023004401482210c122212110c59f0022218401489470156029c04e80610036018c0da8207044217ec2ed8d3d1bba06ec0c78d89122a0d9408e404786a60992008c2c31242011c81d893b0052251c00880ab00ce018400f806305ea111c280858f1e6214fc442912912c211f46fa8eb31ac211dc0dc8cf702ee387a17ac09d1ff90b0e014903b0156029c2fd80470052251c81d893b0b860044055801f0bb6111c2c78f310a7e418c8bb88850232240c4738c410dee0f7c4fb4047a25200a40238137815604da0dec7cf0aa1011e4b08947125e1bb405580a700ce007c031893b0bf6176c2928047124211f46fb81bd11922452023c92f0a4a176c02341bd80ce019476e847d0772398a023c57b0b96019c03084cd033213fc20e917080531c5401480a9014e3314023406f8dd623b2023c02922520dac48a83cf12c2259405580a900ce018403186c10d3a0fac6438e911abe37c402388330fda169c0de84af1276221449085bd03a2186c26640478d3a018c84e87130dea16ac499931f127500a689489650152027433c866b1142254c8e688b506ba0d044b0890312ca02ac05480a70d820ff434e83ed1ce1004617a8363058602a417a8029003a0a240378011008e0ae412d91088587256c014c0290ca10b0603380650d2d00a6008806f05ea0d8c1b2806100ca21ac0828903122a00dc054809d00ce01840328063116a35141f2869b12ca0d741a08de71c9239a46a68e6b1b620b0c16084dd082602f401491a28d370f4c34c806525d625841628e3b1f56417217ad113002201bc023869b05ea0d4c66389530ee20d6613d82ba85eb444c03792d1002222d434d911300ca256c894883f05ea25841b58915058a0d6436b846308ea397217ac95b116a444c8948961107e0ce487f8c8f002201bc47383d722260e0c145806500c60bd405e802908ee118c7158e5f1bca27c41d3837b1ec2362c0b78dac85eb18b4030806505ea351c3c3864725a520fe008895b22522584316911311ce0dac48a82c5107e1a6434288030f4e487c201806508c6392a34dd11300de02ac054809d00ca259465b88b506ba0d04968895b2252258435f869b191e394265bc06f12ca473465b4cc98dee23c265bc66b12a532d680b8692996702a4053806500c63fa249cc46323210b261af8306848b34c40dd8dd080df004415488a0802302ac0548065003a0044894806f048a0b24141836b12c2256c48a82c7226622d416286c506b1241e48382c512710d661ac86490c8e38e2164c0110592331c45a912912c209144ad806f015602a41b58915058a1b1441fc9150152029c03283fb0d4a0fac72d43599cc2192c71e42c98022) (ReplayFast.packedGroup 6 0x65494086311a2619f436680cf221d065632285b719fe1e2468481e101d214fc2cf8d1500ba0c34253850b1a26162c0a68f6f025e34043a68757032a06d48114789861a0c941938d051a1608c41c583488a17078401c86cd019e142c2c38bfa869309c43a8915c859b346427284e709c2343c68b8d110ab2345434885591e2e14fc2f386a70f12316c2bd8c2c851b1384166415b9a0a33f40f48d1703c233fc3228547046234540ad8d0b064e342419a8d19015e02a42b284430692225c6888681051a340c11c920482b70c3405181e7071609c43bc8f0d0262056c0a68f6919110d2615f86b90d210bae2398c88854301743278d0f007a02ec05280a10146027426a8c8901ba03644768d131a02342426b86cf061e0bac150834903be345c079890788b2345226ac64f0e7d0e4e1c980f502950c6606d8c890056037c68080e31a2602ec05181db02a6241c682831909aa135c11e8d111a1e0a0c1448fbd05160e0c2a3804b1ebe19c218cc0bb01b6322406f8d01120e341402e80a3121a343c485828305120a2c4128319071a342a486c0db1912038c22e8d12921700940528448920f076c18b87ba915305340a98769828633f239fc4631a1d10461e4804503fe13dc86380bb0822342406d8c890e7e1d263dd8d048e7f3b541a888a888230f240ff84111a2216dc8614411879213dc0ff90c701760cb401c805f09aa1d243b4873f1a2a3fec2ac8d0d21ae111c2088483004a241633e82e68e7f00e403281570e7e06d48738f9d0046388a137c54711fa192413748fd8ef23c341c4813084df0c7c1c4826e91ef0a2c77448ed807e036c05c48cb81c6235c689487b919621ec68a8477191123ae26b84d509b2136c6878d111a2e3464033898b112a342243dc8cb1912134c09e887b1a26135c68788dfa016235e2348d0c90f7232c644808f0132134c09e8139029a1dcc68784e310f6345a3b9c3832016361c6868645005a0e4468282990ee5234e18883171a123f1c68348cf89de21ea465c17111920e3e1c78d0a9193101468040f383ae076c0ec8cfd19fe05d42ad80f30289231e27d86c0918b33f40ba8d14918321f468046a99e021aa245ac235055a0a0a3a7c4e30e9e345a458c0d900a522be22e8459191222b677d8d149157117464448a9871a3fd2452c8a71a0e01944528c890816342419380db115233fc02d882910560e241168cfd1a0640b415882fb200122a619388a71a0e0f2469248a780ba460a452c03b02ca229c452805d00b60e0c6838f9d19fd229e3d7882b0e5600148d448a584de20a47b38001245d228e14b831f0c9a139434c82670876037432b88d508be3da468a8efb02ea340467e80cb03b60e244144639897e4042115c0cb03be08aa146c28d05d618e244dc03f01ba22660088f008e9f137426b8d111a26019c3a742e385c6341c7c2877d0f521aac33e86811a22225e2db8f1685c713dc0ff803f065a431c1e480d91a02076c67e904100f6447a115c6cb0c920a5c188822b00ba016c0048d0719fe3c4c13583c9065a0ba43be82e30f5219f4355422b862200ec4158349045608c41748d07078a3c7244ac1f309ee0114008888b208a02e4689889381b2224623a8c8891170cd4443c4031a15220667e90d51f7d21f62058d0890f7184c2fe487788163402439c86b088d21be3858d0a90db11ac68646c980221b243658d131a120c9c40d486b8abe21a63858d1680f701ec0ea486590ca33a422e8ea290cb114422b8cf88b1742142c0858b0b0a26b233bc677074e0ec45a148638e1e1bc48fb485f91de267a42ec35324ad216e1f683eb1715214e1f683eb171921264248286909b213466081591b4921360b48ca290931af415e48478282158a41fc64f21c119de4d383a9130919c60a981308b4f04f42ca45898752299a023c047061111ee273882481ff0f6c07f43e78d5a194a1dcc2150c4d0bd62e585cf13b1057e2fd81370171043e07b81aa80af35940af91728053119c75540138ba617545f540118052015c00982e9021e004400e863d04be0d941d78890821f004c014801105ea0ebc1e983b70152029c033806500c622d416283fb07d639546f185a70b563e1a014c01100ae004c1f3888722660ea4445401380ae01cc02b80290022006408782f5137e004c3e790f90c76107423d85810b0a2492009c0130767445c0084013802602a4053801f076609ec345836b07f645b21d9c01100ae00a400c810f137e0bd437483b910421e74894836b0cca0ecc4aa447b9d820ea446243b98b3e23242e3886e80af00443378056840f046c88540578022015c1d488d280af00441b183a111ed00a61dc8057040e22c41ec802912560bd40088581250a3b021d9c671115a21f4486818f2411015e008867b0cea473444d4029802216243e782f50026053405480a7013a019c0318365226604641b1835d07ea04141d980292216015c52a88a510ca11f41f2818f1bd50ece89480110cea257202bc06700ca0b1402b891f11fa11f41f28e5485eb40ec00883b320760f9c44a807305e90f9e33d801080db04548854057858a019c030805700ca018c1a0806d11d63922036c2c51c9a37846d58d431c9211ec0f080eb00da0f9c1f28c1e8ce319c41ef883e8ce321a41f088a28b13081c1d488de87730044337867512950ece3378936838f)) (q (ReplayFast.packedGroup 6 0x3da22dbc317052234240758c89002e341405a80a11de6340c1c2822d1a1607ec67e838900ee09b4456831f0c8a343c68c844d0dae014428f431781d6322406c8d01002e34143bc8f0d062e33f40aa900319fe07dc487431783f6342c07582a18b6e3222148c0eb12163222075c0171a0a0a7407580c51a0207bc0f681f119fa33fc685838b10d224d47da87531e1a00143928731127a191436f412f8dae147a075c73f10d20a84688805f002e341414e80eb1a2e04bc0eb80ad014e1af42378291009634346818005082a3bac322882b22de412418b8d0921be341a35ec05f002e3414395872f0e96385468581fb03ee33f48018cfe85431c7c78284bf1e364454847412f802e341414e80b50142023c0978d1901d6345c27184df1a1e344420c846f12b2343425f8f1b17aa1472075c0171a0a075c0fe81ff03e633f40758d0a825f023c04c80171a0a075c27381711a2e07f40ff88811a1503ae8dd8d00802f005c0758d0101b207bc41f8c8881d703ac1508165002f03ac35e874b1242342415780171a1623240f7845f1269031e06580c7011b340406c8c88802f1af43a5891901d6075c0fd81f710fa33f40748d0f011a04bc68c80172195248620584031a0207c468548419082345a43ec1d703f607dc0ff8cfd01d2464c68b46bd81d61cac35e887d19111af607589210d7a34241558d03005624f48d48d0108c607bc6878cfd0c9e023468c46bd923203ac05a80b3018e11bc8718d0d08ee118c6818d151a1e1af4327900b1a3215740468cfc923303ac13d8919191211bc686847508c624dc689493d8096032423784631a2624ee68689379dd6343a49ac1ef03da33f47b58cfe92670364460492b889a343a48cc0eb10fb036443e8d0081d703ac0f78d01050f07ec48740eb923233f4644828701d6249623b8d14919f056464446a982aa3402143cd0103e2342c0f98d17047a233c42040eb991224840628153050e346446782351a0600ac025872b0e9603ac0eb81f7002e03a409742879912054c062892103ae05c414389250002000c0158c1f1a060c5418d80eb1a121aa4683492582a6248414380c503ae249402580072201249643480371242075c06282871ec2201467f832103ee342a490c28b0142014c48b491f854e342248ec28b12330284029491785523222467cc8d1a1e244406c888b118121a60b28d0103de20fe0ac8cfc82e3139427384e11a1e345c8db8d10811b0a2c0b881f11a0202340a982a190fa32220b8cd0b02e20a8223dc8cf1a010c66395874b0ed50a8664481591a1603ac68081f310d102360fb8cff00b621f4644808d05420c6448c42a183fe345c27381f719fe016c07481d7016a02cc64480c5011a4b5423d8d0e850f0e0c05080b305023fd414382351a0e340c02e831b0ce20c641508c888ce30e1c68540eb99120aa4685838701d6346464480c503ae245c681802b1ec2012c67f872b03f21d2c68b86710a8e153c41f8d0e922f03ac68c8c89122e1cfa48dc4071a1503ae64480c501d633fc0fc88691a15245e685864f21fe233a075cd0b011a245c68784e501d5246611a8d02922f342c0468c8901d6138468889171a0600ac15183871ec1245e20c80ad0022388c685880f119f101c68440eb81d6016c0eb8387183d023605a80a1015a3224046831b06420c546838d0b1a1245340fd81f703fe340467e80e91a2e054c3548d0300560a8c025872b0e9620548ca85471a1e402c38fc46f1a191aa640783f321bd11ee02d8bfb0e3e151c016900b1a190c660f881ff1a0211ec68b42a184ea014a00bc23b1a0e08d4681801d002e0c6432782a10d52343a18cc23b1a0e08d46818547004a007400b89171a1e153c2a68d171a2a13ec78081ff063243b446780e4922f13e42274915863634641878d0905420c62488c4631911243e2028d0a9217036443b48a58c9608b406c8d01019a05540ed803f04da1de47868131025a2294205854f01d20c7c6848d1700c6346406d8f00915b08b4325826c90fb0abc43e488b81b63eea439c007025916de06c88c888bf0e1c67e40d9921e013c4858d0b0022036422f8d1703e613dc7e085b690db186c2fe445f809e242c685845f10831c2c68c445f809e117c11e8c8c88bf013c4858d0b02e30abc2db404f915a21b4445804f02b7117c687404f922213bc3a2817119fa013c0a6856b0516341400888411dd646ac68386450a8e21cc7c288fd1a12075c0ad881a9223244477d8d1508e2117c6898d0f0ca63baa488cd0d1df611ac68a488b88e2344a027c04f1a2a11c47748d1290e7004406c803f10e6222c05c490b9216243e68788af1a263be4486c45f1a29242e01f80d903e2004419880b909d6344c23888ac912f401c098488788de112420a8d0c90e707c4443484189f2036401f8065229a0cbc68580b91fa20c740f981ed19fa345c1c580e910821d4c39291b91a0616dc15882fb1e51210681b88ac8b6f100c6844195880e3402067cd190d9a136c0678645061a02dc2a385b719fa00e40f380091a0a0cac68390ef0fc21aac340870b1a22345c8628559032900260f38039071600247c08f8f0eee00341384009800e002442045b7888621ca285c05d046245bc145829500a632220cac443057e0b3468c85470c8a017418680a30abe179c2db8cfd19fe00e40f087891a12) (q (ReplayFast.packedGroup 6 0x54c22f8c1f0522104468c445f81ea117a1c7c47f01ea33f41c58231051a34240f3805d00720a840738023002a006c00b838f0f023e0416786a71a320ca40ad80b91912178e06f8d0102a6185c399447f89ee13e4420428d851a113e07b8cfe871f3dc43bb81331fce0d1a146c0f519fa079c1f182bf01ce062c35f81970b3e1af41c78d05051a344478b867d052e20b2146c0e701ea33f40f386bf032e0a8402e859f0d7a0e3c682838b0bc6345c118803900460a3422785471f1e457423f8fa4851b19141468d19112a065235ec4f709e2345c2d58d10871f017415080f519fa079c01c82bf071e026c78690ef0fc2008c01086bd1a321b5c32290c51a221b2c34086aa8daf03d467e81e70542039c011844f0a8e0e1c7c746bd8666193c35e438f80420e3c68c84e1218a344235fc0f519fa079c15f805d00720a843ac875b1ee2026c1658d050d7e0ccc2698023059a111a35fc4d301ea33f40738023002a006c010801701721af43278d1909b6344c86783491a02111c8cd8c888d7b0a2422783830a8e4572165c75d0f061d643bb823107160b2c19d80768d53116c4518d1285330a64644443f89a6039c01084f909f613d46878d171a2216ac8af8413087d185e00b8297053a34244768c888c0f005400d80170176023405c84ef1a2517967798c888b6f433c07188c0887f121c1db8904863b037418dc45b1a250c5e00b8d9f025a04cc68b85470a9a17f468a86170d510a8600d830d002a005c15083171a32008418e836f05121adc05c831b1a1e116c190cd1301ba244218bc321062d0c6e18e84111a320c8418d8d0a882300841c7c36f21950c6e00d830d002a005c18d8d1109e202e41b7894486370dbc18d4349802a006c06e8fc8863711e4150831d0042432c34742a1863a0d2468c831b1a0e0a849014349869213bc27c83859a260d5e22d8d0e86930c7418680150036008400b80b905420b9c683830f1a1223b464484d50d7e0d5c141431d9a0a0c7418bcd0b061a005c1fd82a1802a008c00d904885370c7c68c801709de234a149c31f0a9e19341a4429189b613942708d131a1e3444033881a851f34040ed876b025a342c1c18944850f079c01c808d0e56001c3d7831d06263414684888b112109be20280df1a0109b622e8d0e8007079c01c808d0002000c015812d1a063dc487f845d1a1e193c68c84db06423e020fdc4731a29056e27c801706520044476400b9a0a08b468791670ef21df43928f0d0f6a002c0ad8d170a92153c462415b9a0a343c11691670ef23c343bb84e5063e053401d80d91a02032c689808d001e34540ba80f319fa3e041c48872801f1164687400b89ca0c7c326814d00760364680843f0016003c0ad8d170196344c04684590e8e03cc68a415b829a465467e8175121904c61948f9881970364680803f0022032c0988d088197013c68781fb1a32191c272803f09da037400b801101720c340ad8d150c26366406c8d0101e6032c22a8d0d0bfa12fc2a3855b1a2233f420987b1087d07ee01f84ed01ba005c00880b902b6345430980d91a0203cc0278d0f06660cbc6828d070bfa024c3258f850a8e156c47e8cfc82b7013c0ad4131a036243a027c04f082a343409884671a2504c6027802301b2340400b813119fa157c0a58405071d04c60278415083204c406e8f6901b2049c0c14131899e3662027c4f7007e005c97384470ab234540278d05002211c468980dd15aa3ba2075c017061a0c540fd404f81d6013c68984f701b2340400b8011012604c4186831103f723b46844131a5ce191427b84470a8e157c67e81db019a342c04688a717f6341c2088cfe81d7036468084f7088e157c67e81db0a8e4b9c322809901260e2444b40cd871646cc36f409385260a5c6818ef31a11013e06c8d0109ee111c2af8cfd03b6151c9738645007e005c06e804f1a32226c6858011071602e4098832f0ea6341c3928346809f03646808cfd03b623dc1374017819a322406c8d01002e345c0ff890e802f033464480a11ef6033464480d91a02005c1438cfc802f03ac68984d9019a322406c8d01011a013c68780171a0a02d40fd81f71a160c741c580930c8a11344ac85471a22017c43c41fb802e34140668c8903f60c446848ef31a0608b467f80eb1a260364680860709b2013c68781d7016a0e24801828f0ea61d5439287e304da191422689590a8e34442d585e483f733fc02d80e901d6344c26c808d002e34140eb8389183d033607580c988ea344a049c0171a0a03ac689808d0126075c18e838b123a20a2049c0eb1a2602340278d0f002e341405a805f00b6024c6888cff083207d40fb8cfd1a1600242a38446811b0324066808c809f03ac68988ab009e33f405081fb02ea3da20fdc0eb120e344a027c0eb1a26135c00b8d0503ae013c68080cd03f6153c68b81ff03f2342c67f80e9063a0e2c02d8c1f029a054c7e68c8883f703ac689804f1a02033426b81fb1a1607dc67f829102aa2fea148c0171a0a0c4468481fb1a1603ac68984d708ba322400b8d051de6340c1478389114907ee0758d1308ba0a82027c0eb1a26135c00b8d05009e07b40f981f1191233fc68b8d0b0192153c41140eb802e341414d8317052234240758c89002e34142db8cfd03f6342c1c28ef31a0516de2db80eb1912036405081270306) (ReplayFast.packedGroup 6 0xc9c6858f850eea1dfc11880d91a020fac16786a7114e082c027400b80220364680803f002e242c68480db001e0234689809b1a32002c275881b064e0d3c28f8d0b0e16345c065861302cd002e4858d09002e004406c8d01001623b4193890e8017343c145890b1a120ac468182af1a0a005c008803f001e0234689809b1a3219248b4877d0f6a005427484ed1a22345c875881d0a8e33f40058144801f242c68482af1a0a00fc007829b063e344c68c815b06ad003e00880171216342401f800f1a32026c0ad8384801f004400b890b1a1209c447684d3055e341401d82b11a060a2c06c8d010c9245a43bb82911f02077c68b84ed01e613dc689800f1a290a4668286490d32017c46a8d1109e2195a138c90b1a120abc682828b01b234041868329064e0c8c68c8d0b1a0e19240ee88a709b6139c0b88d131a2e032c0b3c1671a2908b685c81fa8327005c0c98fc083c308f4141419381c603220c0ccfd03ce22020abc46108da24ea099ceeb1a19033686788c0818b322439f8c89018e34241948d19064e342c0628d01019a04cc0b989248267005400b886b0289033667e80c71a120c94682829d0652346432483271a160234689808b02b203342a3846f23563432098c81b0191039e1fc8cfe8137038c098408f9912023c04b809901ce004400b809b06522062073c0430e91026e6808d091236340464480e71a0a134c00b8049024e04cc2fe809b234e344426e8d0f0ab234540c0853f0b15026e00b804901d233fc04d83b7071a0ffa099cc89002e145c26a900c81cf023c04b80990f75026e04b84d30bfa376c2a3859f1ad62052024c333066a34143938d0a802b005422740398d1a1b7200ac0150092346404d8d0501ea33f40f082a10036005c1948607007223b43dd8c888073012468c81331a1e13bc18d401581ea33f404d8d0507123424116809b1a0a04cc68780f519fa005400d80170072342c07384d309ae1d3c05c90cf19121dec68040e79a12031c0248d1901ea33f40f0805b0266343c15080e7002e3e3c2a3854f0a9a345c68a84fb0c2a17f201cc22d018e012468c809b1a0a03d467e81e100b604cc68780390542005400d8021002e09c43a0882302ae064c3ab87b70a8e153c68383b71a2e10fc17380b90cfa1a346888413090e167c37e42718266343c07a8cfd002a006c00b84d309ae02e468980dd219e32243938d00845b031c0248d190136341407a8cfd03c204cc68782a101ce005c05b8335065e342c683838b07760b2c0ab819709c6135c2cf8d171a2617fc7c98f968093026c68280f519fa07840998d0f05421934272822d04e2342406386a9009232241c584111a1509c611680b70266343c04d8d050c9a03d467e81e101ce005c19183271a0e342c118878907760e2c14985470a9a207c0248d171a2a1dd404687571a2617dc0cb422d8266343c04d8d050c9a03d467e822d07120a42116c0f519fa026c6828389009304cc68784e501ea33f40f082a100b600e43a387250136341432680e7183e20a41388297045a342468180490bc90a460998d0f01ea33f407380150036005c05d808d0172344c27684e91a2e3c3c688409b8266343c07a8cfd01ce005400d8021002e026c14880bb011a031c6898d09064a3f040988819051213a468c8d17070634443238f0e8523026c18b80f519fa0a441958331064a341c6858d09070e055a148c09b00420a4218bc1331a1e00842728d1906660a461b78288813704cc32882911a26026c19881331a1e005400d801709de0c8405c429182660d5a0c9c1331a1e03d467e805b03c2039c1508f8f0a9a34542a78d17183e053401c87410eae101c0c98d01036a3f5a0abc1331a1e03d467e805b03c2039c1508f8f0a9a34542a78d17183e053401c87410eae40840da84071fae340204dcd0b0266343c00a801b002e1944199809b09a6135c05c8d13219e038c680891b1a11026e07a81330ca20ccc3038cfd03c2016c68780390542039c04d8f0d08be367c68b84fb062d04ce099815708be342a0abc291069234140ab827902660e0c01180150036005c82483fe851b13ac6894157826603d467e828d02ad1046193832d1a12341c0638295114d0a36099838300423ea47fa82811a12341c19880c71a160f94146434981ea33f41c48132868f342c8638d068523008c2248133070603d467e8021016e0a240abc3891a0904ce09984f71a2e03d467e84d303d213ac689808d01ce0a842788d1100be307c0a680a51ed2233a099c0f519fa0a840118017088e11242a3864502ae344c0998c8901b20d2406e8d0100a63da40ed828b04f2053444b8d0482670a446848023088e151c22480f519fa039c49285591a2e07a40998f0d02b2031c32280f519fa0a846058d050c9e03dc68c8cff09ce2fea148c1571a26008c22380150036005c1a380e302623f1416641578046111c07a8cfd0522345c2ac8d1505d6036402781571a010e3e68b855903f50a460468023088e151c07a8cfd0542039c0f484d905223e3a1a3c0f519fa039c011838f064a0c9c1918d051a16341c22384490a8e19141a18751068d0e3e07a8cfd0542039c00a801b002e02e447680bb01be3224680815303b6307c148c05b089d0a3602e80f519fa0a84073801b002e079c1468d09071e3414192847f1f8223b406f8c891a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5643b54077871601da062c0090146002c644828b052a0a04682404f801202ec0058c89002a005c234804b219e013a024cd0b001632240078cfd02b2002c6448007001e33f40f3800901760e1c063403b9a160124682803b018a343400a805d1a0e08ec02f8d1122b60022063c12d1ebe438a062c009001632240628d0901c611a468940c58012059c86781948127002468990cf01c611ea01dc00f19fa079c0058c89070600ec1528d088093003c1338394801f002404980e31a2601240074093801e024c687855d1a2a002c64484731a26342400480e110ed024e0058c8900121174066400f80163224007873e807709bc004400f802a005c00480a50016322401d81312016003c46580e4801f005400b8145029a052c00480bb014a027c0058c8901c61dcc68488d30626003c682403b802a005c0a28009001600ec86781888077345400582ea8013002c6448015002e036468780091a2600ec06284f71a2e077c0f48d0119fa024c09881fa818b024c0048d1301b2343c00588df1911024e01d80091a260364687800b1912024c67e81e9071d024e0048d1300930364687800b191215740fd403b8012344c0058c8911ae024c68380650012344c02480d91a1e011401d80eb1a0a0c440058c89018e00dc00b8415018a3e0402f8d1109e2431c05c8d0b065e032c0678f0481970364687805f1a2213c42fc40c58126341c03280091a26036468780450076005c0628449218e02e42238d0b065e033a062c7770016322401b803b018e01240758d050622036468784f11a22017c3a08757052a02dc0498d07002e03cc68583fd20b20e0c1db83c900ee33fc00686bd032d024e0048d1300920364687803b01d63414188800b19120a540638037002e08c445390ef0c8a1e0c2348d0d082a256481784491a22346405b8681059e0fac7bf8d0a8013012406c8d0f008a00ec0758d050622002c6448295018e005c2758009002202e41978d070126229c322846f0265024e00480d91a1e01142758017002202e419a80928013036468784eb008a002c644803b01d6341414a80c7002e032c04990c71a0e039c3228eeb1a1a00b400487b90e5e1ddc02581291ead002606c8d0f09d6039c3228449081e361c0048d111a32005c02280cb0126431c68386810092120c2538ffd02ae345c0ef80c482af157c30d8d3681cf00246888d1901b2343c2758017008a032c04990c71a0e1a040758d050462012401d83110016322414a80151f0a1dd43be877f0f6e1ea416786ab076e1b1c28e84a7090a167c0c880e681970024688805f01b2343c2758049008a00ec0758d050622002c6448295018e005c0ab88a701960d1a0abc03b01d6341418880c70012344402f800b191200dc02480d91a1e0a5400b86451dd6361c0ab8d0d1a2a00b42ae880519fa05340a98f8b1a01032e024803b01d63414188800b19120a540638037002a005c4158829000a0e0c1c58805019633f2049cd0b09d6005c0f381eb03ba33f468b8d010abe21b2004c0d91a1e25643228d190126342c06c8d0f1e0a012401d80c701d634141888547001221ac67e409381b2343c20c84eb009201140058c89007603ac68280c7002e431c6838ee112b21914049850b1a1a11b468a855d236e33f40f48d168093005c06c8d0f008a05c468c84e11a22134c01d80eb1a0a0c44063800b19120a540ad80490302342c86382cd1e0905c60b88d17007603ac6828311018e002c644829502b601240c08d0b01b2343c022889882e300ec0758d050622031c0058c89052a056c02481811a1603646878045002e136427384df1a26346468883351ee901260ad8cfd09a6036468780450076002c644801702e234640c98d1709b2137c6898d111eea256402486b51fb234020c9c1711a32056c67e80d91a1e00ec0058ffb1a1a059c6898895011d059e00584691911056e06c8d0f0016322400a801702ce056c0a2416781b2343c0058c89002a005c43d814b02b7157449241298706005400b814d02521da2098c173028903ae07583311a1603ce201803a8127024c975863881d703ac06c8d0e81d703246898043002e13ac00880b881b3002c48840c98016224201dc03b1a1103163128d00812712fc28e408d80160a62027c8a91a0100ee0058c89002e004401d804f1a0a010c0c9808d1a1e191c68c809b019102360058c8908ea0a32027c03b0022005c324864b1a32343c1948fde807700ec0058c89008a1cfa01dc00b19120aa401d8d190022002c00b808d0126341432b804f1f8a02e468380c5064e01747c28d0b0eee002c644846f08ee343468a8ffb02e2385468b409380163224049873e819705340a14093801632241928011002e04c2046c00b1912013c39f800b110e3222027c0110016322400b80b708c604c4687403b8022002c644801701360ca468980b909f209b2007c3931a15002e0058d0f063a00ea005c00b1a32056c499400b801e19246828645001600ec05181e0801f003c689800b1dd1003e00783568077002c029400f801642f4007891f001e004400b80db1f82024c682400f8022005c0078d051216342406d8fc0801f003c68b886f09ce004406c8d01002e08ac684832711d9003e00880eb01b2340400b800f012e07740ec8d0b19fe1b24171400f92660044075803f002e036c7e288ed1a0e) (ReplayFast.packedGroup 6 0x1fb214dc23d16da08244ff88f900322dfa14cd04d0b710a5e2ee860a852b429c425429391b2236c2dc848f1c450a467538820851f16e48378e2284cf17741f88f8883fb176c30541fb8bae1bc411e8b6d03f615cc8fc823d03f6151c2fa8b6d04ce1c4441c87eb109627fc41d87ad10661e7c1b58b311e6e0f3c148840d0c1a17345a0828f072a07f42fe84f3260a062c2df428f8672480c89c8acf067629ac13d828e852307ec11e8b6d04ce1c4441c87eb06d62cc41e7884b13fe20cc3cf8203041a2634982818b039e03e408b90a516990a3e5c0866516f10a1e2e58c2883f708f45b68b59050e26345c0828d0b0a07ea146c23d16da172c2e78b4d1e6227fa0fdc23d16da1ba40fd8bf5159d07ee0fd91cd24a50a1e1d88b8084e31bb482d426f822e0622136c5c9031e2152135cf05098d08ae1158b1e84cf0fac3b28b30847b1c548a1423b8e1e1484368422b87d608aa118c3db102508b66cd863a84570dac598405b80b63aaa105c1070a71070608385d3038107ee1d491d883d747d41cb83a9178107a60f48c6d0d4a31ba0f4c69d0d3e31aa0f3c48f085a133a097c4ef025d07861f080710baa3b4417c41df8d2a1a3c19786c283bb44542c685e7263e40f431c85630c4e3d8c1b5904081db15940768ece83b70f441be41ad831e0f5410283e51e961d7c1df41ab9e9a388a0cbc56d249906562e5917483271b84892869083231094099418196b22cc40b8c3eb1f3d059e212842317d9058e2e88f8882b7173443341578b8615cc2ec8f5282a720cc3cf83be82970f641e789e4828b0f841ea8ae882671bb484a4131835606c40fc85b88253339c2558ce4823b346c6e240f38f2610da075c021023d03a6051914681cf0274053822481cb046429f40d996521a12067c0ef035903360698084819704f42b284431c4503265929244818f170c2ed90f10b61031634a830909ea458205dcf15013e19bc3328c60813f3c5463486331e2a168a04cc02505be0b9419791a4812f0b6418440958d5a413a049c6b1202902462218650811f163429e408d8046047203bc0771ad20584655407782a2056464f405f86d6302202ec05d1b4e0564661405d82ca0554657405b90ca11a4678404f995a2132025c4791c3501261ef824724120b148e281bb06f900ee2c7853e806f0f8450f402d821242c2015c2d90d29005e2498694802b4a842e985cf1841003e95f8026801b48dc59c8c208017131c26780d71f0500263768d94800f32840ae816902c500161f6899080071aec36184f50d2900060078cfd000619c40018383002e3414006800f19fa002c64480071a02054c000800901760054002880f1a0600ac48a804b1a0e1cac11d874b005a03a414740058016001464440038016322400180059a12001439f4003802e3414000800f19fa00240018d0b006e341c48a8d03071a203a01bc0031a16005c682800d001e33f40058c89000e34040a980090176005411d802d19fe3d840158d0305560bec6fc40038012038c68980171a0a00340078cfd001632240038d0102a6000404c80950176000c025872b050e32c2016d0e700f642d200bc0010012027c14d80c91a2500360058916800f002444990ce800b00041898d0b061e341c18a8d19062234141c68ecc8003003c67e80090176002c6448001012e001c00290ce800f34040068d09000e002420389451a1500360008097001e33f400480bb001632240718d13000b00143a440078002025c0078cfd001202ec05280a3013a002c6448383000e34142f180010706001c682800d09fe002404f800b11d60392006c00f19fa00240058c891a26433c0718d010ef63422003c009000a16dc6894005800a343c0058c8909b2136c68b8d190c9e08b2002c00f19fa002400584d709ca138c68990cf1a32023c68b4001801a00146828001071a0a2c0058c891ea20a8c6814001801e33f40058c8902b200ec00680051a0a000400480bb0016322401b8805005a00ac0638d0c8003003c67e80090176028c0058c89002e017402d80910002001c6838cff00960f24395874b1fda04b2002c00b1912003c67e8159011a00340248005007700240078cfd03b6340486781e91a2e002c64484691a1a22bc2398d0f1ff63452002c03b1a1202340078cfd001202ec052800b191200dc7c0880523121ddc002854704d610f4322892a8093003c67e80090176002c644805d00b602446838cff233a1cca01dc00f19fa002405d800b1912037c68081db0f7500360078cfd001202ec0058c891a16079c0068d0901be34040a9803b1a0a0a746eb403b801e33f40058c890012003468480df1a02054c01d8d0b0176203c681802b00922094025800706310126145823d1f51003601d800b1912003414f8295018a340c11a8d04801b002405d800b191200dc0078cfd1a16079c0248f810eee3dc43d7872b007602940278d0d00be34141c5882900ee024c322800d08ba0d0c68785471fd5017e01d800f19fa342c0f3800b191200dc00480bb00921ebc395804f1a1a017c01580c79a0608d4004809f013a002c6448015004e105439f405f801e33f468581e70016322401b80090176012438d404f80163224016804e809300ec685800f19fa002404f800b1912005402e805f0002001c6838d110092340c11b8f471a1a0314027872b0e96)) (q (ReplayFast.packedGroup 6 0xfc05c4027807e009a367d04d0b8116f60c585bc8d9718ac364c2c501b11afe08a81ce8d7b045485846b181020c22325c08103a518d61e992f6879300fc249869505ba0f24278842d2521152e1b591d50d2113c601f9077034e41b4249883710161454278809305b61a4a1e4d07709260f2434a449d886e202a245c03f1e5a009a1facc1503a90d561ed85c910a90c8e215853c854f00fc0408309212e0d341aa90b103a60a9c287919f091a13cc245832323021e12191c02105aa305206fc0df06460d7a094c12919210f96291827087130f5427140b18d4a477a057c59f093902b6722864b1d1901162a58dbe808718d48464041879e3e6a01fc6b100820e8405883af111a00fc33788f4807f010c01f825b0571010635880b1015e02b447f836507ea244c1f2804108c60e22020c045008601046a98db88713010c020803f199a0e2465246b186d6370a355c15519751aa62a58dbc8d0b0b641e6836b03fe3d6482742678df6099a341c3d307aa27aa338c6710cce19cc63146719566197c55b460d8caa41a432845f98d1e1a54197911e89e3143c28a815e829f0f7c0a7440f81e23d02203c59107710e3620787d8871719ac5f142ad8f4a319c3358c6e854f018c8f54281a2d619bc8da867b1561082e0508fe280ab00fc11a82ad00a60a0404e805504161054711420b86c6415a02ac235055a0a041b1805480531154014414f8416041c1c54055846a0ab4140836b046a0ab47c88ef300a6037405188b50d0a097c422828107221834458840700aa0ba41c1814f081617e20a7cdff08060e34704405584be0ba4131805507063bcc4588f9108b60a9c0a78db2880f08d41568f911de6014c05188b50d0a097c42280550c1a22c4203818b0d0619c40bd84f08ce308d41568ef304c6097c30686708d07014c06e8ef3116201543418d850816363a278c1cd08b603042788d8c880f0ab43068053258e01540508ef311623e4420346a79d5e116c75b467188b60a9c73a440782f205ec20381d5021d183677982ad00a603743428699046a0a0404e8f91007e15ac1b1825f04c6415c1c885650d4e388c1b5838d1366105c2dc85d7060e0afc238860d0aee2982306c6710ade4b2430646a7807e08d4156828100a602742b5805501460294458836307221594131825f014215ac1b58e2306de060c4d98123194e16ca342c2ad00a6028c32888b48d0705ec73c840b1c41053e73a8dfd1a9e05ec0a74671978e2f42326c18f21a50fee053836507f5153e34e8682868b0cec1a28b0c8a9b1bac3768c268a9715342a7854b1d111536745854d1d2d18be31783a1073a2a8a317ca77075e2ea230dc405081636c230bc61717760ebc53e461787420e74559457d8afa0e741d78a128afb275c1d089de823b346c08e8d1d096237320a7c14f1b190a9e36782a715760ea476345718ae215f454f460d9b761534743460795760d0452c45f99b6a053c6a845f789ca077a2f2c02b09ea413a2f1c9d3074e2e0a0a8c15902a232722efc2d9060d176612b8380848b10141f18403048a35ea2dbc065239516c60fb83c7021d0de6405837920d90a0602980a3050106960d285f30b75168e1b292de8b074a342e985d11449157e24d86968ab741241fb4549821e0cac056831b2445040608085cf20d514e62a4854b1b7114c67c184cc8a431a6484d451f8de6176c38845178076163c18a92750a17105429e45078bde211a203cd711ade101c6b644f18bbe277c1a28a4e89db20f444244e985a61a4a273c023024512164c1848489cb1ae434744e38ba6063c29284e19cda0efa26fcb0f140a041c5c244db8a0e27b226cc3eb0e85135e126802689ab3c6409144d381520fea05ec0bd11d1121e7738562890b2ccc1d3899e89034b0c5b7447f9f560b2a23dc8210f3a0b2a236cd270fce1bb421085010af604cc30881bf228111962e589f888bf0824577445394be2e0a227c96717b60ec4501443f956610461d28b76881f0ea48e443ff9096429c6f643bb98b237b462d4295852a42821c7c5e7071d0e4e5889234871f16ec820856287171f341be4387a41e2dd21c2c55b208216ea1a3c34706af0ea44c4434f831641ca1a4c3eb1ac50d1e4e583a716ed0d0e11f92030dba194a198d1ad0902189a195c0f703610c9e29385e10aa10c861e887ec863f17742808bf083830f7c0e042878ade0a1a18ec6f525490c6e24792b28633171c6ea431787ba4712097c0e3025d0c562c78f24862713d446e41cb83960332187c1f51ea9035e06b922c861b00fc7a042fb8dda20c211bc23711390bae64d924285c71c1429842cf8dde496a166c6ef252d0b2e1e79304855325e44f842a5930e160a151c60125310a862e2862e853f171488e40598cfa016214dc66f155d0a4e20a8542851f3c148d584cc851b4ad4954423d80463f340a1422b882e130c21a405b80b62194230845908a6339a02dc05b045611b42328cee84573a742398ce280b7016c74f41fb823200ea0c0c23d16da2e040fd81810bb62d8c1d08b1f11b2236c337828f16e506065c086ff17020a6c11e8b6d03022d64115860d051a2912115cb810de21f9476483a104561c420c0c181170207ec11e8b6d0b9a170c1d08b4116c60a4c58f41818a8e2e0414d823d16da18343f283a11d922c7c1b5818085370a6c903429d8b9a) (q (ReplayFast.packedGroup 6 0x20942c282090b9e420401d8ba681ef21dc07b887b045a19ec33a883104b6225e1d08a8291270e84142487781ee08b433a81ea84e3174c13848318c7a21ea07bc87b045a03dc3c7d1cd0a661e3a07bc87b0c7a03dc116928b04b6137e33d8f2e81ef1bfc07b414f8ba6172c4ed40f790f618f407b825b003208b42be83db045a21ec00c863d01ee096c2be85d30c7610740a78ac10c5d053e43d822d0c7a03dc12d887681ef1bfc38a80f710f6006431e82410c7608b43c781c5045a032420e80110e9e4c0458885010dd22c441d084db029e083c55e40f78dfe21ec43781c50e2a006431e82410c761074116889309be1a6407b83a1112a26fc846852307522c5207bc63d0c76024432980f71062203c25f86da89bf1ba41d084de912726fc76092b489bf224c26f88958ba6258a449c181029e284226fc4df11262af40a789e291270f4c162908d0dca23ca26fcb0f15a6137c1ee813281ef0dd407b85be912319d45e6488d8aee1604606487b8cde08b433a8bcd10f6221e43c866f045a185c1b2834310b92206337822d10fb0e841d8899287472ee41d189c890f721e41b2822d0cea19bc42d8bcd074208b43378add173e2edc5c5887b0e2a2eba43dc6e90b9623ba43cc66f0aa708b42a9487780221836306887388861cc2437c22d0f1d08d611a828290db03440ea486b814a0d72151c2a315e6171457f485586520aea420c74903a9159632a84151d59119623289f30b9e2d1a1abc42f128508b633a822d07520d5c42a422984f608a432a435790820d5c13d86550aca08a6114868a90d33b2418e48678452219242ac66506c62dea422c63b06de47340e2874306d617e22b2c84106ae159412d822d10aa19d4332884490ab09ec7a4836f10a92196128802690ab00440e28026909b004441448478bae42b2422c3a916f515d633d86750cca2ad22b8c5710ae921061ab8841045a14cc1d491d690830d8c7f78564907f42fc793422d8e2a08b241ec757226d004e3328012906f1ba433d866514ae27741078a90902b1c6c18343f382720fcc1ca4611a0660e52116c357002220a4116431f841230c213fc20910961844845831e845b0d5c116827f00320d8c40a4831886618ea40aca1d0cca0ea440a8b4b167e27f42368b6a905b17f497d85b88c6318c4081474b9e363d1237ec0d70db5193e00885508acb18f41ab4551a602009a28ac82b0c7506160c288b103050e4628a850f017108de33d8665155508b61ab8011105208dc1ab80190c7618f413f8391045a0d8c39d4391802220a42198595082a195402a8eff0722061213fc82d06ad097e05280b5044908de1ab863b002220b411b88290c9d08de1ab8011105204f42a88357105a2a0431d863d003200445f3908f08664aec7a4809108860dac11b827f00aa15948aa836309aa097c0bf81f30dfa1d2c183482d8c760044415c42d128520a64d989428c9f10cc2ce8f490c9e0242412c3d907b6279a411c96f134601c44be481f87d64a2240ac3db102920762e88a22903711f494d48198cde314a1efcc4718bd09c61ef810704e10d5e332866f06ae0ea41b18b70902b0d8c4fe480b8baa2fa2279c5bb09e6465a349cdc70d25201677481868fcb172c2e88a8e8fc7028479d47e1999620ca2baca950aea2a621abc36306ad1f6e29f853d08561d5a3dac5fd03f216fa0a5c3db02950d5e1ab83af075219bc533464f8c9e0e442b2435786ae154613d80110ea50d5e3da87150aa20d8c1ab4551875215443da87db06c60f8c951924b0fc219bc5b447e186de17742ba8f9f10721fac4258931002219bc0ad8b3d06da1f8222fc3db08bd0d5e33783568fc3045c00745518cde15423edc27b00224b441ca865309f204e435a80b90eaa01341ac455186c609ec2a844658ba611923ecce2f05f115461d48b690aa22d5a137c21904dd1ed633787b48f9b03bc0d840438ba6010a2a8c5230bba15d437886550ca610ec34c85511f46326a021c5230085193608980268aab17243264127824e15523ddc3290ca5044608880268f730ea45ab47b58cea0ea41b18b748f6317747d947af87522dc23d4c3db1a4d1b9e248800a82a70f541f886e7031e054a3d2c5e70ac51e4e1e98ac28f130d4c1824785810207423c1c5d7117d1e062ed917a83bb42240ee477d831e17243be477f9fea194a0c9c2bf03251df6410879d1f351ae610c81cf061e060a256c6b70d7202e218bc62b0f421e8c3f9878b0ffe09a418b84ad0d1116b60c785270b591dee2e688ee8b5b16b463d477988f216fa3bbc0a320711dd61a5877386a202e23b5d2bf0e6112c60518ef48953029405a821e825304740ac8129192a12a42588c9287eb0fd40e94769974a10d23b2c2930ca91d7e4ea85b88ebb0ae480982b48eb74bc47ea440f83ee479201fc03f081d16de01f85b68a2f00fc28b4759807e3d0226bc03f09ad1d5e01f92748ab700fc2ad41ab807e06aa3aac03f15f1032e01f80ca8ea700fc7ae4093807e024a3a8c03f1ee9026e01f809a801f00fc007415f807e057a3a7c03f14911d2e01f898a8e9300fc3ed4743807e3d1a39fc03f1c011cce01f927e873300fc1cc4731807e488a397c03f1fe11cae01f90488e4f00fc8bf4725807e482a38fc03f218d1c6e01f8fc28dfb00fc6d046fb807e414236fc03f20891b5e01f8ede8173) (ReplayFast.packedGroup 6 0x260e66c845119b925f603384170e61181630289c30a0626824adcf0512b525e62658b97025226624b2cc67149a2f844b28c4e823b04745128bc315e22fe4162818f1b39259e4e9866b13951aae8c786ab02aa463465449658dd6225a302c5010a1226922bcc6050af1258e157865492c3019c2488730865f10e421b8417234a1a54197836505bd25763a186948ea3147427787510d2d256e87086968bd73ae46038c2f0bd63172189c313092249da4aacceb234233ca4a9c32f05bd19a64b8896f0cd225ca001c0030d21252e8a2869492933a8c23a8ce8928f438420d4941985a1084602493f93a2273c33489c6927b169431d493b949a30b45f084e3189d24e680c907c8b53056449c85a88d571aac2d4493988d2115c6e5416182c205646b34937987e1784628493588561cc22bcc5790b0e15cc4db4579938a15e461a493388621462498ca9308fa2aa2495cbcb058a2bda492c66b184d24861628afa923f174c2e28a3a8713291c5ee8389189523a62808c0682d705ac011811e9113222429d88e8923b40641c047a58b2204f43d2491b91a6105c2df491986d60c6c4a1425f84be281c2e38a0a91bb3cc446e490b8bce242c81e491794122e145cd818f0595245656b85cb15b5244e08c908292231c1c3d392e485930194030809d01520b2210bc25d24ca44cc39841dd83ba023a03dc21700f5243e2c7853c921b4734297404780ca01840238306921741342b04907819a0622482d1350e36479c05c48ff80321c5a35ec2190d7923f608c88e88d3740ec34d48f9840e04643b548f78ba22bb247acb270b962caa476c09d01520d72475c1c5136620f2474d133262e1cc246fc4170b71237610c81170b262cda469d2db0b751cce39988d291b7167476740dfa12e037c35848d99e06040a46bcc990e86467a469c261209521de2c6887691470d4c4514325864a0a22468c3db079e2812451c30506163b0c7db47bb914626fa338c3250f7509be2c9826e85370a6c33848cf8b1a158a193c6f5064d1cce39991dc880f17bc203454d8dd21532062c0c50d210bee21082fa838f17540e347fd8ffa38c2462c8c51615232e2e8923091933a5439548c58b024aaa1eac3d507c20f4c50b43d595ce0f544f448c18c9a14fa399c2070e6522fe13c834b056515de1d085810aee2e6245ac07f23dd13ce358909706960b9a24fd197093e02d484f84f2916309e4457c34b056922b61d0881c87f702a41fd48ab840e1cc421591dc915319343978380914f008c2218ece914b110c32745f1982e172c2f848a3805e15d244ec699254d226e1eb8aca8fcb1964463876086c31f9454c85cd15190c06180836091333ebc29f426d8a4e1784136489787aa1df244ac4ef0d81221e1fb8223040122060fa81c902fd21fe0d385be9093212415d480b87b20f3c57242f585ea202a0a7c3a1029d202e4058a2890f308b41d083b1132920de4a08b470ba22cea40ec81d172a17445ce481d8b9a172c5c84819833a4bf43b0464f86d23b3a2bac3d707b22afa11bc3a1046e173c2ea8b9487bf22545ce85cf14110bd62e985d1144108de50385cd1419053e0a78b910baa28220a7c5d30ba2281a07bc14f05ea2a62009c01301ee21e405d80730ae9004e43c80f7046e004c332866f045a006443e4237845a00dc299829a806f217412b83531e45004e0098879002221fc4d987308027199407b864f006e004c40e8a2a806f193c43c823707be01cc332867b01ee1ba454d8a5713ba2a4441b8881084200dc760908d08f22a9c291903d15410f7e11b864f0cca19bc07b86e91846290c5828bff0b0210841f08bff006e423423c83df0a4640f461b423781ee193c40c887900e6199433d80f7153608dc4ee8a91110211b240cc6650cde308c5218b0517fe20641f0846c9103295c1f089dc8c9f21fc43c80110c7a095432780230e6121fe332866f01ee08b443ec3a1176920de238846b106d21ee210813290f3199407b882d845a1ff61d48b1c8ebf175c3af46ff8b1a14f40d7c42f0e5503de37f80f7035e19d433d8011105a1ff433a81af045a07aa416c22d112d209612d91568ffb3bb483e878f885e0d9c32646ff8cde06bc33a822d179906be0d7822d0f1e1bfa37ec3010df91bfe44381ae8bfb24e48748ce308ce33ba2f9c58f064612be3ab803a835f1c540d7425f8baa17245c941af8dfe209407b89b300221cc40d7822d0ff906be41280f713660044468882501ee18ec20e92250c7a006433d822d0dd206bc12d83a104bd09fe0fc85fc84bf29ec52989d710fe29ca0d7c3a10022209411683f7003218ec07b9225011210744d9867b0dd212bc41681c50be61d5c43c827f016a097c0d783e9260e032443f8b1084ff08b4412801901ee489443c85f30de221ec34c80c90b9e289c853827e90f703dc4d984470ca121e61d489ec8be718ec2f986b310f216e427b865090f34134328482d8752296a2f9d087105912be11680110c764894044863d1366163c540908710f200fc11c837501ea158c195921903e612bc26d410f8b7216fc2f9810e90f3465c01d482d8b7216fc0fc882c90ef44548e7844301d9209638a88250cde08b443e80f70cde3cc41d0802f045a216c56e8bb7175e2e9c5c583d91f3e0b14418cd4b1065209638a8879110208b407b866f02320e843748a0f175e)))) (q (q (ReplayFast.packedGroup 6 0x51c098811d0c421c541fb81ad2166259c03bc15100ee058465241ad8cde19d41d1411d87ee015c00283e912e619bc4b740b180ba188c02e87150161044e38a805c816314ec776837f00ba16347d7853b02261cc4058811d232e106430f8448823b2e840d8861f002625247d7844908320af45af84cd12f204742d640b186ce1cc42c68faf0a76168c05881ad01c60af20d9cbab0742097a0d6d0c90a3a02dc16f87508163273c224405d816202741b283fb1ed240ec08280ab014e088c2fd81ad0d2e01741f59105121106b6427885910a2210c0a9885682cb0414030806300ae00141f48842821f27548cb40b18dce0d94058810f035a0fdc11181651ed2036c2c5817882cb0fdc009858b03660fdc11190b319be059470541b3800a162c00a897f133e274464188ee835b02c42ce41678dd619ac40b81670fea09a2058c365016214fc08987170162043c11181ad1dca0aac12d872f064609140d942ab9dca221a122cf1b0286013a0d6c0b1021e0fdc0d687311ed2036c05086cd0226050c32792190832465a0d9c01323e60a620d6c11301f20fdc00982230e620e1419191f3053242cc02792f1205616ec3018bd7188a2ecc0d68a4081631c5c0878013044602c412d8731004606cc95f808923e60a641228f1b02863b9402b42458b36096c1228f691de6015436d8f4922c50916111824500ad0a66009800512fe267c4e589d10dd623ba122c59b07ee088c978824505563d2442983b083670dfc058c3f70e2e043c009822307020da407c853b06ce1cc43218ba10b3606cc7b48fdd01ba036c05180a109a2050c81f90b313260a2414c897f139627444e68d3f0de602c214cc0130d560e7c20c829908a2293450d8a3b142627ac6998a2488a311446ab89c688a32f0c5cb81ad17f10e7e1cf89c308a2271e7548d549387381c0aa8db893271cc404884430d3215a42eb899312fe267c69f8bc693271aac22d84671cf91aae6dd81551c1106ce1c0853b0c86221c0d98b5f057906ce2cd83f70026088c26890b303661a5c06089cb088642e414c865f0d55221e36c82bc870b1e3c29e41b3870a15740d9841a8eab028c144410f821e1b9e12b85a917921c5a34bc69702ca055465246979b46056465c45a99ed23f7406d830a821f043c2d1c36508af1cc404c89c288930fdc06085a9000908de224902f12b202dc349410f8eaa093c087859d0b1608dc37388870e62088c011811f06ca168c966845709361a5a443c755021e167411b824f0e620d9496684190c9d1b9e07a83650e62051c4e7864e846f088c3aa825b021e093c1978519046e4064302c58b0b3a0d942d18457000a181222bc0571de605e211bc59d0e6208f422b410f8eaa096c398810f0dce221c7b48ef301ba25141b2823690f31bac41042378db61ab434c814b09c6214c43c8993138e08dc8f949c7958620cc431499393960e844c9487990f22b34111839f10c620cc3f6820518f9214e429865f10b5221e1b287310046088c27189c7028e221a373c42b0dcd271e0878755049e1cc4011822309c606c4966897d092e124420c808906fe256c78d89d29363106c06084970a3519a63a192cc821f1d54398810f06ca096c11183f70cd23bcc2bc859b02f119a62718023028e088c4d892bf00ae022433444e38046138a4d8c023028e088c4e3888787ee15e42cd804f0d2f0014443410f8eaa093c12d8365021d136605980a106b9043e398802304460dfc95f808909b2043c33480571ed2028c05080a505be17ec34b410f8936043a334c00507ee088c0d883e90cd1136639892bf0112008c0a192f1016602841ae824587ee088c12283b187d220bc1cfc3b1073e284a122c24509b1256e1fb800109b203023aac3810eaa4062443c5f513623a5a302c5190b3a162c3028e928eab0e04078836506ce19344e381b10e2e17e424b849112b63ebc2fa88870eaa0fdc2cd86cc92b70d942fc8eef070203c44e980a112b5274e0a185fb0ad1256e1c08f690a3617f2366c2230af205e230dc6cd02aa186a366cdfb1c1e1b3470446978ad2106422186c30d2d113622692ef12b5273e20c85f8931326243ae45ad93a225cc4db89bd133e272c4d385ad12fd271e24d919687130e2461349c393221cc24d6cc5b0bba30f24b6c31b026e009a271c49b212104ae6178a4f18a2138c5f14129826630445178c1904da2f3a08ec11d025204ac5f94145828a25cc60989bd135e138c4cf496b92d6174c2e2896c935707fc51c49a5984a36bc62449a38932410a4cecc4d1b5e30aa355cc4d139a1aac62c4997961a31bc5f18c5d178244c4617497192e2265c8ff899c8947128c22b491187a62442355c5db00b916a62d486aa93432c1c3358b0c932b0e2c5ee499189221a52341d0fb18c505163418145143524ee5238c4b17ba225c5dd43d587aa27d449d496586fe0af24a4c965177d15862b085688bfb17f44a487b2931b10e42fe456182de15824c1c3690285128e85184368533156414c41b38366008c25149498a7629c223bc7b31ff2115e4a4847708d611c4673413f827e46148c340c1818206de4c1845708d23a1a060ce8119ae117473e40018182322c22b81b7000226340dc8d72931b35fc22b8d809317081c49a4989864a0af24c3cf3d087125264a4846708de33e23bfc6ad0efe4baa4c2c6ad0435) (ReplayFast.packedGroup 6 0x6ee12d8439261e093c966912912b21cc424b819109723a0c2338e928367027c12d871700264c3c337866510f9064628d86d9014601344244149928206b410d892a82631a544a9868e813f027c1b380030702042c07c80ed02960fdc0a4863d0a9a04c400a90b303760b940b281b312da0f540b581910e0e2314142857b0f4e462c5eb41b38872022410d8e331aaa3a0c0d98e52843710842128c00837742cc2a6810b07ee4b3408f81451dde1d0c49d81ad1cfa3a0c23085b31f9e335a0d6c423084a2fba098c63d07ee004c966811f028a3bbc3a181311126055674484551d05052604f836700060e0408580f901da052403990b307ee15340d6899705ca06ec4b68154837714640448eb91c6a3a4c6ac8e5703670bbc46241ad8a9a42cc1fb811f028a10e428c893b0bd638d431b8e808293052c009811f0292051450e8893023905868988c66828b4244033849b0e61027e2b5836700060e0408580f901da052c2ca809f0c7a15340a28015216605844b6811f07aa05940c8816b97ba23bc5834165835a2bea0b0c00301da0e041b38595013e18f40a290b3002a15340bd80f902960fdc21c87070f4e05840b281b3031605ac2ac86ce83670efc5eb8101143505ae44380c082cb0d9c00183f7070205ec0768595013e18f40a290b3087205840a5854d002a204c3e387ed106615ac07c83d5110e03040b2844302d30044398416590c61a944ce4161a59a4c3c89489590e6215844d8849b1e2105160bd810b07ee004c966930f023e44a44ac87430e62158424d8f11026226c204fc073000603b41c080f902160d9c0bd814521660fdc2a6809f12da047c4cb81558cd624ea04fc595070205ec21c85190182027c22182bd11da1cc20a2c013023e05140a4c6410e8617e20a2c519143a004c2ca856b02960fdc21c811d026203042ac8137091504c6337885a823f25842fc411d8dd2204c3e3866f0cea2692076c14b07ee000c08c8f73049e0da407690b301ce22a495f811d011247cc195803b171217d46428def1b2635740dd8a35251228ea08ed2bf09c6424424a91d281cf039c276410f8376293a076c00302323dcc12780130e2e4b344be854281d71e5c47840db80aa1952058c2091389017662c85dd1875000e02e80b11ed23f743a280a1128a0374001862701da24741b2824f04ae096c38a80db08720cbc21b831b0911036e1b280eb01b60012076c05d01621d147b480dd0006189c05280a1013a03b41bf853e81db0e041b28369070a1cc429e832324ba043c76785fe800702c47b480a10006247402a825b01ba25147ee874501da0172089c45b08aa3a02076c0ed0e2a0012076c3650b321c5407580ed09a210dc7a480ba81db10e406dc0e901b503ae07a814281b71aac2338db702aa3812001c365000500160768966800702c47b48fdd01b6000c12b830a8007017438a80b11ed20274398800307020a4c98b80550caa02ea001c0b11ed203747ee809d0e62028481f805d0b1a052406d87450a760dfc31f80a50b1a14ec89e80a3128a447c07586150b7604c434a8f05000a052c2c686150b76128408e800304361bac34c81b30cd625c2075c0a50a7644f407c8945014603ac20c9197202e1a5400990b30d56186c2288a4e81d714ec4a280e9073e1aaa058c3650162029c04e821f020a03ac027884f07422182075c0b1003e02ac00d83f7014e027410f8165023e01742c684470a760414033806102261124267851c816302c40b0816907021cc41b4825b049e03ac058805d02d610e41978f6d0e2a0c6c0098ecf048a42cc003814482d705a41c0873101d602c402e871504b60fdc1228007000a097c152816a84bf229405d424586d2050c0a380b309b2229442441ef9d1e39643408e98835b30b44778bce82d73a0c2378cde82d302c480c40eb816203ac0b0d0190bb103ae02e862301d505760f7898281d703ac1b48381049e009c12d80b100ba16640b0855d0286057405980b5065e1c5426c9211109105861fb8057000a0584195896b02d2168c14c416981120fa441741618bce40f420c856882bb4bc42ae814301423e0c30f895a823b208c4da896f133626ec63a826c81d702c449c80b102d603ac02e861f09a22d7c4b240eb816215341fb8ef701d6004c85985830d2e274442f897e81d702c477b85990ad6017438a80eb01f2052c08e931f0bce03bc245411d87ee03a434b896b01da26bc43d89a681db19d433789c881d3216c33790b2816302c412b85d906ce1934074853d0646497407684a9019a0c2c81287b281db0174058871501d2176429e925d01da22640278257070a0d9c326832306d21d0c08e801312cd047634787b301ae432404d830a81d302c41b3805d04ae262431187150bb216347d7888907ee03a400990b30d2e259a074c257117e17642c68faf0a760d9c326836907ee138c0d8861f0c2a112410082bd08821dca058c0b10a7e02c429e89350f1e10d40878ff7082a105c08e80e91ec60b7c0b0869500260fdc2d690b302ba36f40ac8cde82c33d8c08784870bf905760ae8169194905467498cdf08ba3a2208ec05d016214f449a878f086a105c7fb810f023a22640278715017604c434a84e505bd04c600985ac823b0174047893510ee1c5405d40b180ba163405883810a86093c12d83690e621d0c49a84150112)) (q (ReplayFast.packedGroup 6 0xca41ae41298002043c79e8519005201cc21c410f80021824398810f04ae412c2ce410f821e1c5c0118025000216742cd811b23ba04a433492710ad2458c0fc8087044e0752087c71701821a6495d86b3021d04a60ae814303ca0752087c001002642cc1fb859d0b36006408d904b0caa1d6c02a85690bae04ac03b89d112fe267c4e582c51eb503a6074833310a903a6361886b10910306000810f022a019c398841709ea0304014851b1d7601340c440c18002019c398841723ba1654000810f022a4af441280670e62105c27a83f701d204a4060812ba1263aec0ea412981a205f40ba81cd234e15a206dc0db1319043e0338731021e105c27a80290a36037409f411d8d1a0b92087c00100ce1cc420b91dd0b2e00040338731082e477401188da81d7306c90e40bd8ade309a04dc477219a0aea01ac3d907b627aa014c4b9005100061b28000805300a4751845b1d3d000e071835c800300048e68002806320cc388401b81ca0b9c05180b3016e0214930400380361c5405d80030002095c7b9854d003600c438a91350e620c6c01a80131276043c8598549116a17641b4836707ee02f404d80eb01da0d0c18240ed9116194a075c715117e0b9c18480eb09460e643128187027625240f780ed0ade1be2076c925185d03ae78b87431172030204dc6590dba0c141a5809b0d8211044b187b2817b153418d8013127642cc89a80f907ee15ac2c8861f02f603ac45f80b9088206dc094866b143100d6001800104ae006c01891350e621c541b385d912c2469401a81df01ce13ec286817b02ee189a01ac0030002095c7b985d901f2006c01891350e6203a48d286991322258418d8549116a15341fb84ad042a03b408780bd057a05b410085d70bde186408e841d006a28b43e18536817b043c12b91350e62469438a80e90d3226444b0831b0a9a0ce417e84cf099a10747b684ff0c324a4c05e40ed87ee1764075821504ae3dcc076816d040217bc30c84cd05fa15dc0bc40ed842a05341458187027603b417e82bc81db0ba41fb85771ab6446c39c8cde81d7085430a816f040100c600d8715006102f601a8a2d0a6e1f243e58729104e1b4450c4035942a03aa018c0010006095c7b983f7087203a401a8013021602ec1b38257029a0ddc32292211c660ba4145834b24d60b9c6aa8e53006208bc125876d0ede3d9c3968f85017a38fc4458cd6806b000c00082571ee6176400d865d0e6203b405d92210f9a00d4074843907ee0d44095868f0832125c4b1851d018104ae1a880e501d210e41fb83130d6e12b420d851d042a3b3415c817b0772175c1c481ad025610247024035a44200d434780bf8832194201ad26b06a2039407484390c020ba41fb814d06261adc256841b0a3a075c10a84071d9a0ae40bd85771d06356c71b911b1c1600d405f40e5a4ee0c1200dc0010bb2000c12b8f7306ce0fdc072801b0e2e0d4c42e80e9029e004c90182e702960acc059817b02da48620a7c961257600da0a5c5950b6617d45c48e96825719ac095411d8836132c76682fd0569042e0d6821b184d03960008257244e1c5a000c0010e2a039204fc0132166027a072c0730006039408f80130002298c2a690b3021e042c04f410f821e0c6c398892f0ba62212087c91f18321724517410b94c6004c859854d055a0e2c47789a081cb01cc072885b0006000453182f50a9a042c009809e8217000c072800114c604742a6814b11222f745dd8a470efa312a076c4e30e61039605d800301120004531814b01ca004c2c186eb0026204c3f990b307ee10e40d68d5501da090486c82ac81db38cc5d08e5305de2682072c00301da03940a7800301da039421c810b023a043a0a2d1290e6104761b48144821f090400180890002052c1fb816b03220474195821f0b0210946aa8d911bd219ac087411d8482059c37286eb10261f1c07c92730489042e076800300020394375814b070203e4085814510261f1c08e8191043e160421285370a4a28b40d98bac843f064437587070f4e087c48b42458cde052210fc7070f4e1bdc7c481b3178a0e840208c19031e28ba0d9c6f71f1223c42eb869925260b0443941918dd61c1c3d390b30b020e8448b411d8872052c1fb811d216606b474140ed8002000c2c980ed029f053c2c140ed800600042c9856b029603b4120816b8cde059c0d686e5211a05263358c2e81db000c00085930b2215ac375814b070203e40858145023a06b409440e7857a0c9415c409f82d6319a000c09f04b6093c12080ed029606cc85981910002039c00dc96d0636006c39840e7802a15341ea881312761fcc90b8c21174630645e78153145d000604f824f03220b940d990b301da096c1fb843901ce052400085b282933a0c0a48e5881cf03b42ca8001829603b404f824104b606cc00a90b30322153440987f3043e0fdc000873106fe039a10fc54d043e1a0c633421f835a06ee32f90d918d500060d9814b01da027c12d854d002a204c3f9808908720644859824107ee3d24221805501820dfc3a58f1b207e0594000821b148e436452641918e2e027c127821f036642cc0768717013e0fdc00181bb036603b404f825b0a9a022421c8717261e42cc12783f700064b3489489590e62008c24d8497036224ec0c881ad0cbe03046aa8a4b02fa3aa210fc9612599) (q (ReplayFast.packedGroup 6 0x8be1e7847a82030f6c0804227a216210210fc247062d086e1e2854a842b347c245420d816e17da105c6f5052d081607783308403018c39541ef86ae14f20f2c7430b7106661d4819883af14f42a187570b3507368d8853f0a7a105c24f41b78312169c0bf41b38b1e04f490c413b82f604ea0d6d1651e4906662c28b54818b0b64062419188f21a6434741879fb607520c1cf05130905de1f8818f09c1054e51a8bd102a62ea20b7c2d7018905b61a2860682d7163c2a0416993be2a4c0388a5882cf17342e58aea82cb0e745de416180021cca0aec15d1476171c512415d8baa17245fc415995fa01c45f9415598ae0824523414b8ae22ab4551856d1539051e1ce8a9c828b293c2e78c5c8287208476482ea82630cd406841298dd63c22002c00518cd047e02a82af1a8103b632f8c5881cf0f6c1e78a1a81b71b4c26640d19a4a31fc2dd400186c60002060c4fb03bd02c6247800a813f3b1404ec2bf002d02664ea91b080fb08141068a4080ef3de429e40738ba228da02bc699229501461e78be0809f175c830403984ea0ada01bc0b112e5007e4ac8237000f0094966400597ba0b145834001806e1c541b28001006e007c3989119013a001c00980051ed2041435d83f7216607a44308dc102b2338200fc025000a000405d825b104a007a003c005006e000400392bd022a455c10c811f0181001e000800522521cc402780390936095c2d1837f04b601441b3844d0252001c4c3855f0296437c76a82ba80a300048948037028600e48ab804f800a0d9c00f403986fe095c1b483f50b4649c404380a107f1007e073875d0eaa3da2003c039000b0d941fb803700a200041b48005104a4af408a91572232086439881d5039e42ec0bf818300aa03443298655023e026403e84150026196485983f90b72184c156899513420b1472984671cad00160b4836900a2051c027838104b6007c14982a50b32001400382b10e8a036a00fc04f0702096c01b80510002194432a833300aa007c32c88c724de16e403b401f8702195402a86510666007c1b481470d6e1bec02b8004809f007c1b48051028e0d9c01b800102360dfc039841508823bb415285990eba001486582790df6036c076804e80e701cc32886550666027c0008895217e0d9c1bf8f69023642fc15e812b0262263204fc6510caa0ccc1bf80010236007c1b4805106ce00dc35b86fb013d036e1fb8178813f18f40a38599000a013c2d48f6901ba3b544ae802880ef000400990b3070209042ec8369028e007c1fb803707f2073c93886250ed606dc03b82a5127e26bc4e58ac5137901461b280370002050c04f8169000200dc1b48091088622947a483330fca036c039805081b7007c2d184910c3e467a028c8a50886436c30f898d01b6185402885a90296082c2b44143a07640f42f3873108324a4c40c40e9985e1714628409f822a164435c403786ca00da04dc0b724c500e60528f6901d100de000809f0e2e00e4000809b028621741a180368287000438b80190072026c00990b3003e00941fb82e5028a1054328814302ba058472d865f027e05545ef4143823614fc49a814b02ca050c90a86eb0cbe2c246358c590ef6300a0b2ce8d08c633820a5c0d109f9051601282e500260fdc8ee8eed216605740a581450122058690a8a3f0cbe05520a2c5b30b2a3a0c0a28e588137026c34780bf006d05565848c6b18b244c45de414b9d0a396c0a2c425027d050e63186a518cd026e0118025234a4b34348849b05be028c0598087013504fe6168921179d04c612b84f2821f19243238e408183075406880870602028c424409b87f20fd498181d08073000401c807d013601b43988415027e030436984c68183105441f84c68137000404d809f8e6201b603686088137000401c807d004a10548ee809b0182009436e885d002642cc01286dd082a13e41fb8019021639fc729809f0886458c3628ffd010e0ca47408d551cce12ac1768af081834aec9668257257a228a04dc001007210548ee807d07ee026c00986bb2166110c04fc10f0295026e000809b257a00e403e85f88137000401c841523ba009486584f90b3a1d7404d823d0e8a0dfc302407d80ce106439840398d320fdc00080c100721c5c36984cd233e131c030807d083a262c39881312602004c2a690b3028604548ab8241028a05740aa809f02c2231414283d919910586744845b1d25027e34c8013216605740aa856b013d05765ee8bbb160e309c0b08c5682ab1c140aa85cb18b22f5c5818c5b0c521b220aacc2d179e1b2c57d409f8a9a42cc04f8165029e197c405414f902e04cc84687f50a59051603086b30d6a19543a480b900aa22040e741439fba4a1a098c025004604c412b88d7025e425a09fc1991886115a089c099132100e600080670e62009401c80c10e2e21742488013082e4774247802307ee42cc006813f104a04542a683f502ca027c2608425022639f209fc0010182019c39884910026105c8ee90b307ee16742c58154821f16e42df84fb04fd029605180a50d8503060608001021e20940a18987027d050e000810f01821c5c95e8367022a209409f8439225a3cc479a86d5217604ec15d817f06660a243598748827f106c0b4413b81a205f40ea412988360512087c001021e04a479e8019087204fc77280288257) (ReplayFast.packedGroup 6 0x50e212814284ff15b40b542738a463b5a132c425185d09262ee8b611f3d0846782828f099d07e637a82e2839b15cc0b541b1892617e20b5c6f50bba4074840416782ce0fac1b58be282cf31b4379851f0e2231442eb914e82671bac099837b029d055e1eb8b7c82870f5c5a8413b87ae2e0a095c57b0a4617747a140d1821616cc0fc8ea2814b059c47b8af480ef0294095401b80361c5400d8301003601dc02840c7804a250a03bc6330b2609ec03b865480a318cc05d401b82d6006c06890fd00a20004116891906d62e2456692830dd6031a068d0fd05fa250a00dc16b02860344028822d036243f4116836b23e61bac0009283104e1fac4108ec910263c8408680f900f6055c0e69091093e15ac23c8025027601bc90a81db0482006a0fcceb911d231720ddc23f01c906c64a190fd06d600043ef84e302ad05ae068814302ea09ec38b83530d161954727850a818f05ac12481812436293461e8c4f018e2f820a1c3ab028505ae5258c5918762f7c62680c7841215cc293818f018d050e068871703620144000822d2506050c2a191f30dd6205c3fa8353083a06ec12092208287034438b81b102d60144116854323e60004941863320ce3fdc013874300561a3c271869917121bac0a141b186a609ec1b78343056904ee60289ad0302056c90d40d181a20144000822d027643f40fc81b101f20dac56689bf0dd6208476488131e4208441be807a84232b344df86eb10420ee4764824700f507e60688051123106c61d580d082fb091c86c87ef0f3a0b144dc417ba0da426c00b90770fc607e42db413b868a2464566813b257e1a2a0bac36d062a110c3ab40d180a208b48f9800101a204ec0ba90fd02f505d687e91f3137e1bac31988270fd603b40ba839f0a7905d629d825e82770004319827b068a1a2c32a802506d63c1413291970275034638b822d00a200044df80d102e905ae1b6858f02d604840d6417b937e055e375865f02ae31620bad1f30dd600ec29f856b104e1fac1c280ec82772e242fa8001137e1bac4108ec904f60dbc0a6828b07060ae415a804d067219c4329865509f20dac05c81b1077201ec09c8247055636a47138fcb1bbd034613d80010c663f9415a86d50ca501ee5b78b5b02e22cca028c13b00a2017608b90b10422020495f871706a644e4139872b0e7e05ec19e822705ce0e4489f4051827603441268f070ad6045c2a1863320ce1d0c20e824100f63cc411686eb02ea1c5c1a9827f0b721a1c5c48051005606ec3f787f70fea3b243f5817d102d01465c486870c66150c20e82410dd60bfc0dd87ef0fee1fd476487eb102e0eec0288ded00b909fe94083671cf505f63ee83ba81a304ec08b8f31045a03442fa8b890e2e0d4c182832f057a3c1c0be81cf04fe0d4c564427f9a4a380a0bacf31062d034609d807b022e18cc29f854318aa419c7fb836b065e03440ba871706a60c140f28743240616dc3474157989a300c61d850102ad08be026903482770ec411680010dd618cc1d1827f045a08bc09d439f8ad60e1632f805c8277045c79880011e0e497c3438b89070a15ac375912b040604ec0ea808701aa0af2117c117045a18cc2a190671fee0e14117839e870b197c1c28c58845f08b4117439f8e8616fa117c1170a7e3cc41b5800124be15ac375818b045e0e7c56180830fce18a41c2805d980601740ad417582ea0ae21cfc5cd073e11fc5e1422f96862ccc2e6822e87732c0c57e8b0115d2170c40f43b1822e0eae95f894282eb05d41ca40c1a0da124c06043a3822e3cc429f856b24be2c0c57e892d15e109fe08b827f0a850e7e2e68bf302e22f0a1c4c24707110e66246869287131bac3ca42dfa0f2084a0c1c2df03064aea137c219022e21b41374385822e09ec15c813b0a7d0e0646b86d323490d9e27d86da84fb480c32a401d803a09f4131435d80a63eb213ec27d0ea50d5e7c8805301ba13421a5c27b0ea509ce139824d05690d163a9827d0a2d0c5e13d836f12ea045c1a1831705710d0e3b284d6867b09dc1a582ba86670ea41d78a68866344e41928277065a45b2192c36b06a6425c126913905ce0dbc19286d311ad0cbe13b88ae8367418c18a84f70b1e06cc69d81f322da01547d642ff849a150c833874307ea0bfc34a432b81ee0eac232401d803a098a065c27b0b2245b41b5850709a6032a192d1a512850c5e13d836b062e25d408b853f02ea05f41ca8f3312863cdc8df88df00bd0c5e08b8139081e0e5203dc11700f50c4e27389428603164c191836d10790bf621591a50922251a17ac36f004d0bb681d927901710bae3bf829a85bf4bac35692bb055e1cdc246874885bb10ac24884c685830b5c35842b785a644e2060c0c10d1d05ee0bd817d21610abe0cf82ae856709d413242b1a3322d145a34215a5fa08520cfc19f0212073a157d1a50d220b7401342ad892646c214cc2d905320a5a155c6eb048e3b4a14cc99106e6135a14bc2d9012e2644030872a84030b644c8820107990a4e2498137067a16fc83681f90526133403f815f012613a2149c6d309d20e42142c493005509fe7fb826484f30f6c1eb89fa84db1a64384425f86d6026212dc4290a6d064e1f5819284af167c777424f87520e8458a424b895a1a42122d129079104860118120847b151c3cb40438dda010a11bc5d108d9))))) (q (q (q (ReplayFast.packedGroup 6 0x220c27f80290e8642420d6cc3b17a24b1461e411f8b2a16cc2ee888309fe1a9c3d98f371f2a047c1ca417b82f622da00ec2b90039047608e92ce82eb1bbc5868c3f185e0f7413f4143850e0012058c5011ea5007e8bb84310b36493c8df80b103ad001600680050ad615cc2c380eb0a7e30e44e5817521f900160068b0707ba03ec63486ef0286309c93681ad18720d2c631801f06d6001200fc36b001a0d2c4f7920d003e42a483f41ad801a2c1c1ee86ef04fd00160028c670c5a1a944794143801a2c1c1ee86ef24da006c006816b187101d607d807514de2b445c18b67001a2ddc0a1828723d1050e0068b770032280c104908b0fce050c4af9254828700341438b76824b04cc111844f024a480203ac0fb001a01d455d8a5915662aa400c89df0e76050c10485db07ba1bbc42593090fce2a4c3e29225153a041c6d741438af615cc54e8aa3036618f203ac6ef24be050c03a82330ad6071414385b3069604840d6863a850f07144d982f4846708cc38b42738de63eca119c0190dde1fb43f3823314760c7c28a8bf884671bbc3f687e70032176c0ad851508be289203ad25f001a312c03a857301d630e41a2836b13de48343c04075a4be00343f6816b0fce30e403a834b13dd050e92f86ef01f600342f1873d0bb649b400c844f028615ac2c3858b22ee269c10485010c1d050e006926d0032113c39e85db0dde117a096cb77148e309c1d38f31139504ae31e827b0caa0dbc43340fb8d8e1c5a045c6f30bba0a1c09588390fa21c443f48b6080eb050c3c040338ade148c13886f506822cd48468827102e1c1c13983e5084e107c3e9878b0f5a03ec1bd880905f208cc38e87190e9a1cd403a90d10066022c20688bd025a1c2c22a855684cb008c4a141958dda1bbc5a4400d86c60032024c3db13bd00765818afd04ca2bea006c00d045a0b1c006863305021c54006822d003a19cc537401d86d60034519801d055208b437583d700923cc41d282df153a2a2c8e388130fea1f1c0ca4049801a491c1d2800d1466177437a822d07ae007415486eb15160bf41f588331f120a7416f83b1071900761b583a50c66003417f822d063a21d451985cf25061bac383878d0f321e9c0248a8b04120fac4dc82c3057e0ce4182801d053501261d28048863b18cc0068281045a21d451985cf25060a6c97582bf074a1bac9248a8a85ff003411688751466173c94186eb248e1fb441982fe8093277c52c8a8b00922ae214ec6eb05390c5641d8f9e862317747c442ff874a0bf60b88a8a85db29340838c2c85cf30ac0838a4a8327064c4dc42e3955a173c4ef42df955a172c54e41c3992e070a15ccafb020e27aa154c00d0e750a3e34e914a84ef09dc54c85c5154909de2e185cb152d09968528405118507e62b681f8839b0f5c0e641f982d61004855401b86da145a006c001001a0aa400d800d00020f3c1b5848483e7063c6b14141828207cc2b4408d811a4afa0c1cc5d0b8631420abcc5d0b9a301a0a7c443092210ac20d413184f60dac1ca81310ca501ce37a85e10b8a1c2200dc01b0e2a01ca0a4c4911885050e202908a803708b4000800d0036197c03d413f96b60e9c4db407b939a0e9c5be401b86960dac09f822d0002003400d86eb102620843f987c71d9201ec1d389c5032a26ba09fc00d0b360db413d853d06de303c013413992fe0e9c568413391c626ba039c001001a08b433585e28037006c1d3805196de172c5a8401b938a172c4d7400d8022003438a822d0002006c1b58133079e2cca00dc36b0035010e5c1865b16f9006e006871500a2003438a827b001a032c09c801b045a05243358c3f0a4615bc37a80730086301c52780810422195209cc00d0e2a000411681390cd62e0a09cc633017608b400d800d019619ac0a4863300021bac1328c3f158e1bd4291856f029e01cc13880e905c6301c5278c6f0226124c24e84e520a6144c176413387a20e2a068c51908721654068400d845a00040068139069604ca09cc22d0002006c00687170286497c1a986330b2a16cc09c81338cbe055a076c7e10639003632f800c809b0d4c198400d81da1094116801b0e2e003409f804d0696000462c8b7d0af604ca09fc00d069603b411682fd045a000432f86eb18b2248c212857b029d03b6116801b001a0d2c173404d86a60db49858015064a44e413b82d105a62d748b6400d81da109400d871701da18cc116810b027e0b9c1a9801b045a308460885b30dd609ec1ac804d1f421acc35a816b0caa02e400a800d1e0a414a09fc22d182216cc1168c210dd605ac00a800d05be2f3c0b888330f3e197c4dc8c2b057204fa076c22d00361c5c0c186330b2a16cc1a9813901da08b400d871703060a3c0fc42fd8b9603b209cc14d0516191413d8359009a3e8435986b50caa02e47b6813907e6391c7398dc9072a0c448048d251be507e66108c1106a607e4173c65f185507e613d82b9056a30b412090d91f421fbc34c88688307006c38b8183000208b40fc82b901da0a3e2d980010b960a3a15cc27b07cd07e62d9828f0b962dbc61a8b0318b6091c0fc428f8dd604cc4138b6f050e2d6a0c1c01b0e2e00041168afb16a2091c116828f184230442d986eb02d6005400682df179e05c441987f121b2197c616818318550a3e1168c21182216cc375930b02d5) (ReplayFast.packedGroup 6 0x3e4402987c101464b1c185823522d90056026800702e628cc09c8157002a04fc045863b083a177437a80ed113a3b2a045c04d02e604e40ab8133027e00540458a3282e729848a441579052001a0a2c4d5030904fe38190c0824f049c5ec4139946606642b9914882670ccc4f04131828a114a096c36b021712c40b982830c21032e065856681d7013439d401586560052061c0c3004d032e4aa845d08d23a8205ec2530c81007e00f843e800f0134006801f009a001a02ec239037501360658715045a032c05e8019017a06d4065805d000a003462b8c4116ee0d1c09683d7009a172c2bd8c010a0203ac63382a105f63d4c4238c4a81d7032c006805d068e0db4002804d180214040da812d0af6172c1a5836b241a27bc30581fd0bae085462540bd800a47340068c57148e173c5bb834700ba02f4600801b027203ac085810722fa0c7a05ec00d0196001402e83470696318c62b820916ee43f409c80eb020e02f46258293229e319c2eb83fe817b02f484540cb800a473402e8717001a032c1a340bd9e7236ba02ec22d017a1c5400291cd000a003462b81310b9617342e78c271802291c02e8346826300345bb8c39188200340e68c56805b086401640bd800a473405e412b879e0f5c59940d188422b0205ec0d1027e003409981390a4602f41168c0116ee17441eb8b3481a30344095813f0b264c740068133045a1bd40068c411802055c9418a471c221754625875f1f110346098813f01a104e695b8c2681a308b40684131800a04ac0988317017504c6006813f147a0e1c0998139026104fe0bd800501020844968813e82f70034099817b017a08b45bb8a472506309c08385d307c902f644680bc827f00341c38663027d05ee09583010e2d04fe3d78c62827314242b9820b0cea055a099c7b9187104c695c8c56825704ac8e68004825700341a3412787523892090c0e904dd0016116800481d3045c218854480ef2c5c1c6893108fa0e945b3400580ee00140d5863c818349f40f04077800a001e006843e800b001c1a58183000a049c003813106da1644090807680bf017c0e84077827a16442bf8026806716348bb40078306049c095800724262e0a003c07702f600144af925f006604cc10c8c3f185e15bc2918c6d087a1bd40748007032a301a003c00701821aec0f48e1d0816101473b8e8d09b20dac7d840e9987e30bc291893701d206f2099cc3f185e15bc2918271149d00ce0a6895f24be0e0c3318b09187630ac46a89570dea0d0401985d10b8a300c62680c102661aec0f48139047611d422d8cf51cee08bc746413987d60dac5ef4133a16e3ef42dc407b880a071a03bc17b24be04fc09c85e3026601ec34f85230b320a9421e80770cee06562e88b3480ef001c7588077068239d2003cfbd1b0e001a0bdc0050e2a049c1148005024e04c42c981ee8263178c331807a824f0014006812716ee1c54006926d0197032c05d4127801a226c002817b032a2ddc0068c270e2a003461c8b0718d202ec00683410ade148c1d3894d12a20e0c37a80330ba217146008c4b035a055c11d870f08b620d409887d1024d055e0068156835b1a6434e909b18cd05ee002817b001a2ddc98e926c82f7001438a817a83071c54002417b801a226c1c1817b032a2ddc4a8894d160e30e45238c69184e0e9c2e9803282f7003444d800518822ddc5838c39148e31a49368593060230042ea80710a0608c48a0825f0fa211ac22a8327189505d6418870e82cf090415f8ed282af0dac9064145875229b20a1c1c50aa104963a1863a80eb124c8484005845a001200fc3af0b11001e2d284c6800b001407d8c5d00ea28cc0928b6f001a315c240801b003e001a092c00d18ae18f41a58fee80eb00145198c3516de2c0c1ee800d18ae0a1c610801f0b660882014c63b0052050a002c075000a049407d8b83028a2b440068b770032280c1f088cd05161cec00d820912be47a4984836b16862ccc0d883eb11de2c5a0a2c00d16ee0a2c0a1866716f9050e31d863d1e9e159208fc391099901d603a811f003204945b38a030bb620a44af91e908bd04961d28004823f0034208800480eb03ec002828b08a5007e28a930a800b001407d800d003e2aec559801905c5007e00680fb00ea172c2e7811f024a007c5bb813580322332092c00d025a00640e291f3002a17cc227401f824a00648f9801f002904962e685cb0b9e00346138a4718020ec4936411f98d205140ab8c2f0862150c4a1848f03ce07242df40758306260400c84a4800b03ec0068075000a2ddc5378b8315a2006450183e1050e2d4411b891916850016377807501f600340028abb14b22acc00c83dd13be047c54e857b046e2a4c1b58a5907ba1bbc54581b115720b14410827121321fe4372818b0ef21a2208fc00d1566047c0f7858f0e75047e0068ab3154600749128a92803b15cc459400580ea00140a1801d023e0064092834b000f00640e180070dde20844098ec91e4204d2092c58b0b3a049209ac2650032071431e8027048218ec20a837d20fe0b9c93382ec800f07141b7863b12861d0c1b58006823f007437780fb161a0f742f1834b10423b240b3401d800a08a400e402984f6159200ec00501f605d400c801d0b2a16cc09281c30dde0dac49e81c5003205ec17281ad023e04d40d685950b66)) (q (ReplayFast.packedGroup 6 0x284c0838ba2806700cc354413d800a04e6127927b16b504ce94190f31405010e0218b76826304c40998cbf08b23302099c45d08c23882098ce17197a11cc70c412788e61184743411d8b3e17d2085c6ed03f103f629385e1206103164e082d90c82031400b8fb881a300141fb40cda3160fc48f640bd84a6009a03ac0050a5d01a61f58a8a80bf00144c74053800a16ba027cba30b962eca010c9030926013c5e092bb177a01a4509805300be2b7c1f08021048a2eec31480ed02521074278402180be013c5e080690926426c34a811d004201d202fc04f178201a4509805300be2ecc24992bb177a0a1414990b3175208242ee8273032e15ac1568ba280d341e45c781b50926013c5e092bb177a00643798bbb0c5242cc1e780bd15be01a40768b23019a2e8c2dc80fd0f05033602f8bb30b9641e45c783d10926013c5e092bb177a00645dd86290de603b43c9912f02521f9c20e852b06f1017e098804f80be284c83c804e80bf124c02981b520ee1a5415f83cb20ee062c4818b8f063642643988b2280a7173c0298bb3175a124c93c805f02621b1c0ef405f80a62eb424992bb17820344066805f06ca240c089863d06d21b5a02fc0cd15be2c8c08581270c7a2eb412085c900bd042e481852f038a4c043a740cda39a1dfc0668bc0817b02f4509808100020d4c59185df22722e3c15f90b3243e1c5408587a717662ea441d8170821702045d98293175a176c05e800106a62c8c84b85df227209045c790b3057e0b4c08587a100b62f1c790869903b63ad407c8226817b2eec045c673150901de37783cf0d3a153c190882110661e7438985ab0691013e36390b3171e022c59180bd00ee175c027871680ef01dc0458b23079e2f1c38982bf106620ec3cf87ad0692062c00b80cb15be020489c81d10672319205ecb8f01162c8c37790b3079e2e5c05e85d702662ecc2e687ed104220cc3ce8713243e1a6434e82bf0d222efa05ecb9701162c8c37783cf02722e8c2e888210f3a02f209ccb230dde0f3c2dd818b06921e9c38385cd027a2eca045c08b00d22b7a099c1330bae179c5d4823d216604e45d1813da63a016a09cc6ed02c5016e02d83ac82670f5c1ec8b2301162b7a093c2e90d8e124c099863c81972efc33580cb177503463358bba819703445cb82c50d3a0f4c33c8a85244a000431d8ba312be10741a080cb0ba6049c50941338d2a083486e40d182662ecc34e82c501a241c4401878d027a090409c413d858a2022068c2c507a611e423e8bad0b7216fc068818b10661e7c1e141398d3a41c440087fb0f7e203428186d105e218fc20e84b682671b1c300871682631c545e0412d8b8e206a075c6ed2529022e0458533177501a600083d305d2263c0b0811517461bb403482bf058a2efc00b8b9724e217440c5847a80d300044c7915704820fac54283d301d60cfc0348bc100322eea075c3d321ea1e1a034c0ed0dd60f4c1db82e905e60bdc404833b00d22f0454280011646487c3d087a70fe620ec383812d177e4c3c5de90e501d61a64259909b172d04b63d187ff0f421fcc076821f208e43645cb84792539049e4dc87a30f1600645e087711011048e16c89910e55042e6b1921f031e0afc89c8a1281db091c1218b2300022a12075c247205103462eb85e70f2e1c32066c679239a2a12065c8f30fda1b94406908d08e21b42029c5c300a62eca063c3dd0555013e5c783d100ee031c419804f1c1a2efc8448796818f1e7c05ed1d10691013e0278b8f2166383438985d722a5013e56c8797009e1c32045c0010cda2a1203bc6990d3a426c5df40538b8a17245d180531425017e37783dd0e0e1e643c6834105f2017c0df837c80bf0f7437787070ece0b3c1f190b307ba1bbc38387991da60afc1e6818b06fa070407c8ba3257e2322029c05300be22ac2d7405f822e08640ea405b800216ba029c05311ba2662029c081029a05842d7404d822e1512022c3c7218500b6059802c806714e4022402d81420d7a00fccd908b2337200dc0a3204d00362ca8178800b004400240079db22a4c54e80d1154500161b1800701d6013400d8219000a16443d28fad06ba3e44050805e800b001c075804d000a006c006801f003204c410c817302ae04fc2b78523005a0e3429a85030ba2108459a87c90f7a47f425e867500d204ac0e889c1034601da016c36b043202040e8802d105602f464c80270c3e20140f3830e8037014c00d800d000e03ac026801f006604f42c88345028a18ea019c13d0b2200cc189818480a70dac075804d02e6055c09f85230ade003400f87df032a0e3402d808b06de048c0c48f9100a6037441584d081170134003817302ae04fc2b785230fbe06541c680c706ae022c2f0861f0c2a131c78280ca818f0034026801f02e6055c09f856f0a460654415838c81172464093405b81d6001c10e804d001a007c02986230c4a20ac135805a8037006c38a80068037013409986630261005635b8690800f001c47f804d000a001c38b873b002a04f400d863d0c76094c54085170ea6015404584d5211e10cc0bf92bb08860dac066814104fa2052045c515000d006e02680070e76005409e80050036022c05e864106de0dac0918185025a06dc0298055258e45b2045c04d000e005439d801b000a031c09e882b06d6051426a810b036e) (q (ReplayFast.packedGroup 6 0x189c7be85628077007c2668619003e07bc0ee808f0b1a001446791bd0076019405380a92562041201dc01f011a08e40cc401f83de00ec029811903d6310402f81cb0192173409888270f7e140421184b508f200ec029811903de07ac02f81cb01921734098866f0a0231044098f2100ea03e400f80d52076465c43f90430b7e16e43ba85d7079604cc619830281ab00ec0298119039603240da85db000a07bc2c780d5005607e206ac0c900be14042e68c4103d6004c06a882702aa1efc21184b483f300143b4853c839700ec029811900be310400281ef03d6023c20e894f207a1c540da80ef0b8e209c3df91fd01aa00ac3b441c3944a08245fe403b8076014a098c55303862dda00fc1ef235e014c2c78907000a07bc8d781cb010a48fc02981f9086a10544a2858f003e101409841f9921e014a0fbc00506ea08e491d416f847205ba0f7cf3100a5055662b81550c1d07ae941866f04f101f64ef8209155900de03e803683d300040e641e78b86176c39041e587e249020efc00515060e8455d41d7800a136a062d1290189005e1d280168287050c31841d58ba2096a0e6c0050c5d0726002857c838f001477141c3800a47c20dfc0f11df906f62e28e6e80b7001402d41bb800a476a022c1f7008906de35b8eb4836b001414641b39fa6162a0d6c97b0d2105e61758280829f053c4a140c9800a032207bc34d02f1031607b80c4835703bc1bb8001002e2aea0ccc23f061105660ac8a3483130864029415f83b600145c740bd817a2b7a0a6c62b0251050e00688d8826f1a040c040ed8d3a060206ac013051a0e4c23e92ac819704fc591405f800a0e4a00bc39d0115003638a8017001a06ac065800a802f1c5409b801700ab10ac395402583f6014a00bc01701963ddc000800d0e2a06ac1b9813702860094266853101aa1b6c02f9162804b032c38a81371eee00341b981430002257c0d589bf0a1e1b4c21b80250026079402785d70122015200bc017079641da065c715026e123c39540bd81da2eea046c323004d015601188211d9205441dd8ded149a30b42bd845e801b032c43f8715026e16fc0d481ad001a1c6c18280bd01961c5409b819900fe21fc0a6800d02be013c02a86b501221caa02ac365035a032c38a8137033221fc0a6800d0e360c1404085bf009e06a41428f77049a135c04691fb01021c6c182824d011a01fc38a815f0026054411285d703660f8c0da86fd066e106c02a90b90312014a0dac7150046004c3798c41250609b20d9c01302a21bcc0118c4100264a0c7c4408d8be60232006c365001a06c61a98074801b0534065904316a602dc38a81370332020443f807f044a00141fe88c9085616cc00641ad81960f2c2df40cb81960d4c7bb40cb86e6123c033875901960c120a6c14d0b71066643f84cd183a05e41c8414d850a4602065c2d5004d022e002814913322c8c0458bbb06ca00145c7819915be240c85983f7035a244c5d186ed0e62044c5df80cb11de2f0438a814c835b0014542819915be0cec5cb81ad174605847b98a13048202240388c7503c106b6002819915be2e5c1e989030dda17444778821177e3b243ce89b9057e1a4434c88f121ca1e5c30681508333001447e821704ba2e8c5cb836522ae1bb42e880e5171e234485982bf21ed06561309156829b00145d980230b9e0584509408b800a022a0a4c14d00a500860108bac821312b482740a5858a0294477405f9f2a0aec15982bc80a7017c02940f78056094c1b9849b004d03be00281ea81b30b1408440c38dd63b6a021c6610085027e0028b9d072e0e745a380011531014605183292465013e3da85f48047013c1ce83970046004c028800105bd008e077802305d2030c04f81ab01ed027e07b804f01de027c04ec5210139027e027809f00020e5c47a409f809e0e7404f404f800a03640cc83af009d0366002800101b20ea402740ef82920d841d7930a81b32c642e58b12814b1a7438283bd01b21e9c370883b2139027e54485cb150d008e0028023115a4c2a036c1a30329008e01185cb000a4a2c03680230b9600140528ba280db008c2e580052516000426f4023813e030c00280ef0026032403687170e620094011838081df013c1cb8051014b00041ce82de813f06b415180a5013e175c8368012813f06b437880c3054602940d580ef07d61c44419879f000a245404f8012835b2bec2e58b02835741e4017419994ea172c53d4149800a000440e8397106d03de07b8005072e17c2084c62b0e0a036207bc2b1000209dc002839d0be103be57085cb15c5027637b870507e21c3c419879f013a38ea061c00507be030c1cb8464818700141ef8001073a03da03bc3eb00ed018e08486b101861e1403190b101de02f698080bc8213030c858878501de042403180810c7a02f421681e718860f2c50090c28213042489480bd0582009a084c42d0291030e10b81ab0332086400c88fb0102030c0848186835710b4320825900e9066600c80530002097406f419786461c9a0cac68520c1061623e854e83071b8c3c04151800a1ff40a88001156d05ee002809a82f30b4418341738b8607f20b2c5270599058e37b83f10f01055e2ed8d7d03221c22066c6f7019905460028164828b001430b41278dde0c8200fc151024e007a02fc00100bd0506002928a827f) (ReplayFast.packedGroup 6 0x3840cb407981a21c540f88079044a034c1e2830680f3056c03c83350db501e6029807902f61d220adc71503e20384112901f065a44e400d410f802e08a202ac0c902fe310400780370562007c09a810f0ae6015209ac5d724520b4202ac2b3104e1fac895815b038500de0bf8047001e310400682b1056e209c3f58135001a06d402a890f006e06cc84580c8826b05fc620800f0562003415b804705a217d40818055098e13fc29e856b1ea60322007c17f03de011c09a800f001a17d408180551885003e09a808102fe011c0f78c41025600143cb82c900a601d40648117030e09343c081d3001e06840da4139872e093a09ac17f026231040028135027108b62e68266827307bc09e805f025608b41cb824f04a605c414e8832826b017c0f780050f2e06040bf81310c56310409a82b9027206040da82d10a4e11f48184135834604d2116c0c904da09fc37a85cd0bba2cba10eca6300a506060028261002e0e5c11680010301004e009821c83d7004c0f54199802606620a9c01302a50086009802080b7004c02d41ad802606b205bc013016d0b8e00992d8820b004c08240cb8026032a05dc0130175035600980d480fb004c03e41c38026070a05ec0130179057e009815e82b3004c0ac4037802600da0d5c0130355022e009808a827f004c09f415180260542034c01300d1001e00980068257004c09542df8026294216dc01305c504ee009813a8093004c02442d580262332169c01324790576009815c81cf004c0734035802600d2168c01317110b36009921482db004c0b642c9802642ca163c01307350b06009925e857b004c58d42b980261a1a15bc01315990ace00991f28563004c94142ab8026239a154c01311c10a9e0098884854b004c1da42a3802630fa150c01317510a560098bd08527004c61a428d80262d6a143c01317dd0a160098b968507004c578427f80262d0a13ec01317e509ee0098c0684f3004c5fe42778026277a139c013149d09c600989ea84db004c599426b80262c8a132c01316a109860098bbe84bf004c556425b8026228212cc01318b9094e0098bb2849f004c5c7424b80262b7a122c0131781090e0098a1a847f004c545423d80262a4a11dc01315f908e60098aa2846f004c568423580262962119c013140508c60098a6e845f004c542422d80262ae2115c013142508a60098a9c83fb004c61740ed81da03ba055c081015506764d1819d0e3607f2059d129014602cc16d824a844f112c78292ba830f02041538186844716e40da42218b7606d20cac0010329087e03081de813b17142e881b5013a017a10ec00517a5086638a80ee837b10940de421786ee085638a80ef041719ac09841fd860a0b4c48241e98d0a0b6401583cd1dde0dac1b989ab25261d820a2c6ef23c504c60a280010261046e08d81fd0a7d043e0f4813c8027043c33a80ef0416004c087863d0cca004410a882d04a2096495d930f20de1d3a10ac86f021f004c000867b0cea043c0ef420b8cde082a106c59306e21f6a105c553000205120fec1ef0b3507ee257805280cb1edc03241b5802e00140fd81b5000229e20fdc005175a0e5c1ce8b6700022aa20fcd31d00a507de331867502a107ae5f1869d17c1072e16992f9060d04de1e783eb0bb61c1c76d81e70f4e11e434c83bd0d1e04da0d4c6ed0bb6149479f41a5869a0ada0b4c117044d043e00280010efe043a0a3c53302fd04d648d91c0804300845df409b8b921fb202dc3830e2a04d4376805b000203248e68155244a006405b8b43011231d428089450136146c63b405b826a01d4376805b244a005c54e405b8dda051c299863d0032022438a805b070626cc0fd81a52076234c36b81a907ee31d41ce8168834b2e242fa839d02d231e209ac715026a01d40d28023244a00648f941a5839606941ce8ab8839714cc00b8a58834b0f64410879d23160e740d241358c7a1bdc38a80010192473412887bb030204d456888f11f121a642ee81cb16b504d638a81348397239c38a809100321d3c4669127166506b60cc8074834b0d9454541998002069400080190092277c38a8aad114218f412a873103324c0454e823715250696002810f00321c542b5863d002e22845428aad13be0a542eb85db0bba2aa455185bb0b7241bc36b81a5207d043e00b810e833326cc460410f800a0e843328a7e815b043c0564197803208920bfc005121905be16c894a82ab00040a0406580ca1d02099c0650e8d04160bf805a81b7173428283d9117a205c31e86990f1609040d640d5976615cc5d440cf8d3a1a440c0407f80fe487a00bc28b075e005a05dca4f0d3a293205cc6ed201d02de5a18a0300e22b42032c005016e01941d483af1176000444740b787420192055d09b0926036a054c6eb0e0d029e38a80c880cb01941cb88e50002005c44f408d800a168203fc7a706290196002890080c30004077405d816e0e62028c06500ce02a40558cb4807700ec2c69177011e1c54217911503de473402e80f10592009a01dc71503de007c0ee808f0b1a00ec11584bf00a2122453240518076019c2c6801f064607bc0ee9115011e00140b780f10e9e1cc41ba403b800a07bc00f81dd222a00ec04685ef019e163419180610ab6065c2f6807f017202ec88a80f10e6201440fb408d803e023c262858d222a)))) (q (q (ReplayFast.packedGroup 6 0x1ac52e813307da05243cd80c4836b41740cb415d90423b243638237040a02ac0da815d0199026e02b89bf0076040404d88211d92065c0dad05d01571a6407681a30d1d026e02b89bf00761c1c3d3809b036a09b204dc0ff00a60aac04d820d04c9026e01d8057046e03fc08080ef0136080c02989bf10421f5400485b50bc211e414685910c4e13fc45e86990d1e03b204dc23300ae26fc04d87ab046e02ac52e41b387da09aa080c71501ff015c11b89bf007608cc064820903d209b40d9820b24aa208408087e70faa03e400b80ff043e0874845829f0ad614fc132421d8446068c08140ff846606cc07f820b8466032402b8237137e00ec493827e840b068c0d341b38316088410280c881ff032428480ff0cd606cc098420580ae08dc11992551066176c0ffd0a1032d07a61198057137e00ec1db8f0b0e0e20cc3d3800504d63b1482e82bf16420b7a0eecba5015d06d60208196835316fc0da41a78b8206d20d1c4930369067624c81b4830f069c0da4185893606d20c1c48f036905ee2f481b482b7179c0da4137834606d207ec6f501f904262e3818481c344a408440c5802e0a92039c6ed00e5016689482ae80af056c07780590d32029c8278056814f016434c815b01de03140bf8c4104da029c10280c903ba06d407085cd213609fa070c0a702fe31040ad80ef018a09b410280c903ba06d40f483eb02620aac3f688211f1220cc3ce81a90bba064c146801f05a604a4120819d01c1029e1368181014e04dc0da817f1882056c07780c510421e743f68833026218ac0bd81e902b603bc062817f18823b5a0bdc15b01de0fac06286e30e220d3c1df413782b603bc062817f18820fac10280c9030604da053c15b030e03ba02cc15b01de031402c80a6818b04ac062805680b301640da817f1882079c055c3ed07d605ea02cc15b01de05fc62081ff030207a406282050192016413f81a9015600ec384420582b6086202cc1ff030203142e68058818b0314095405983d205fc6208131053a01620ffc15b01de05fc62081310cfa015c136812b07d6061c3f6882100de20cc3ce847903fd061e174803b0e2a061c01141ff8e26175c2de83be82b705fc098866d02b608c202cc05911e107a637b819683bb058c0cb41b38ad645dc8f441b1803204c20d4c5d70bb6068683681b4819b060413680cd032d00a638a837702561bbc01482e3059a3a6c3844187846e050e38a800e8247173412f40599066061a02bc18102fe015c02c40e1a44e01d202ccc4100760ac43f6883306d609ac37b83ed2142175c02c82230f02029a02bc057247206d438a805504ca03240c0817f026218ac1b5826b0dee0fb40d44057830205fc098862b08f2050c08184190bae2d941b5815104d6194437b8056818b0aac16c80c501de0034158802b209e0f3427a819b0e3626a407040c58562048c06284790055048e41982d9164241740ae40c5855603140da87050fae390c14681ef04ca16d46be818b0192048c0f44197800a09aa0c3c3eb20ba05ee136815d86d609aa0add1cd0415053e137805281e3489410540c5818a082a06cc377028102660028284811f056c13f403b8076023c2ea805f0076023c2ea815a811f07dc0f8403b80a6023c0c08099032e00ec0bd859322ee04c431580f1036a40ec53191370a7a46c406c836d097e11e43cb82050b76175c38a828f01dd03c60bd81970b2645dc09885c90cd60682047c099032e05ec0d880530b260ab40da85c9011e09ca04cc17b0e2a065c0bd80990b9206d481d929f0e5503662c987da813309cc0cb808f830e082a01dc19702f644542c6809903ba0c8c0da85c9054e00ec392810d00a500ee0cb817b013207740da85c9011e04c412180f1029e060401d827107d6036438a80ba829f00ec2fc40f1832e05ec04c81dd036a1724153858d064606cc752814f04561cc41cb82328133023c0cb817b0b1a44540ae890b207640f424d80f10e4a0262047c19702f6023c2c6843102ba0e3c81d86fe83ef00040e4415b8002056a0f8c23303af0e5c0eb41b383ee065c0bd8715043a03ba0d8c71502f5068638a8272832f00140cb81a10ba649620d0cbb1032f005c0cb80010466174c132419784ee174c1144187886205ec02985930a7905ee0bd801705b505ee00082d5000a0e5c06485cf045505be00b823e81c344a40494079872e0a12036c013046d012e1b28036801b012c006871500cf0d9402a404b878a4bac0a88147008f197c098404586e2019c3a7400d878a0d9400681b1060900361b2800d078a1c541f1804502de4bac0a881310482257c023862900460b4c064812904d20ac43f7806d1d92147c0da4047a5d60544379802307ae23c434c904e808b1c541208365001a0f8c0c0817f008e01140a881810046012c0da86a51c36439423e8ec9028a09fa025c04b247101160068365048206040bf8047008a48e4830904d03fe0dac69640478262017c15888cb028101160c0836502fe04c431580470e2a257c1f1836b0e56011422189ab1a5901160da82d1058e1e5c79f400d86ca003403c80e1008a1e12070c3c501c204c48a8807481c30f14070818125d6197c0a840e18e2a19f4070415b802e08f2070c00d036a0adc0bf80370562310440987c7019204c49478140811b0e5c117407983e2023403c40d38e2a) (q (ReplayFast.packedGroup 6 0x243c217810d023218f400280e907662192074c11900e9036e01d81b32152026a05fc575005e26fa059c1ef0075021e095804b058101060c58137008209b2021c00102dd009e0438005004e023c013839d072e0d94118402780b20a2c10f8027008603342e286ed102e1e2c01780b301f60d0431e824104a20bcc15f8373024a1a52059c02f004e010c06685c500b200140c080870dda03ec059869d117a18ec20e84711d8102ce122839d043d021e02583650581016600c802e808700bc02580190e2e053c01780190e2e03a4029402f8096010c017805919661cac38b92bb0d5a02fa02cc1510086021c02c804b02620d9416080270166033429286f3225d02ce021808700b204c407d804b0582009c56188330c520dac04180c91c2609aa043c04b008600bc04391a50165021e02180db010e1c5c025802f0d5a0a6a06dc0430e2e012c659802f01b61b4c07b40dba34a1caa059ccb30e55023e00b822e80b3008c025802f019e1a6c06d4043811e03ec1ec83650262012c109802719661c5437581f9019a171407988211d92010c05981b70df6065c098804b04264174029869900b1023e04780fd02220f2c34a41118096009c09886eb06ca0b0408880cd0a4a171441387cb00be075407c8189039d03f60258027026211e407e8365023e053c066411f85821bac29285c5104e1efc3e5805f085207545fb84ba81fb11e401380fb02621bac0c58111019a0f6407e41118096053a07ec5c52455023e01380fd042e023a07ec1810262012c26480fb08fa171c37583d9169e204c49487bf0fe64abc1778423097503ee02580fb000201b206dc13701b60dc4088927081f7012c00b823481ef0b7439540f38a5218cc0dd8217010d03360aa810e814735f40c881e6810f0004064800112be008c0a0804b005e1c5c16080cd004f04dc65980f7010e036c1b882210c3a009a043c1a901ee03ec025822110e218740e880fd01e61cac0518183010d03f61708f1f03061c7c39340fb82f6088207bc04b005e03ec07b819d035103ee39b9251079903de025802f01b60dc407d802781ee009a07dc74900a5036e0c281a8816b092c122825301b60a1204fc62b0dd6204c494847d01330a140b2827c807300e482e828480f31e5c403852705462cb4150404b809604041b2821700ad012e080813100f20604315804b026e1bac38b800d06ca050c01181a908f204b203cc04b026e0b641e6800d0e2d012e08081310dd6012c07d807905b20f341b283e3001a413c09d82590d32079a03cc11f019e012c080813103020264006836506d6015c04f847d00f1027e31586eb025902660c0811f019e03ec12c809906d6091204cc5db020204c431586eb0dee0262025c04b0e2d026613d847d206203f429282a303de07f2025c18b0096033c04f827901320fb47d390d30169027e02580cf013e06041b2904f06d6015c34c8ee31a6a051204fc04b019e027c3ea814506ca015a04fc47d20be390c934829303de027a096c3cd06ca0afc8f08056823f012c38b410186ca05fa07bc19f00a503ce5f283cc816b09f40f7828680970d94006820106e232cc025808101ee02d40818373234e235c36f8784816b32cc04080f700c6047c62180b50336074c3c2874901e5012e00682010095037e06f86b107821e1207fc6bd00a503d6347818081db15bc1f240e38482037631e80bc807f00fc63b40ab81561c2206bc22b03e6093a030c28d00e6099202dc425026100fe077850304fd00e634e827a80370184008805b085e006c029883d04aa18f200dc05b003601d42178061002200fc07180dd01ae094401c403f807e016c2188075003610bc03080110a3a13ac277865704ea035e41e805280b704c4335803f00b5018601f8933026219ac02dc061050100fe00280ff01ae03b402d80010ed2035c00d8a8101fe016c0088715085e18f475d851b10ca037401f80f5020903b600881af003603b421a40ff800a03fc01d805b0002006c20e8431097e143c288813118824aec0c0862b02021e5c0278223056204a4410812d006e04d44fb80bc825b1e5c391852702a60a4a080c01b0856016c008810104ea07ea080c01b0da6194a07fc1ef01ad03b6369809081af006c8d586d30ca1016e02d81310036004433980d70e2a04c411e825f0b9a01d43758005045e1dfc1f6863906ca08fc1e781630522062c0d440d78856034e3988074815b060401d814c80b7006c00b884d045e1dfc1f6839700b5006e00d80ed015a032200dc0ff008e10c402f80ff008e10c4076893300323c6c06980d7020205fc09982b10076006c0a886f3083a04bc0c08639025a1a9438485d7044504ce3778233016e0824638412f89fe2114115820f0495040603a80ff80360ddc000808a815b00040a880470cce066407f401b87da0e0c0a880ed1dd6011c33384311266006c78d81ad07fa071414480ad09de04bc28d80dd057503fe331866703bd03b60a8804700a61c54333866303be00444754047808e0542067c5c30b8e09e2066c8210faa055c6be86f308f24aec0a840c581da033204dc057046e26fc01d809b016e040407783411042470c76482bf000a09ac077905d0d32033a04dc0ff0432015c11b83410d8e026c0c589bf007608cc154870710421eb4764815d031a06d407686a10d462c8415f91c30372) (ReplayFast.packedGroup 6 0x1c00f8377010e0b2402183970dde092c052805110421e74165818b13720afc3f688331462054440b87bd03020a14025879700b21a5400a81dc80b30a1411081a902b611e412980b500b62042028c5c50ba20084142404b8dde174405c88f10f4e1a64033921e8087001c00f8397002e08bc8e682170e2d010609c801f803e009c021826c8047068c34786950d320afc0ba401f803e0004047801f0002008c02080170452174411e4041879e0edc1fb82c9000e0104000801700a6455c114825d009604c2020c3cf00020142011c3cf076e007c1fb82c9000e0004011804100a305b41ad8c8105220b0c0c5805304061afa020c3cf000e000403180810262153405482910f4e062c06f837f03a5008e1db801f0592008c07f8701000e06ac00083b7002e08d412d8731014a044c0c0401f876e001c132826b003e029c11b809d0189007e02b826b010e257c410879d1d8a0afc3f68833076e0b7c59081e4800f001c4af87150046007c02b80c905821fb441088330f3a00ac02c826d000a09ac0b190a100820142015c95f0136175c0ff401f800a007c003895f07ae1c54011802b0e0e1e6404a83970196076a00fc3d7000e257c38a8023005620843ce91c70fea049c419801f00f201b404681b0812b007c1208093872e0372015c01f0e2a008c003802b008e05040e3810b0279007e004802b000e0f5c03c87150046257c410879d0fda20cc1eb89b9057e01d40bf8789026209040948193003d0236123817d04d2064c0c04085800a0b2203cc007028201e421281b080f301e438a841d010a001c4af82b1011a00ec21281310c8609044098f2106fa041c00381d6811b08cc04d82090bae15ec5774085800e032203cc007028101be08381d680ab0f3c40f40518bae0882003c00106ee005c04582290dee0fb43768051046a0f6402a823d017217443d388f10d3201bc11f8047000d01be1ec918b1c760604033c2bf0d210156028805300aa00640ca40558002005c028823507b208a4376837701160fb437b803b03923e243f687070bae1f9c41987a700aa08fc0238715039a052c124825e80ab244431a8897031608140c040518002005c11486ed06ee022c1f686f700a600240a3823f02620f3c0258051007607247c48291112e175c0c5822080a3020438a81150046074c0c582908097000437686f7047a02e421485d10f4e23c471d8699057e1a4400f824122ae0392024c005049d00de136802b800a04e2004c365020200ac01680090e2a0034064804b00ae00dc1cb836b045500de025803b02621bac15888270fd61c1c3b38057006e212c10485d70282040c0e080458316069a01bc57b0281003601687150056019a004c00506ca00340c5802d0096015c15880370e2a3b8c2ed8009028100de015802d0e2a0152006c02b030200b400681010262012c01d836506d60f3402b82b1057e01140088715006e027a022c04b00760404098836506d6015c15886eb10261f1c05981bd028100ae016800d1d2a0404025836505b200ac82783cd0d5e0dcc0248051008a02840f681f5030e01bc4c8830d020901be6cb80af06a63ffa022d04f1d2a0114049405185b22e1a024c02d012a054400686f306e6413c34c804b06ca0ac402b802b1d2a012414b8fb8809303e412081bf0eb20df40088715030a1e4415e90ae805b00140258101005a0122022c2d906e60f3403c802a805b0b6402883730d2a00b41e6806f008a01e60509103030a1caa037c2d90d2217941b8836500a2025c2ef81cb101e3bc403c835f053201ba03cc35104c501be16c869501c201bc0c3402d85b21a442f2869500a225142d8821b1fe603841108045012e177c407802d053201be12b8654808b02142488044809300140c081ab0d3a01240088101026218ac375804b00761e5c046800105622084409806f0e123b2423c85d700f2088a046c10102620d9402b866d011901260d581010262012c05f82b1000219b402440bf800a06ac0808131030218ac375804b0076205c40987070ffe1f1c3b3869d12d20afc1b2805724b22ec408380bd07c60f340c58405038102f637588f10dc649ca059c3970195011e01380468073001401c40ad84ca00040874047800a011c0098011008e0ddc4df803b072e032c0568389026102b61bb80cb0dde00ec4098f21186618f2023c365008d02462eb81a6808f00444af809b0bae099411989bf1a4e009641981fe802303cc008401f829a0602008d065003e03a40128001017e04c4335800501ee091405e801101a60244056401181ee001407481310cd6091400f8025000202f405f8011030218ac059812880230c8c00f80e9008e0044395930e81ef0094000801f01d2011c098866b002203dc0c080fb06461cac98780ee81f7009400080e9026219ac077809181d2024402340f781ee007c0128001072e08da07bc1ef007603a4098862b003e009400080bf0dd60014094824701f9034e0748047000a3cc445380f6804b00140748179030204c4339801f046a14fc29e80f9083a1d8c0128230803f03a400880fb003e0c8c06940fb81d2011c0088053022214fc29e83230fb6043426b8275258203ec4588653056a11141a986c0822303a400f40918d5a024407b40fd8dee036a07dc2d70612130c34a40f7a39e03a607480f38b1e014a074c53f00a6))) (q (ReplayFast.packedGroup 6 0xa40f54009800e004409e83eb00021bd42aa80550dde08cc00c800901de15cc2848172801b00ec2e180098002001c0298121019100060128013001a001c0088001007600ac004827d03861bd42b987b0801300240154001826219cc009802d026219cc0068017047a000401040098012005e00b85cd005e04c43758007002204ac00e813c801304c433986eb000e004401d802b00460024073801d003d00ae0988673002600b2012c1310ce6004c0128085005e00ac011802d84be0004064402b804a021401780350076004c00681310dd6001c008827d04f2070c82a402580120212011c131084600d400686eb0a0200aa010c00d00bd0056038806c8027085400b8042801f0084021400d802601040068013056200540038011001e00ec09886eb072e001406480d502d50056007800d0076001c09886eb00220324119828d0ae6441a009c00d0085003e00680070022003c0048013004a0ddc01182231e0a0052012c00f001a010c02b4023801a003c00480e7007604c443c879d000a0e5c16480d6802700340078009000e004400990050e2a00540008280802b00c401b4013800e1854191400f801a010c098806d00a600340028039048e001c01a803b0079003600681f9000d00360178007001e004c0068161000e0044146826d01920b7c0b888330f3e26e2006c00f002600bc003800d0029004e003805711f2046a006c00700220af408e8717005e02140068113044e0344745400f805e085c0078012802b068400a84fb00b9004e1eb8377000e0044002813d006e01b406482c90045003e0078217000e0034008808104221c5c0d28977002a05a408e82bd0b3615e4757400f842e0ddc00381810026003c07881aa802704c40178377006e001c00891c1083a05f4009402382621bd4011807e80430584003400d801a00bc09886eb000e004400280530f2e0b240168017025604f401b826b00664c7406480211f3e20cc3cf80231d89005e0038053022e005c002802f02621bac0088001040e4c740e6823f045e1dac012825f079e099a019c05700d900b6003800d00a6045c0178005059200443cb813106ee0f5c10b813d006e03247cf807f10661e7c14e8d6300be062c011864b00d9008e37582c50f02008c0c0400d800e00140218131087600c401b800d00da00e40198247002204f4158805300761bac4098f21007a03242ee808306fa18a431580f902a2060429f802d0ad602c402f403d8dd6204c790913701f20df201cc2b1000e00443cb81310dd6036a019c0070022010c09e85e10a4e10ec0188037001a01b415880050f2e00ec09881d7048e00f437583551f12205c061870903c6100c1f7878b0826137406381e105f21a04241806b00c900c60038011008604f41588005076e0b2401880390aaa075a018c005076e0fdc16480070022010c09e82b10f2e014c01d8131008e164c01885d7044241040194031800e001416480110f2e00c402182b100762b0c0984047800e004409e86eb06220322021c007002200143cb8053002e00ec000836502320734034853f14c615ac03e87b104bd01060038011027900e601d852704da08cc13585e102ed0086010827e805b06dc00a402b8076001c0088ebd02b24502012c123047900860038011051a0324136822d04d5005600881a3009e0682003c0070356005401283d70dde0ddc01d802d007200840048707072e1e64037815e804300e40168015004a0f5c3778377005619f401d8005072e075c036813f10260d040f08f211da60a140af82bf0042011c5908073027900e60128241007209040028092807300941bb801503ae0094377801507ae00ec00488270f961c1c3d3802b005a041c1cb80050592093c90f82bf164218f401c402d81b2009605680150086009400083db0dda00ac00a803b005a1c1c3d38017011608fc8ff930d1d8900b61b280258dda005404d85d70f520092015c0cd002a001c015802d0082010e0fb82328083033401581810dda1a7400a803b01ce1fb4419905d0092005401d87070f4e1fb441983eb0a9e1c4c23c85d70596062c0c781a6805b00ec376818101ce1c1c3d387ed106600b434e8085020e1bb441387cb11e21b8c29b841d0c7600e605e8130805b060401d824301760fac1a480770a9e1c4c0c58479012100ae00a8041000207c400a803b019a1bb40c08007005a00d43f68833005600e40208001019a010c00a803b0dda001c01680350fda20cc023905d0096026c14680610bae1bd4055404b802a001c0168035008e00ec08380ed008b001415040438d3a0602020c1810d3a001c00a803b019a1bb401680350fda203402388270f9605b436884670cf211c48bc8238805703340c0801500761bb434e80410056039c3f6883320ba0122015c007002a1bb40c0803b005a011c01a87ed106600ac84e80050f2d00ae1b2801500761bb4003802d006a1fb4419802b000e00b400a803501721d9c009807b03ad010600a86ed076e039c05c80eb0f4e1ffc00a803b03020edc07387ed10661a741f58cfb02121c4c23c85d7008a0b2a00fc239000204f200ac005004e007c1bb8141000e007c1bb80ef003e0ddc04380410592010c377839704960d04052818100a2204c410881702920b3c79087d50f3a1e2c16581d9002a129c01080e301461f640af40158082) (q (ReplayFast.packedGroup 4 0x1c38a8003000a140c0d54005800a017a001c00500be002400a8002801300240f8400380da001c38a8003068206aa001c005000e1c54004808900760b040058c7718e61ddc001400b800203048a04007800a0024003808900760b04008800b051a09fc06480b70a020074099874b18ed002e3778005001200ec1608007002204f402f801d0191002600080190e2e001c0a78005800e00040088431000a47040268052800b0004003800521061f3c218805300ea41d408688650306002a002c001000e004400980090e2a006408e800d0136010438a80cf0582003441087d51d92204c00380110e2a0af40678f2b000a3afa006c00700221c5415e811d0dde02dc0448c788013004c0048001000e00343778027011218ec05b801b007d0036009801f00120b040038011002e0d04010800d051a09fc2f086f50b8e1c22006c013003e0b04004800d002e0d040108007002220841cb8ec91e560112010c0010d321a740c080270c7a1a4401d8166802f001c00882a304f6149c00b400588f2001c00886990d1e060418c867f000a026200fc2c1000e004411d82370506149c37780178b8e178437a87091db63b7434c847901e9004e0039225000100261608001000e00440068009052a09b437a85270bc21bbc3848edb1f121a6423c82c90d1e) (ReplayFast.packedGroup 0 0x6051c0004003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35886 : (runProg 6 (evenMask 217) (s35886,get4 s35886 0) p35886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h36 h52 h54 h63 h64 h66 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z4949,Z754,Z754⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5741 u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2454,Z7440,Z2454,Z2454⟩⟩,⟨⟨Z293,Z4108,Z293,Z293⟩,⟨Z964,Z5098,Z964,Z964⟩,⟨Z1893,Z6497,Z1893,Z1893⟩,⟨Z2735,Z7771,Z2735,Z2735⟩⟩,⟨⟨Z456,(R Z4363 u124 124),Z456,Z456⟩,⟨Z1114,(R Z5290 u124 124),Z1114,Z1114⟩,⟨(R u36 Z2041 36),Z6886,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u62 Z3189 62)⟩,⟨⟨Z594,Z4784,Z594,Z594⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5413 u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2256 36),Z7075,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z806,Z5006,Z806,Z806⟩,⟨(R u36 Z1723 36),(R Z5772 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2498,Z7479,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z320 71),(R Z4184 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u52 Z983 52),Z5160,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1921,Z6744,Z1921,Z1921⟩,⟨(R u63 Z2833 63),Z7800,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4548 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u100 100),Z6917,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3323⟩,⟨⟨Z632,Z4852,Z632,Z632⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5469,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2296,Z7185,Z2296,Z2296⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z5040 u124 124),Z864,Z864⟩,⟨Z1803,Z5818,Z1803,Z1803⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7598,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4272,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1954,Z6789,Z1954,Z1954⟩,(R Z2875 u127 127)⟩,⟨⟨Z538,(R Z4665 u124 124),Z538,Z538⟩,⟨(R u32 Z1197 32),Z5369,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6955,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3384⟩,⟨⟨Z675,Z4885,Z675,Z675⟩,⟨(R Z1471 u61 61),(R Z5506 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7264,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4044 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z913 u66 66),Z5079,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z1827 36),Z5854,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2671 52),Z7672,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4305 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1072,Z5225,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z560 28),(R Z4716 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1234 u96 96),Z5392,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7022,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),Z4921,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),(R Z5582 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),Z7332,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z774 32),Z4956,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5753,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2472,Z7456,Z2472,Z2472⟩⟩,⟨⟨(R Z298 u66 66),Z4126,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z969,Z5108,Z969,Z969⟩,⟨Z1898,Z6713,Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),Z7778,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z467,Z4396,Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5305 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2047 36),Z6890,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z598 u92 92),Z4793,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1349 28),Z5424,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,Z7079,Z2261,Z2261⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z810 u96 96),Z5015,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1729,Z5779,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z7503,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5170 u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨(R u63 Z2840 63),Z7812,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z499,Z4574,Z499,Z499⟩,⟨(R u71 Z1165 71),Z5332,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,Z3335⟩,⟨⟨Z644,Z4859,Z644,Z644⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5479 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2306,Z7212,Z2306,Z2306⟩,Z3613⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3984,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z884,Z5047,Z884,Z884⟩,⟨(R Z1814 u100 100),Z5825,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2620 52),Z7634,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4282,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z5201,Z1041,Z1041⟩,⟨(R Z1972 u110 110),Z6806,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u52 Z2884 52)⟩,⟨⟨Z544,Z4680,Z544,Z544⟩,⟨Z1205,Z5376,Z1205,Z1205⟩,⟨Z2194,Z6976,Z2194,Z2194⟩,Z3390⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨Z1487,Z5544,Z1487,Z1487⟩,⟨(R u62 Z2358 62),Z7268,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3712⟩⟩,⟨⟨⟨Z247,Z4060,Z247,Z247⟩,⟨Z938,Z5083,Z938,Z938⟩,⟨(R u36 Z1831 36),(R Z5860 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2677 52),Z7698,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1076,(R Z5233 u124 124),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6859,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4736,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5397,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7048,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3469⟩,⟨⟨(R u7 Z723 7),Z4933,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1556 32),Z5711,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2429,Z7362,Z2429,Z2429⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z785,Z4962,Z785,Z785⟩,⟨(R u1 Z1666 1),(R Z5759 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z7463,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4136,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z973,Z5143,Z973,Z973⟩,⟨Z1903,Z6723,Z1903,Z1903⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7786,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z473,Z4412,Z473,Z473⟩,⟨(R u7 Z1135 7),Z5316,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z6895,Z2070,Z2070⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z615,Z4799,Z615,Z615⟩,⟨(R u89 Z1381 89),Z5454,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2275,Z7137,Z2275,Z2275⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z5023,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5794 u124 124),Z1755,Z1755⟩,⟨(R u57 Z2525 57),Z7518,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4244,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1008,Z5180,Z1008,Z1008⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,⟨Z2855,Z7829,Z2855,Z2855⟩⟩,⟨⟨Z518,(R Z4614 u124 124),Z518,Z518⟩,⟨(R u71 Z1172 71),Z5336,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,Z6935,Z2154,Z2154⟩,Z3355⟩,⟨⟨Z650,Z4868,Z650,Z650⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5490,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2318 u61 61),Z7239,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3996,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z894,Z5057,Z894,Z894⟩,⟨(R u36 Z1819 36),(R Z5835 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),Z7642,(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z361 71),Z4290,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,(R Z5206 u124 124),Z1051,Z1051⟩,⟨(R (R Z1976 u110 110) u118 118),Z6820,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u28 Z549 28),(R Z4687 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1220,(R Z5380 u124 124),Z1220,Z1220⟩,⟨Z2210,Z6987,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4899 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1507 62),(R Z5557 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2365 62),Z7296,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3719⟩⟩,⟨⟨⟨Z267,Z4082,Z267,Z267⟩,⟨Z943,Z5088,Z943,Z943⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6041,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2681 52),Z7704,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4340,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1088,(R Z5266 u124 124),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6865,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z577,Z4748,Z577,Z577⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5403,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2245,Z7059,Z2245,Z2245⟩,Z3495⟩,⟨⟨(R u71 Z739 71),Z4941,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1566 63),Z5717,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2438,Z7369,Z2438,Z2438⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z797,Z4976,Z797,Z797⟩,⟨(R u65 Z1698 65),(R Z5766 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2488 128),Z7470,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4176,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z978 28),Z5150,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1911,Z6732,Z1911,Z1911⟩,⟨Z2825,Z7793,Z2825,Z2825⟩⟩,⟨⟨Z482,Z4528,Z482,Z482⟩,⟨(R u7 Z1143 7),Z5320,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z6900,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3317⟩,⟨⟨Z626,(R Z4811 u124 124),Z626,Z626⟩,⟨(R u28 Z1397 28),Z5464,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7164,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5032,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5805 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R Z2585 u54 54),Z7571,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z333 71),Z4254,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5188 u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1948 u54 54),Z6784,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2864⟩,⟨⟨Z525,Z4636,Z525,Z525⟩,⟨Z1182,Z5365,Z1182,Z1182⟩,⟨Z2162,Z6940,Z2162,Z2162⟩,Z3375⟩,⟨⟨Z654,Z4876,Z654,Z654⟩,⟨Z1455,Z5496,Z1455,Z1455⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7258,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z903,(R Z5071 u124 124),Z903,Z903⟩,⟨(R u36 Z1823 36),(R Z5845 u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7656,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z4298,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,Z5214,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u28 Z554 28),(R Z4703 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1229 u96 96),Z5386,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2220,Z7004,Z2220,Z2220⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z4911,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5573,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2402,Z7301,Z2402,Z2402⟩,Z3737⟩⟩,⟨⟨⟨Z271,Z4098,Z271,Z271⟩,⟨Z950,Z5094,Z950,Z950⟩,⟨Z1871,Z6089,Z1871,Z1871⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7723,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R Z1102 u54 54),Z5272,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z585,(R Z4766 u124 124),Z585,Z585⟩,⟨(R u28 Z1300 28),Z5408,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2251 36),Z7064,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3503⟩,⟨⟨(R u71 Z746 71),Z4945,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5730 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2450 u127 127),Z7392,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z4950 u124 124),Z758,Z758⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5745 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2459,Z7441,Z2459,Z2459⟩⟩,⟨⟨(R Z294 u66 66),(R Z4114 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z966,Z5099,Z966,Z966⟩,⟨Z1894,Z6585,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z7772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z457,(R Z4364 u124 124),Z457,Z457⟩,⟨(R Z1123 u94 94),(R Z5296 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),Z6887,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u62 Z3190 62)⟩,⟨⟨(R Z595 u92 92),Z4785,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1341,(R Z5415 u124 124),Z1341,Z1341⟩,⟨(R u36 Z2257 36),Z7076,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u96 96),Z5007,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1724 36),Z5774,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u128 Z2499 128),Z7483,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4192,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u52 Z986 52),(R Z5163 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1922,Z6749,Z1922,Z1922⟩,⟨(R u63 Z2834 63),Z7808,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z491 u66 66),Z4562,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1158 71),(R Z5325 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6920,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325⟩,⟨⟨Z635,Z4853,Z635,Z635⟩,⟨(R u28 Z1404 28),(R Z5471 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2297,Z7193,Z2297,Z2297⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,Z5042,Z877,Z877⟩,⟨Z1805,Z5819,Z1805,Z1805⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7602,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4274,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1028,Z5198,Z1028,Z1028⟩,⟨Z1957,Z6790,Z1957,Z1957⟩,(R Z2876 u127 127)⟩,⟨⟨Z540,(R Z4666 u124 124),Z540,Z540⟩,⟨Z1198,(R Z5371 u124 124),Z1198,Z1198⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z6971,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3385⟩,⟨⟨Z676,Z4886,Z676,Z676⟩,⟨(R (R Z1472 u25 25) u61 61),(R Z5540 u124 124),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R u62 Z2351 62),Z7265,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4052,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z914 u66 66),Z5080,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5855 u124 124),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7675,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1073,Z5228,Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z562 28),(R Z4722 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5393,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7031,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),Z4922,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5584 u124 124),Z1553,Z1553⟩,⟨(R u63 Z2415 63),Z7334,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z775 32),Z4958,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5754,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2475 u64 64),Z7457,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4128,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z970,(R Z5113 u124 124),Z970,Z970⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨(R Z2745 u61 61),Z7779,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z469,Z4400,Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5308 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2054,Z6892,Z2054,Z2054⟩,(R u63 Z3231 63)⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u36 Z2262 36),Z7111,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z5016,Z811,Z811⟩,⟨Z1743,(R Z5781 u124 124),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z7505,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z997,Z5173,Z997,Z997⟩,⟨Z1928,Z6759,Z1928,Z1928⟩,⟨Z2848,Z7823,Z2848,Z2848⟩⟩,⟨⟨Z503,Z4580,Z503,Z503⟩,⟨(R u71 Z1167 71),Z5333,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z6926,Z2138,Z2138⟩,Z3351⟩,⟨⟨Z646,Z4860,Z646,Z646⟩,⟨(R u28 Z1409 28),Z5481,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2310,Z7227,Z2310,Z2310⟩,Z3615⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,⟨Z885,(R Z5049 u124 124),Z885,Z885⟩,⟨(R Z1815 u100 100),(R Z5826 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2623 52),Z7636,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4284,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,Z5202,Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z6807,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u52 Z2885 52)⟩,⟨⟨Z545,Z4684,Z545,Z545⟩,⟨Z1209,Z5377,Z1209,Z1209⟩,⟨Z2196,Z6978,Z2196,Z2196⟩,Z3422⟩,⟨⟨Z689,(R Z4892 u124 124),Z689,Z689⟩,⟨(R u89 Z1490 89),Z5545,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u62 Z2360 62),Z7273,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3713⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,⟨Z940,Z5084,Z940,Z940⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5864 u124 124),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7699,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z6860,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z573,Z4741,Z573,Z573⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5398,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,Z3470⟩,⟨⟨(R u7 Z725 7),(R Z4935 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5712,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2431,Z7364,Z2431,Z2431⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z788,(R Z4964 u124 124),Z788,Z788⟩,⟨(R u1 Z1672 1),Z5761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z7464,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z309 7),Z4148,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u52 Z974 52),(R Z5146 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1905,Z6725,Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),Z7787,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z476,(R Z4414 u124 124),Z476,Z476⟩,⟨(R u7 Z1137 7),Z5317,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z620,Z4807,Z620,Z620⟩,⟨Z1384,Z5456,Z1384,Z1384⟩,⟨Z2281,Z7142,Z2281,Z2281⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z830 1),Z5025,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5798,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2560,Z7531,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),(R Z4246 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1017 u92 92),(R Z5181 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1942,Z6765,Z1942,Z1942⟩,⟨Z2857,Z7833,Z2857,Z2857⟩⟩,⟨⟨Z519,(R Z4616 u124 124),Z519,Z519⟩,⟨(R u71 Z1174 71),(R Z5338 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z6937,Z2157,Z2157⟩,Z3357⟩,⟨⟨Z651,Z4869,Z651,Z651⟩,⟨(R u28 Z1414 28),(R Z5492 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2319 u61 61),Z7241,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4008,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z897,Z5058,Z897,Z897⟩,⟨(R u36 Z1820 36),Z5838,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),Z7652,(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),Z4292,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,Z5208,Z1053,Z1053⟩,⟨Z1977,Z6822,Z1977,Z1977⟩,(R u128 Z2912 128)⟩,⟨⟨Z551,(R Z4688 u124 124),Z551,Z551⟩,⟨Z1221,Z5382,Z1221,Z1221⟩,⟨Z2212,Z6988,Z2212,Z2212⟩,Z3428⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4901 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),Z5562,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),Z7298,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3722⟩⟩,⟨⟨⟨Z268,Z4092,Z268,Z268⟩,⟨Z945,Z5091,Z945,Z945⟩,⟨(R u36 Z1836 36),Z6057,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7708,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1098 u54 54),Z5269,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2018 71),Z6866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z579,(R Z4749 u124 124),Z579,Z579⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5404,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R u36 Z2247 36),Z7060,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3498⟩,⟨⟨(R u71 Z740 71),Z4942,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z5723 u124 124),Z1591,Z1591⟩,⟨Z2440,Z7373,Z2440,Z2440⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z799,(R Z4977 u124 124),Z799,Z799⟩,⟨(R (R Z1706 u105 105) u113 113),Z5768,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2489,Z7471,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z4180,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5152,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1914,Z6733,Z1914,Z1914⟩,⟨Z2826,Z7795,Z2826,Z2826⟩⟩,⟨⟨Z485,Z4532,Z485,Z485⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6909,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3318⟩,⟨⟨Z628,Z4820,Z628,Z628⟩,⟨(R u28 Z1398 28),Z5465,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7167,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R Z5034 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5809 u124 124),Z1765,Z1765⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z7572,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4255,Z334,Z334⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5190 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1949 u54 54),Z6785,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R Z2872 u127 127)⟩,⟨⟨Z526,(R Z4644 u124 124),Z526,Z526⟩,⟨(R u32 Z1193 32),Z5366,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2177,Z6942,Z2177,Z2177⟩,Z3376⟩,⟨⟨Z657,Z4877,Z657,Z657⟩,⟨Z1461,(R Z5497 u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7260,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4028,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z905,Z5073,Z905,Z905⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5848 u124 124),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2667 52),Z7659,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4300,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1064,Z5215,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z555,(R Z4704 u124 124),Z555,Z555⟩,⟨(R Z1230 u96 96),(R Z5388 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2222,Z7005,Z2222,Z2222⟩,Z3446⟩,⟨⟨(R u7 Z710 7),Z4914,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5574,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u63 Z2404 63),Z7303,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3738⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,⟨Z952,Z5095,Z952,Z952⟩,⟨Z1874,Z6257,Z1874,Z1874⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7727,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z450,Z4356,Z450,Z450⟩,⟨Z1103,(R Z5275 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z587,Z4768,Z587,Z587⟩,⟨(R u28 Z1302 28),Z5409,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2253 36),Z7071,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3505⟩,⟨⟨(R u71 Z748 71),Z4946,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5732,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),Z7435,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z770 32),Z4952,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5748 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2461,Z7453,Z2461,Z2461⟩⟩,⟨⟨(R Z295 u66 66),(R Z4116 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z967,(R Z5100 u124 124),Z967,Z967⟩,⟨Z1895,Z6589,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z7775,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z458,Z4380,Z458,Z458⟩,⟨(R (R Z1124 u94 94) u118 118),Z5298,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2044,Z6888,Z2044,Z2044⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z596 u92 92),Z4788,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1346 28),Z5421,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2259 36),Z7077,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u96 96),(R Z5010 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1726 36),Z5776,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u128 Z2500 128),Z7487,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4196,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z987 28),Z5165,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1923,Z6755,Z1923,Z1923⟩,⟨(R u63 Z2836 63),Z7809,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z492 u66 66),Z4564,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1161 71),Z5329,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨Z638,Z4856,Z638,Z638⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5473,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2300,Z7198,Z2300,Z2300⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3978,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,Z5044,Z879,Z879⟩,⟨Z1808,(R Z5821 u124 124),Z1808,Z1808⟩,⟨Z2613,Z7604,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z4276,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,Z5199,Z1032,Z1032⟩,⟨Z1963,Z6794,Z1963,Z1963⟩,(R Z2877 u127 127)⟩,⟨⟨Z541,(R Z4667 u124 124),Z541,Z541⟩,⟨(R u32 Z1200 32),Z5374,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6973,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z677,(R Z4887 u124 124),Z677,Z677⟩,⟨(R u89 Z1484 89),Z5542,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u62 Z2354 62),Z7266,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z915 u66 66),Z5081,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u36 Z1829 36),Z5857,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7682,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z386,(R Z4307 u124 124),Z386,Z386⟩,⟨Z1074,Z5230,Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z563 28),(R Z4724 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5394,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7038,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3456⟩,⟨⟨(R u7 Z720 7),Z4923,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1554 32),Z5709,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2423,Z7336,Z2423,Z2423⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z777 32),Z4959,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5755,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2477 u64 64),Z7458,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4130,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z971,Z5138,Z971,Z971⟩,⟨Z1900,Z6716,Z1900,Z1900⟩,⟨Z2761,Z7781,Z2761,Z2761⟩⟩,⟨⟨Z470,Z4404,Z470,Z470⟩,⟨Z1129,(R Z5310 u124 124),Z1129,Z1129⟩,⟨Z2058,Z6893,Z2058,Z2058⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z603,Z4795,Z603,Z603⟩,⟨(R u89 Z1378 89),Z5426,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2269,Z7121,Z2269,Z2269⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5784 u124 124),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z7508,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4236,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z999,(R Z5176 u124 124),Z999,Z999⟩,⟨Z1931,Z6760,Z1931,Z1931⟩,⟨Z2852,Z7824,Z2852,Z2852⟩⟩,⟨⟨Z514,(R Z4582 u124 124),Z514,Z514⟩,⟨(R u71 Z1169 71),Z5334,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6928,Z2145,Z2145⟩,Z3352⟩,⟨⟨Z647,Z4861,Z647,Z647⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5486 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2313,Z7231,Z2313,Z2313⟩,Z3619⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,⟨Z891,(R Z5052 u124 124),Z891,Z891⟩,⟨(R Z1816 u100 100),(R Z5830 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,Z7637,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z343 7),Z4286,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z5203,Z1046,Z1046⟩,⟨(R (R Z1974 u110 110) u118 118),Z6809,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2888⟩,⟨⟨Z546,(R Z4685 u124 124),Z546,Z546⟩,⟨Z1212,Z5378,Z1212,Z1212⟩,⟨Z2198,Z6983,Z2198,Z2198⟩,Z3424⟩,⟨⟨(R Z699 u94 94),(R Z4896 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5547,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z7278,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3715⟩⟩,⟨⟨⟨Z263,Z4068,Z263,Z263⟩,⟨Z941,Z5085,Z941,Z941⟩,⟨(R u36 Z1833 36),(R Z5866 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2679 52),Z7701,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z574,Z4743,Z574,Z574⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5399,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2243,Z7053,Z2243,Z2243⟩,Z3488⟩,⟨⟨(R u71 Z733 71),Z4937,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5714,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2432,Z7366,Z2432,Z2432⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4969,Z791,Z791⟩,⟨(R u65 Z1689 65),Z5762,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2486 128),Z7465,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z976,Z5148,Z976,Z976⟩,⟨Z1908,Z6726,Z1908,Z1908⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7788,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z478,(R Z4416 u124 124),Z478,Z478⟩,⟨(R u7 Z1139 7),Z5318,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z6897,Z2072,Z2072⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z621,Z4808,Z621,Z621⟩,⟨(R (R Z1392 u92 92) u123 123),Z5457,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7148,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z5027 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5800 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u52 Z2563 52),Z7534,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4248 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5184,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1945 u54 54),Z6770,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2858,Z7837,Z2858,Z2858⟩⟩,⟨⟨Z522,Z4624,Z522,Z522⟩,⟨(R u71 Z1175 71),Z5363,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z6938,Z2159,Z2159⟩,Z3372⟩,⟨⟨Z652,Z4870,Z652,Z652⟩,⟨(R u28 Z1418 28),Z5494,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2320 u61 61),Z7243,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4010,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z899,Z5062,Z899,Z899⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5839,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),Z7654,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4295,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1054,Z5211,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 Z2913 128)⟩,⟨⟨(R u28 Z552 28),Z4696,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1224,Z5383,Z1224,Z1224⟩,⟨Z2213,Z7001,Z2213,Z2213⟩,Z3430⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4905,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),(R Z5564 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2368 62),Z7299,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3733⟩⟩,⟨⟨⟨Z269,Z4094,Z269,Z269⟩,⟨Z947,Z5092,Z947,Z947⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6065,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7714,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4346,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R Z1100 u54 54),Z5270,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2019 71),Z6868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z581,Z4752,Z581,Z581⟩,⟨(R u89 Z1282 89),Z5405,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2248,Z7061,Z2248,Z2248⟩,Z3500⟩,⟨⟨(R u71 Z742 71),Z4943,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),Z5725,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2448 u127 127),Z7383,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z802,Z5002,Z802,Z802⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u128 Z2490 128),Z7473,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4182 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u52 Z980 52),(R Z5155 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1919,Z6739,Z1919,Z1919⟩,⟨(R u63 Z2827 63),Z7798,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z487 u66 66),Z4540,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1146 7),Z5322,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z6911,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z629,Z4823,Z629,Z629⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5466,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7176,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u89 (R u65 Z851 65) 89),Z5036,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u36 Z1773 36),(R Z5812 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z7577,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4256,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5193,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1950 u54 54),Z6786,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2873 u127 127)⟩,⟨⟨Z529,Z4652,Z529,Z529⟩,⟨Z1194,Z5367,Z1194,Z1194⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z6943,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3378⟩,⟨⟨Z661,(R Z4881 u124 124),Z661,Z661⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z5501 u124 124),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7261,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4036,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z908,Z5077,Z908,Z908⟩,⟨(R u36 Z1825 36),(R Z5850 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2668 52),Z7668,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z367 71),Z4302,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1067,Z5216,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6851,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z556 28),Z4712,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1232 u96 96),Z5390,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,Z7006,Z2224,Z2224⟩,Z3447⟩,⟨⟨(R u7 Z713 7),Z4916,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1518 62),(R Z5575 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2407 63),Z7304,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3739⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,⟨Z958,Z5096,Z958,Z958⟩,⟨Z1879,Z6313,Z1879,Z1879⟩,⟨Z2719,Z7769,Z2719,Z2719⟩⟩,⟨⟨Z452,Z4360,Z452,Z452⟩,⟨Z1105,(R Z5283 u124 124),Z1105,Z1105⟩,⟨Z2024,Z6884,Z2024,Z2024⟩,(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨Z590,Z4778,Z590,Z590⟩,⟨(R Z1313 u25 25),(R Z5410 u124 124),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨Z2254,Z7073,Z2254,Z2254⟩,Z3506⟩,⟨⟨(R u71 Z749 71),Z4947,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5736 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),Z7437,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,Z4955,Z771,Z771⟩,⟨(R u32 Z1614 32),(R Z5750 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,Z7454,Z2463,Z2463⟩⟩,⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z968,Z5105,Z968,Z968⟩,⟨Z1897,Z6597,Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),Z7777,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4392,Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5301 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2045,Z6889,Z2045,Z2045⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4792,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1347 28),Z5423,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2260 36),Z7078,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3527⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3876,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z809 u96 96),Z5014,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1727 36),(R Z5777 u124 124),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2502 u110 110),Z7498,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z324 71),Z4200,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5167,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨(R u63 Z2839 63),Z7811,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,Z4566,Z493,Z493⟩,⟨(R u71 Z1163 71),Z5330,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6924,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨Z641,(R Z4857 u124 124),Z641,Z641⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5475,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2304,Z7199,Z2304,Z2304⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,⟨Z882,(R Z5045 u124 124),Z882,Z882⟩,⟨(R Z1813 u100 100),Z5823,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2619 52),Z7608,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4280,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1038,Z5200,Z1038,Z1038⟩,⟨(R (R Z1971 u110 110) u118 118),Z6797,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2878⟩,⟨⟨Z543,(R Z4668 u124 124),Z543,Z543⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨Z2189,Z6975,Z2189,Z2189⟩,Z3388⟩,⟨⟨Z678,Z4890,Z678,Z678⟩,⟨(R u89 Z1485 89),Z5543,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R u62 Z2356 62),Z7267,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4058,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,Z5082,Z917,Z917⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5858 u124 124),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7697,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z387,(R Z4308 u124 124),Z387,Z387⟩,⟨Z1075,Z5231,Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩,⟨⟨(R u28 Z565 28),Z4735,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5395 u124 124),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R Z2240 u123 123),Z7046,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3458⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1555 32),Z5710,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2428,Z7344,Z2428,Z2428⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,Z4960,Z780,Z780⟩,⟨Z1659,Z5757,Z1659,Z1659⟩,⟨(R Z2478 u64 64),Z7460,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z972 28),Z5141,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1902,Z6722,Z1902,Z1902⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7783,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨Z472,Z4408,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5313,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z6894,Z2059,Z2059⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z609,(R Z4797 u124 124),Z609,Z609⟩,⟨(R u89 Z1379 89),(R Z5429 u124 124),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2272,Z7123,Z2272,Z2272⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z5019 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5786 u124 124),Z1746,Z1746⟩,⟨(R u57 Z2524 57),Z7513,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4240,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1002,Z5178,Z1002,Z1002⟩,⟨Z1933,Z6761,Z1933,Z1933⟩,⟨Z2854,Z7827,Z2854,Z2854⟩⟩,⟨⟨Z515,(R Z4584 u124 124),Z515,Z515⟩,⟨(R u71 Z1171 71),Z5335,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6934,Z2151,Z2151⟩,Z3353⟩,⟨⟨Z649,(R Z4866 u124 124),Z649,Z649⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5488,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2316 u61 61),Z7232,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3992,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z892,(R Z5054 u124 124),Z892,Z892⟩,⟨Z1817,(R Z5833 u124 124),Z1817,Z1817⟩,⟨Z2658,Z7639,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z344 7),Z4288,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,Z5204,Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),Z6818,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u52 Z2897 52)⟩,⟨⟨Z547,(R Z4686 u124 124),Z547,Z547⟩,⟨Z1215,Z5379,Z1215,Z1215⟩,⟨Z2207,Z6985,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4898,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5549 u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2364 62),Z7295,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3716⟩⟩,⟨⟨⟨Z265,Z4080,Z265,Z265⟩,⟨Z942,(R Z5086 u124 124),Z942,Z942⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5869 u124 124),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7702,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4332,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z576,Z4745,Z576,Z576⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5401 u124 124),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R u36 Z2244 36),Z7057,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3489⟩,⟨⟨(R u71 Z736 71),Z4938,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5715 u124 124),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2434,Z7367,Z2434,Z2434⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z4975,Z795,Z795⟩,⟨(R u65 Z1692 65),Z5764,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z7469,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z315 7),Z4164,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u52 Z977 52),Z5149,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1909,Z6731,Z1909,Z1909⟩,⟨(R (R Z2771 u113 113) u125 125),Z7791,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨Z479,Z4524,Z479,Z479⟩,⟨(R u7 Z1141 7),Z5319,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6898,Z2076,Z2076⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z625,Z4810,Z625,Z625⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5462 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2291 u124 124),Z7163,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z5030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5802,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u52 Z2576 52),Z7535,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4253,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1019 u116 116),(R Z5185 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1947 u54 54),Z6772,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2863,Z7843,Z2863,Z2863⟩⟩,⟨⟨Z523,Z4628,Z523,Z523⟩,⟨Z1177,Z5364,Z1177,Z1177⟩,⟨Z2161,Z6939,Z2161,Z2161⟩,Z3373⟩,⟨⟨Z653,(R Z4874 u124 124),Z653,Z653⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨Z2336,Z7257,Z2336,Z2336⟩,Z3663⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,⟨Z901,Z5068,Z901,Z901⟩,⟨(R u36 Z1822 36),(R Z5841 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7655,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z364 71),Z4296,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1056,Z5212,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2914⟩,⟨⟨Z553,(R Z4701 u124 124),Z553,Z553⟩,⟨Z1227,Z5384,Z1227,Z1227⟩,⟨Z2214,Z7003,Z2214,Z2214⟩,Z3443⟩,⟨⟨Z705,Z4906,Z705,Z705⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5570 u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2401,Z7300,Z2401,Z2401⟩,Z3735⟩⟩,⟨⟨⟨Z270,Z4096,Z270,Z270⟩,⟨Z948,Z5093,Z948,Z948⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6081,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2684 52),Z7717,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4348,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R Z1101 u54 54),Z5271,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2021 71),Z6869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z583,Z4753,Z583,Z583⟩,⟨Z1288,(R Z5406 u124 124),Z1288,Z1288⟩,⟨(R u36 Z2250 36),Z7062,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3501⟩,⟨⟨(R u71 Z745 71),Z4944,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5728,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2449,Z7385,Z2449,Z2449⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z805 u96 96),Z5005,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1714 36),Z5770,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u128 Z2497 128),Z7474,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4183 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z982,Z5158,Z982,Z982⟩,⟨Z1920,Z6743,Z1920,Z1920⟩,⟨(R u63 Z2830 63),Z7799,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z488 u66 66),Z4544,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1148 7),Z5323,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u100 100),Z6912,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3322⟩,⟨⟨Z631,(R Z4824 u124 124),Z631,Z631⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5467,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2295,Z7179,Z2295,Z2295⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3966 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5038,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1791,(R Z5814 u124 124),Z1791,Z1791⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z7597,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4270,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,Z5194,Z1023,Z1023⟩,⟨Z1951,Z6788,Z1951,Z1951⟩,Z2874⟩,⟨⟨Z535,Z4660,Z535,Z535⟩,⟨Z1195,Z5368,Z1195,Z1195⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z6950,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z663,Z4883,Z663,Z663⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z5504 u124 124),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7262,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4040,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z911 u66 66),Z5078,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5853,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7669,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4304,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1070,(R Z5220 u124 124),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6852,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z558 28),(R Z4714 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1233 u96 96),Z5391,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2233,Z7008,Z2233,Z2233⟩,Z3451⟩,⟨⟨(R u7 Z714 7),(R Z4919 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1519 62),(R Z5579 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2411 63),Z7317,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3741⟩⟩,⟨⟨⟨Z289,Z4106,Z289,Z289⟩,⟨Z961,Z5097,Z961,Z961⟩,⟨Z1885,Z6457,Z1885,Z1885⟩,⟨Z2731,Z7770,Z2731,Z2731⟩⟩,⟨⟨Z453,(R Z4362 u124 124),Z453,Z453⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R Z593 u92 92),(R Z4782 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u89 Z1322 89),Z5412,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨Z2255,Z7074,Z2255,Z2255⟩,Z3519⟩,⟨⟨(R u71 Z751 71),Z4948,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z5738,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2453 u127 127),Z7439,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35886 ok35886)
