import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915279751708696) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 1117009268034928694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (lf 3514795)) (node (node (lf 6346382602072256233604) (lf 136354743484440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 1026940574693621850) (lf 12550856883) (lf 12550856883)) (node (lf 14564376788) (lf 7969741118750436147220) (lf 14564376788) (lf 14564376788)) (lf 3244363)) (node (node (lf 84022336846697872777953286) (lf 8634103132980131954716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460897) (lf 8634112172065223917654) (lf 12953460897) (lf 12953460897)) (node (lf 8634112179769926238370) (lf 7231916400593078714404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9060286488)) (node (node (lf 10805829783) (lf 117660629778484) (lf 10805829783) (lf 10805829783)) (node (lf 129207314768067) (lf 90170691190816) (lf 129207314768067) (lf 129207314768067)) (lf 1958123) (lf 1053944576715079738))) (node (node (node (lf 7158066364012550996100) (lf 105565330522136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1053947878404079674) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 6789095450437302304780) (lf 121510330785989) (lf 121510330785989)) (lf 3408153)) (node (node (lf 1695879) (lf 1026906483658752028) (lf 1695879) (lf 1695879)) (node (lf 11437512781245968695318) (lf 136353132675144) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245001371) (lf 6272613643467817746454) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 48932092846103) (lf 1116992774689177644) (lf 48932092846103) (lf 48932092846103)) (node (lf 1613893) (lf 16443326538) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 7453277330577507614758) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771235688476)) (node (node (lf 105563922088092) (lf 1053954470104891444) (lf 105563922088092) (lf 105563922088092)) (node (lf 114912724082829) (lf 114360215797796) (lf 114912724082829) (lf 114912724082829)) (lf 1712305) (lf 119856096297032))) (node (node (node (lf 319495) (lf 116561118134296) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 1117010367815008314) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 7453250294686092181516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260715)) (node (node (lf 14027071633) (lf 918839887569453084) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 1053967664244621384) (lf 3825639449) (lf 3825639449)) (node (lf 6376087583) (lf 6125039693076896153626) (lf 6376087583) (lf 6376087583)) (lf 3457383)) (node (node (lf 120409073885339) (lf 1026915279751938092) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026937276495052932) (lf 111060070252556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644882660) (lf 7969822198936891752496) (lf 16644882660) (lf 16644882660)) (lf 1035922481624170540)) (node (node (lf 8338730055520019054755) (lf 1053967664244621364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 107763951239216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691) (lf 1026937272601968724))) (node (node (node (lf 42334217707533) (lf 963886874261880856) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433767) (lf 963882483328925772) (lf 1433767) (lf 1433767)) (node (lf 9076770979996205891734) (lf 6272586620770541846548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359035)) (node (node (lf 1220629) (lf 1117004868243521564) (lf 1220629) (lf 1220629)) (node (lf 12953542839) (lf 1117021364139409484) (lf 12953542839) (lf 12953542839)) (node (lf 5973352481) (lf 7674611234566125731872) (lf 5973352481) (lf 5973352481)) (lf 3187075)) (node (node (lf 121506572230797) (lf 100060390408244) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 90170020102166) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 8781623070961850581072) (lf 1941739) (lf 1941739)) (lf 100064618414134)) (node (node (lf 819750800901554310) (lf 136352328237110) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 118760409858116) (lf 14966972615) (lf 14966972615)) (lf 16577781943) (lf 136354878021734)))) (node (node (node (node (lf 1204357) (lf 102258474123288) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 1117010367546572854) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 7453151215494289850380) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 774704901304713244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 1035953271506518116) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7674611227969055965204) (lf 1794139) (lf 1794139)) (lf 3490125)) (node (node (lf 118209782145171) (lf 1117021360918183964) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 8634112174264247173210) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 7969786163542802956324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 117656804573208)) (node (node (lf 1302683) (lf 128655746220084) (lf 1302683) (lf 1302683)) (node (lf 8634058123378647646346) (lf 107762877497376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1958095) (lf 117660630179926))) (node (node (node (lf 4630618117) (lf 963870381587218456) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 963872580610621498) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307415701) (lf 6051252709085342334988) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 7600842271574581133446) (lf 864791194482688028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 1035944469373550664) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 6272631657866327261206) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539291)) (node (node (lf 48932092911641) (lf 918839888643194924) (lf 48932092911641) (lf 48932092911641)) (node (lf 55531042086981) (lf 1103483074781839396) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007367) (lf 7969885243834116915238) (lf 15504007367) (lf 15504007367)) (lf 981870490002604060)) (node (node (lf 2617548835) (lf 1026937269984591924) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 101166210285606) (lf 121509793849485) (lf 121509793849485)) (lf 811059) (lf 16644104264))) (node (node (node (lf 1630343) (lf 126456722931736) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1117018064396517434) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 7231952416195958210572) (lf 122610110881991) (lf 122610110881991)) (lf 3522861)) (node (node (lf 1812111379) (lf 1035933477881298972) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 136355146186824) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245099679) (lf 7969714100451206758426) (lf 122610245099679) (lf 122610245099679)) (lf 3457387)) (node (node (lf 8043492070650799079562) (lf 1117004869317263404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47833655337027) (lf 87970862596116) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098538) (lf 7674728341350577111096) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064886702132)) (node (node (lf 6778429477) (lf 136355146186804) (lf 6778429477) (lf 6778429477)) (node (lf 7449747535) (lf 118759067680816) (lf 7449747535) (lf 7449747535)) (lf 2007253) (lf 136353670029396))) (node (node (node (lf 80999653353768227677749252) (lf 1053958868151468056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227842879504) (lf 1053954475876499532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973401685) (lf 6789122476433113088020) (lf 5973401685) (lf 5973401685)) (lf 3506491)) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953510047) (lf 8412697198885266473044) (lf 12953510047) (lf 12953510047)) (node (lf 6913040483) (lf 7969876233336327274528) (lf 6913040483) (lf 6913040483)) (lf 9059893259)) (node (node (lf 121506572181645) (lf 1026920777309929524) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101460473106039095364) (lf 107762206408726) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1941733) (lf 954863185621057590)) (node (node (lf 8486322024707295297670) (lf 981884780365283382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465225) (lf 114362497499206) (lf 5436465225) (lf 5436465225)) (lf 1121531563521802424) (lf 105563585478680)))) (node (node (node (node (lf 1335431) (lf 116553870114840) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 1117019163639726134) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 6051207673089068548108) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 1302673) (lf 8412490002516081475612) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869908) (lf 136354878455910) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224209946) (lf 7674728321559367811092) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424597)) (node (node (lf 963870385950048390) (lf 954857684640104492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 1117021365750022244) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7969822192339821985828) (lf 15369789605) (lf 15369789605)) (lf 126452897726488)) (node (node (lf 1826975) (lf 117653516124212) (lf 1826975) (lf 1826975)) (node (lf 44535388921869) (lf 118757993938976) (lf 44535388921869) (lf 44535388921869)) (lf 16040943791) (lf 126456723234918))) (node (node (node (lf 11074117765) (lf 136351656099864) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 1053944574500208698) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 7969714092754625363980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785)) (node (node (lf 5435957261) (lf 8043600157037493141532) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 1026938369496236104) (lf 12282388647) (lf 12282388647)) (node (lf 14832853149) (lf 7453232285785140805654) (lf 14832853149) (lf 14832853149)) (lf 3391845)) (node (node (lf 32437539397651) (lf 1026926279700283436) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182403) (lf 82472767504396) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 7674638261661448142890) (lf 16577781959) (lf 16577781959)) (lf 819749699509993516)) (node (node (lf 11476967587) (lf 981902372551442484) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 114360350015526) (lf 130306155323533) (lf 130306155323533)) (lf 2007267) (lf 963882479772155980))) (node (node (node (lf 352267) (lf 116553870278680) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 116561118134344) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 8191183108030599725068) (lf 119311441649815) (lf 119311441649815)) (lf 3424565)) (node (node (lf 12013707411) (lf 954848888547246108) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8486466156383682871372) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 8191102050933888303130) (lf 14967038111) (lf 14967038111)) (lf 3309935)) (node (node (lf 1286173) (lf 1117010366875484204) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 101165002326036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 7969930289725995352120) (lf 131407411962059) (lf 131407411962059)) (lf 117657073008692)) (node (node (lf 94569074278532) (lf 105565330669622) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 111063023042616) (lf 7449731143) (lf 7449731143)) (lf 7986667575) (lf 1026940571136852058))) (node (node (node (lf 95117487743109) (lf 1035945568885194776) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 1026937276158738516) (lf 12953460909) (lf 12953460909)) (node (lf 5973401625) (lf 6272631656766815633428) (lf 5973401625) (lf 5973401625)) (lf 3195205)) (node (node (lf 85771907383428) (lf 8412679153700431380508) (lf 85771907383428) (lf 85771907383428)) (node (lf 1532087) (lf 1117018066141347924) (lf 1532087) (lf 1532087)) (node (lf 15772459235) (lf 7231871364596804927524) (lf 15772459235) (lf 15772459235)) (lf 85771235328024)) (node (node (lf 990878240020267148) (lf 105565598990388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 118757322850326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909) (lf 981884783653765174)) (node (node (lf 3825606693) (lf 136351656247350) (lf 3825606693) (lf 3825606693)) (node (lf 14027432081) (lf 118760812511306) (lf 14027432081) (lf 14027432081)) (lf 16376496348) (lf 1026906483658555416)))) (node (node (node (node (lf 1597579) (lf 126450682724376) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 963875885856505914) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257522401300) (lf 8191029985643268849676) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157)) (node (node (lf 1433739) (lf 85766739230748) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 981896874993221704) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 5903651740395191353366) (lf 121510733439179) (lf 121510733439179)) (lf 3359063)) (node (node (lf 31337759301653) (lf 136350984994860) (lf 31337759301653) (lf 31337759301653)) (node (lf 15235342531) (lf 16442982432) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 7969885242734605287460) (lf 15369543845) (lf 15369543845)) (lf 774704907143184412)) (node (node (lf 106113677910173) (lf 128649974579252) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495237412451287052) (lf 101166076067876) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1958065) (lf 116557292929096))) (node (node (node (lf 13221798021) (lf 1035930175722176536) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 1117009268303364154) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 7969732107153134878732) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 10805715085) (lf 7896044218846057807900) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1035947767908483144) (lf 1515577) (lf 1515577)) (node (lf 995415378645057692) (lf 7674728322658879438870) (lf 995415378645057692) (lf 995415378645057692)) (lf 3539301)) (node (node (lf 87421711769747) (lf 918828887084433452) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182341) (lf 93467883945996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 7453367404769078444074) (lf 1892581) (lf 1892581)) (lf 954857688331354156)) (node (node (lf 12013854883) (lf 1026940568519524404) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 101166478721066) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023635) (lf 136353133191244))) (node (node (node (lf 1400971) (lf 16643588120) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 126456722931784) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 5903633724897170210836) (lf 122609976533143) (lf 122609976533143)) (lf 3359031)) (node (node (lf 14161207443) (lf 1035913683047874588) (lf 14161207443) (lf 14161207443)) (node (lf 12550824107) (lf 1117012568046256204) (lf 12550824107) (lf 12550824107)) (node (lf 778321) (lf 7453277323980437848090) (lf 778321) (lf 778321)) (lf 3424627)) (node (node (lf 18143888187405) (lf 1117018063456993324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 114359142055956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690218) (lf 7969885260326791331908) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 128652189450292)) (node (node (lf 1026915284114751620) (lf 981890284097585206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 130854232637496) (lf 16040730831) (lf 16040730831)) (lf 2023655) (lf 1035953267681312868))) (node (node (node (lf 112711552868493) (lf 1035947767908483096) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1026938375670366294) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 7453223277486374420500) (lf 48933972287513) (lf 48933972287513)) (lf 3408201)) (node (node (lf 954848892909928580) (lf 8412697168098940895260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499295) (lf 8486484176279750525014) (lf 1499295) (lf 1499295)) (node (lf 15504007363) (lf 7231889378995314442276) (lf 15504007363) (lf 15504007363)) (lf 100064618266648)) (node (node (lf 2080595991) (lf 136351924568116) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 101165404979226) (lf 120410282221763) (lf 120410282221763)) (lf 13503516619794991923246) (lf 1053942377691824182)) (node (node (lf 1400875) (lf 8043735279319965663286) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 122059750096976) (lf 6107603027) (lf 6107603027)) (lf 16510730462) (lf 94561490010136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 8043744286519220420662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (lf 3383707)) (node (node (lf 7526974222789667537028) (lf 1053968763756265496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1035947773948379226) (lf 12282388643) (lf 12282388643)) (node (lf 136354006221012) (lf 8191102047635353419796) (lf 136354006221012) (lf 136354006221012)) (lf 3375437)) (node (node (lf 84023517438318590189256710) (lf 1117018062383251484) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288670369) (lf 1117019165787209814) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069)) (lf 112159246352408)) (node (node (lf 1319071) (lf 119859653066804) (lf 1319071) (lf 1319071)) (node (lf 8043708269824413548682) (lf 91270202834976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823) (lf 136351925231674))) (node (node (node (lf 1089541) (lf 100060390408216) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 136352328269882) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 7231817308207136849932) (lf 121510330785941) (lf 121510330785941)) (lf 3490073)) (node (node (lf 1433759) (lf 1035913683047710748) (lf 1433759) (lf 1433759)) (node (lf 93696104703966975552176150) (lf 963886874261880904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999920078253867210) (lf 7305631311597431685142) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440987)) (node (node (lf 31338296188949) (lf 864793394579718188) (lf 31338296188949) (lf 31338296188949)) (node (lf 46734412161093) (lf 16443375696) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 7305793449980110340134) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 918820095219302428)) (node (node (lf 864779649745649808) (lf 136353132675124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 121509793849541) (lf 118758262374436) (lf 121509793849541) (lf 121509793849541)) (lf 130857723101360) (lf 125353654517832))) (node (node (node (lf 581639) (lf 117660629778456) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 1117012566838296634) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 7674611223571009454092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867)) (node (node (lf 14027202705) (lf 954868684588482588) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 136354743484488) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054863) (lf 6272613645666841002010) (lf 6376054863) (lf 6376054863)) (lf 3359083)) (node (node (lf 120409073901723) (lf 1035922479140896812) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412670172895966150788) (lf 118756651761676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 8191183127821809025072) (lf 1925227) (lf 1925227)) (lf 1053936880133685292)) (node (node (lf 1351717) (lf 136354743484468) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 108863462883376) (lf 1695823) (lf 1695823)) (lf 1108019663920054450) (lf 1035944471588290644))) (node (node (node (lf 24740957888517) (lf 981901273039798296) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452263) (lf 981896881838440524) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 6789095454835348815892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391803)) (node (node (lf 29139004497941) (lf 7896161312436369653788) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953542831) (lf 8412679184486756958292) (lf 12953542831) (lf 12953542831)) (node (lf 729121) (lf 7305739403486046912544) (lf 729121) (lf 729121)) (lf 3219847)) (node (node (lf 88521223348365) (lf 918834384642424884) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 91269531746326) (lf 48933166964805) (lf 48933166964805)) (lf 15906726117) (lf 100064886849590)) (node (node (lf 1035923583015338118) (lf 918834384642572342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 122058944790596) (lf 16040714439) (lf 16040714439)) (lf 16577650871) (lf 136355146457194)))) (node (node (node (node (lf 1335429) (lf 12885327896) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 8412697182392592056374) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 81605370723245044590002182) (lf 864785696924467228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 1053967670016032868) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909840411) (lf 7231916391796985692180) (lf 52232909840411) (lf 52232909840411)) (lf 3539277)) (node (node (lf 118209782210711) (lf 819749693805723692) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 1117019166055645274) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7231952429390097743908) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 117657073008664)) (node (node (lf 14966579355) (lf 16644571188) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478159274122) (lf 108862389141536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1958063) (lf 125357211574372))) (node (node (node (lf 2483200005) (lf 981884780365135896) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 981886979388538938) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510330671253) (lf 6272613637970259607564) (lf 121510330671253) (lf 121510330671253)) (lf 3440925)) (node (node (lf 1187857) (lf 819740898920677404) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 1053958868151468104) (lf 12416639143) (lf 12416639143)) (node (lf 999919527894007962) (lf 6493992586751244533782) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 84628054252200188107210772) (lf 954868685662224428) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926090784102505085681668) (lf 1103500666968145956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 7969930279830390702118) (lf 15504007335) (lf 15504007335)) (lf 1026906486276390940)) (node (node (lf 2885984291) (lf 1035944469373550644) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 107763280150566) (lf 121510062301381) (lf 121510062301381)) (lf 679987) (lf 16643588107))) (node (node (node (lf 1138699) (lf 128655746220056) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1117019163908161594) (lf 3288719399) (lf 3288719399)) (node (lf 135804653084887) (lf 7453313345080875483148) (lf 135804653084887) (lf 135804653084887)) (lf 3309873)) (node (node (lf 1812127763) (lf 1053947876390813724) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 7896161338824648720460) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 6125057707475405668378) (lf 14967070927) (lf 14967070927)) (lf 3506539)) (node (node (lf 8043618172539944263818) (lf 8486457131592242069548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 47834058006599) (lf 90169885884436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545428901930) (lf 7969876246530466807864) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 102263909990452)) (node (node (lf 55528894341157) (lf 837769591081353270) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 130853695766576) (lf 5302214727) (lf 5302214727)) (lf 2023543) (lf 136353670062164))) (node (node (node (lf 81000833945388945089052676) (lf 136353669611544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 136353133625420) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 7231844334202947633172) (lf 48934106603593) (lf 48934106603593)) (lf 3522875)) (node (node (lf 83418980732527781374738436) (lf 8634031075386093895708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581239) (lf 1117012568583127124) (lf 1581239) (lf 1581239)) (node (lf 7181475939) (lf 7969885240535582031904) (lf 7181475939) (lf 7181475939)) (lf 112159246352395)) (node (node (lf 720662262378037388) (lf 1035927976698888244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477229061658452036) (lf 108861718052886) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1941709) (lf 954863185889493046)) (node (node (lf 3288653861) (lf 1026920777310076982) (lf 3288653861) (lf 3288653861)) (node (lf 5436448841) (lf 118760544075846) (lf 5436448841) (lf 5436448841)) (lf 2007277) (lf 85766739034136)))) (node (node (node (node (lf 1597575) (lf 117653515960344) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 1117021362663014454) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522516036) (lf 6272568601973985820684) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 1433745) (lf 1116987276057215004) (lf 1433745) (lf 1433745)) (node (lf 11363446580124630417428) (lf 136355146891370) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610379350227) (lf 7674755343157132083220) (lf 122610379350227) (lf 122610379350227)) (lf 3473749)) (node (node (lf 963870386419851398) (lf 981879282806980652) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235326147) (lf 1117021365884239974) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 8191183121224739258404) (lf 125909316706469) (lf 125909316706469)) (lf 128652189450264)) (node (node (lf 1318945) (lf 119852807815220) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 91270471270436) (lf 42336231399437) (lf 42336231399437)) (lf 16040911055) (lf 16644571271))) (node (node (node (lf 13221601413) (lf 105565598990360) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 136351924682810) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 6125057699778824273932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553)) (node (node (lf 3288604689) (lf 1116992773615435804) (lf 3288604689) (lf 3288604689)) (node (lf 12282388631) (lf 1053959967663112264) (lf 12282388631) (lf 12282388631)) (node (lf 14832804045) (lf 6494019608349008805910) (lf 14832804045) (lf 14832804045)) (lf 3424613)) (node (node (lf 50031738724379) (lf 1035933478955040812) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 84671790792716) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 7969786166841337839658) (lf 15503777959) (lf 15503777959)) (lf 837764098019508268)) (node (node (lf 12013838499) (lf 1035945568885194804) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 118758396592166) (lf 121509793800333) (lf 121509793800333)) (lf 2007251) (lf 1026932874555457612))) (node (node (node (lf 614411) (lf 117653516124184) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 117660629778504) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 7674728317161321299980) (lf 135804250415255) (lf 135804250415255)) (lf 3473717)) (node (node (lf 14161191059) (lf 963856087936204828) (lf 14161191059) (lf 14161191059)) (node (lf 172627285393450) (lf 1117010369022967884) (lf 172627285393450) (lf 172627285393450)) (node (lf 1004422578034032798) (lf 7453250302382673575962) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3482023)) (node (node (lf 18143888236565) (lf 8412697176895033917484) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 107762072190996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 8191327247407931654200) (lf 131407411962027) (lf 131407411962027)) (lf 119856096297012)) (node (node (lf 125355869642914) (lf 918839889314283574) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 114361557975096) (lf 14027448523) (lf 14027448523)) (lf 2040055) (lf 1035947770391609434))) (node (node (node (lf 112709673787525) (lf 1053959967663112216) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 1035944475413495892) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 6493992585651732906004) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 8486466129995403804700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532079) (lf 1117019165652992084) (lf 1532079) (lf 1532079)) (node (lf 15369789635) (lf 7674593222366639472676) (lf 15369789635) (lf 15369789635)) (lf 94567328481304)) (node (node (lf 990879889489035404) (lf 102259413696564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291179273090748661770) (lf 122055857782806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301) (lf 1026920779659116598)) (node (node (lf 162730942447652) (lf 7822338321638029361206) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912791199888) (lf 122059347443786) (lf 114912791199888) (lf 114912791199888)) (lf 2023663) (lf 1035913683047514136)))) (node (node (node (node (lf 1335443) (lf 128649974415384) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 981890284366020666) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510599237843) (lf 6051225687487578062860) (lf 121510599237843) (lf 121510599237843)) (lf 3211543)) (node (node (lf 1695883) (lf 954848888547082268) (lf 1695883) (lf 1695883)) (node (lf 31339772698647) (lf 1026932871938015304) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 6051225692985136201750) (lf 121510733373595) (lf 121510733373595)) (lf 3408215)) (node (node (lf 48929945346069) (lf 864791195556429868) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 16443179064) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7969903257133114802212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 85771235524636)) (node (node (lf 106113677893777) (lf 16643588148) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495239061920055308) (lf 107763145932836) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16040730801) (lf 116557561364552))) (node (node (node (lf 882795696851353733) (lf 136351924568088) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577741) (lf 8412679170193105797178) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 7231871351402665394188) (lf 48934106488855) (lf 48934106488855)) (lf 3522857)) (node (node (lf 11879456909) (lf 8412553052910864777244) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 1053962166686400584) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3359079)) (node (node (lf 120407194837147) (lf 954857684640268332) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276964839618) (lf 96766418878476) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711999717) (lf 7674728333653995716650) (lf 16711999717) (lf 16711999717)) (lf 963864887586111532)) (node (node (lf 15235080355) (lf 1035947767908483124) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 108863060230186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603) (lf 963886877550231636))) (node (node (node (lf 1663115) (lf 954875276826345496) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 128655746220104) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 5903651739295679725588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408183)) (node (node (lf 12013756563) (lf 1053928081825792028) (lf 12013756563) (lf 12013756563)) (node (lf 12550824091) (lf 8486529206778466173004) (lf 12550824091) (lf 12550824091)) (node (lf 6376005665) (lf 8191183115727181119514) (lf 6376005665) (lf 6376005665)) (lf 3506547)) (node (node (lf 1279039888305635348) (lf 1117019162968637484) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035945575395639430) (lf 118757188632596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071986469458493610) (lf 7674755369545411149892) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 16644104244)) (node (node (lf 125355869642884) (lf 1026926280371372086) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 108864805060676) (lf 13893198023) (lf 13893198023)) (lf 2023639) (lf 1035953267949748324))) (node (node (node (lf 95118293049477) (lf 136354072313880) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1035945574925123670) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 7674584206371291693076) (lf 5973286937) (lf 5973286937)) (lf 3490121)) (node (node (lf 116558702747780) (lf 8486484144393913319452) (lf 116558702747780) (lf 116558702747780)) (node (lf 864793395251757214) (lf 1117012568717344854) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15504007331) (lf 7305676355290286866468) (lf 15504007331) (lf 15504007331)) (lf 100064886702104)) (node (node (lf 6375596059) (lf 12885491764) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 107762474844186) (lf 129207314784459) (lf 129207314784459)) (lf 1648378493627121710) (lf 136351656796214)) (node (node (lf 32438747504683) (lf 8412670160794827784246) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 122060286967896) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 105564659351576))))) (node (node (node (node (node (lf 1106053) (lf 136350984929304) (lf 1106053) (lf 1106053)) (node (lf 96218878664867) (lf 8412679167994082541622) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698602707) (lf 6789068428839538032652) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 136354877718552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1053962172457893978) (lf 12282388627) (lf 12282388627)) (node (lf 16644776150) (lf 6494019607249497178132) (lf 16644776150) (lf 16644776150)) (lf 3440973)) (node (node (lf 84023517546408279781031942) (lf 8634112140179386712092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115221553312) (lf 1117021364810498134) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 7453277329477995986980) (lf 195719848542276) (lf 195719848542276)) (lf 116557292929048)) (node (node (lf 14966595743) (lf 125357211287604) (lf 14966595743) (lf 14966595743)) (node (lf 8634004080183119200394) (lf 96767761055776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791) (lf 12886007880))) (node (node (node (lf 1409392645) (lf 918834384642424856) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 918836583665827898) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 7969687071156861091852) (lf 121510599237829) (lf 121510599237829)) (lf 3162395)) (node (node (lf 1695903) (lf 1053928081825628188) (lf 1695903) (lf 1695903)) (node (lf 11437512781245968597014) (lf 981901273039798344) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 999920078253867162) (lf 7453205264187376533526) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473755)) (node (node (lf 48930482233365) (lf 1116994973712465964) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505183301) (lf 16443441240) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 7453367402570055188518) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954848892238331932)) (node (node (lf 105563922088080) (lf 963886874261880884) (lf 105563922088080) (lf 105563922088080)) (node (lf 130305886871749) (lf 93469628776486) (lf 130305886871749) (lf 130305886871749)) (lf 974899) (lf 126452897726536))) (node (node (node (lf 1237127) (lf 119859653066776) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 8486529196882861523002) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 7969759128750899150860) (lf 122610110882003) (lf 122610110882003)) (lf 3375405)) (node (node (lf 936845490254913676) (lf 981890282352754716) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12886417590) (lf 1053968763756265544) (lf 12886417590) (lf 12886417590)) (node (lf 122610245099727) (lf 6789122479731647971354) (lf 122610245099727) (lf 122610245099727)) (lf 3391851)) (node (node (lf 120409073868947) (lf 1053936877918814252) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026937276964839556) (lf 82473304375316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 8781478938181588418608) (lf 61030076604459) (lf 61030076604459)) (lf 136350985707564)) (node (node (lf 3557138469) (lf 1053968763756265524) (lf 3557138469) (lf 3557138469)) (node (lf 5436465223) (lf 111062486171696) (lf 5436465223) (lf 5436465223)) (lf 2040053) (lf 1035944471856726100))) (node (node (node (lf 42334217674757) (lf 1026937269984591896) (lf 42334217674757) (lf 42334217674757)) (node (lf 1958063) (lf 1026932878112227404) (lf 1958063) (lf 1958063)) (node (lf 9076798001593970114710) (lf 6051252713483388846100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440955)) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953542815) (lf 8486466160781729382484) (lf 12953542815) (lf 12953542815)) (node (lf 663585) (lf 7969822190140798730272) (lf 663585) (lf 663585)) (lf 3416479)) (node (node (lf 121506840682645) (lf 954863182198259764) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852103) (lf 96767089967126) (lf 48933703852103) (lf 48933703852103)) (lf 15906726093) (lf 918834388602028086)) (node (node (lf 1035927981061849222) (lf 954863182198407222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 130855037943876) (lf 16040845519) (lf 16040845519)) (lf 16712130745) (lf 774704900767711256)))) (node (node (node (node (lf 1597573) (lf 4832264216) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 1117012566569861174) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 1187979) (lf 774704902646890524) (lf 1187979) (lf 1187979)) (node (lf 31339638464533) (lf 136354744238180) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275530) (lf 7674638249566820237332) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445)) (node (node (lf 819742003734659206) (lf 105564659417132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 1117021365078933594) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 7305739405685070168100) (lf 195719848296484) (lf 195719848296484)) (lf 119856096296984)) (node (node (lf 1302679) (lf 112155286896692) (lf 1302679) (lf 1302679)) (node (lf 1679437) (lf 111061412429856) (lf 1679437) (lf 1679437)) (lf 16040943847) (lf 125357211607140))) (node (node (node (lf 4630683653) (lf 1026920777309929496) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 1026922976333332538) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9003002018649834406084) (lf 6789122472035066576908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077)) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 12416639127) (lf 136353669611592) (lf 12416639127) (lf 12416639127)) (node (lf 14832853205) (lf 7231862349700968775702) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 10330573028833030774804) (lf 963875884916981804) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 117111747289283) (lf 1103500667370799146) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 6789194546121779052586) (lf 16040911047) (lf 16040911047)) (lf 1053928084040663068)) (node (node (lf 2886000675) (lf 1053958868151468084) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 108862791794726) (lf 114912724033677) (lf 114912724033677)) (lf 1666396739890462770) (lf 16644137032))) (node (node (node (lf 106507) (lf 16644571160) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1117021362931449914) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 7674674273965792755724) (lf 122610110881943) (lf 122610110881943)) (lf 3375413)) (node (node (lf 10134659219) (lf 136352328024092) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8486457149184428113996) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 6272631660065350516762) (lf 14967070879) (lf 14967070879)) (lf 3539307)) (node (node (lf 8043618171440365453450) (lf 1117009267363840044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630151028807) (lf 91269397528596) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630361895557480490) (lf 7969885253729721565240) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12886007860)) (node (node (lf 125905692565667) (lf 7527109351664846848054) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 107764488110136) (lf 7449731147) (lf 7449731147)) (lf 7986798679) (lf 981902375839809622))) (node (node (node (lf 81000834017446539126980612) (lf 981902372551442456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 963886881375436884) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 7674566191972782178324) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 117108525670547) (lf 1117009266290098204) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581231) (lf 8486529211176512684116) (lf 1581231) (lf 1581231)) (node (lf 7181492323) (lf 6272640672762163413028) (lf 7181492323) (lf 7181492323)) (lf 119856096296967)) (node (node (lf 990879889489084564) (lf 1053942375476805684) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 111060741341206) (lf 1663051) (lf 1663051)) (lf 1941677) (lf 963870384875814966)) (node (node (lf 3825524773) (lf 1035927976699035702) (lf 3825524773) (lf 3825524773)) (node (lf 5436416017) (lf 130855172161606) (lf 5436416017) (lf 5436416017)) (lf 2007261) (lf 963856087935844376)))) (node (node (node (node (lf 1204363) (lf 119852807651352) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 105565599105082) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522515988) (lf 6493929530858903093260) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455)) (node (node (lf 1695889) (lf 819740897712701468) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 954875276826345544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 7969930269934786052116) (lf 122610379350219) (lf 122610379350219)) (lf 3490133)) (node (node (lf 7896026205551422750854) (lf 1035922479140732972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 16442884116) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 8781478931584518651940) (lf 15906676933) (lf 15906676933)) (lf 16644104216)) (node (node (lf 2214830105) (lf 125351037042740) (lf 2214830105) (lf 2214830105)) (node (lf 44535388872717) (lf 93469494558756) (lf 44535388872717) (lf 44535388872717)) (lf 1958125) (lf 16644571275))) (node (node (node (lf 11074183301) (lf 102259413696536) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8486421110491804434490) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 7231862344203410636812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227943)) (node (node (lf 5436088337) (lf 864793393505976348) (lf 5436088337) (lf 5436088337)) (node (lf 16577388695) (lf 136353803845704) (lf 16577388695) (lf 16577388695)) (node (lf 14832803997) (lf 6789167513528898502678) (lf 14832803997) (lf 14832803997)) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 1053947877464555564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 87970325725196) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7969822195638356869162) (lf 131407143526599) (lf 131407143526599)) (lf 94567328710700)) (node (node (lf 15235063971) (lf 1053959967663112244) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 130853024677926) (lf 130305886822541) (lf 130305886822541)) (lf 2007219) (lf 1035940073810214988))) (node (node (node (lf 1155211) (lf 125351037042712) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 119859653066824) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 7969876222341210996748) (lf 122609976631495) (lf 122609976631495)) (lf 3506485)) (node (node (lf 10403111059) (lf 981870486714122268) (lf 10403111059) (lf 10403111059)) (node (lf 172627285393434) (lf 8412697194487219961932) (lf 172627285393434) (lf 172627285393434)) (node (lf 6376071249) (lf 7674611231267590848538) (lf 6376071249) (lf 6376071249)) (lf 3359091)) (node (node (lf 18143888236557) (lf 8634058105779951190060) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 108861583835156) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 8781623057767711047736) (lf 131407411765419) (lf 131407411765419)) (lf 125353654517812)) (node (node (lf 1026915284114751620) (lf 954868686333313078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 118759604551736) (lf 14027448519) (lf 14027448519)) (lf 16712130775) (lf 1053962168901124186))) (node (node (node (lf 95118293082253) (lf 136353803845656) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 1053958873923010644) (lf 12953460881) (lf 12953460881)) (node (lf 5973385289) (lf 6789140490831622602772) (lf 5973385289) (lf 5973385289)) (lf 3227975)) (node (node (lf 116558702747794) (lf 8634040082585348653084) (lf 116558702747794) (lf 116558702747794)) (node (lf 1532063) (lf 1117021364676280404) (lf 1532063) (lf 1532063)) (node (lf 15369789603) (lf 7969741127546529169444) (lf 15369789603) (lf 15369789603)) (lf 9060122648)) (node (node (lf 2214846491) (lf 1035930175722176564) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 87971265249306) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 1026920779927552054)) (node (node (lf 162731479318564) (lf 7896125297933001785398) (lf 162731479318564) (lf 162731479318564)) (node (lf 1728595) (lf 130855440597066) (lf 1728595) (lf 1728595)) (lf 2023647) (lf 1053928081825431576)))) (node (node (node (node (lf 1597587) (lf 16643424280) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1026926280639807546) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307530437) (lf 6125012663782550487052) (lf 119311307530437) (lf 119311307530437)) (lf 3227927)) (node (node (lf 1302663) (lf 963856087936040988) (lf 1302663) (lf 1302663)) (node (lf 11437233557518980268054) (lf 1035940071326974024) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122610245066955) (lf 6272586621870053474326) (lf 122610245066955) (lf 122610245066955)) (lf 3424599)) (node (node (lf 31338296188951) (lf 819749695013699628) (lf 31338296188951) (lf 31338296188951)) (node (lf 15235375299) (lf 16443277380) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8781623046772594769956) (lf 1892455) (lf 1892455)) (lf 819740903416971292)) (node (node (lf 864779649745649808) (lf 981896874993221684) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912724082885) (lf 108862657576996) (lf 114912724082885) (lf 114912724082885)) (lf 1941713) (lf 117656804573256))) (node (node (node (lf 1105927) (lf 12885491736) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 8486466146488078221370) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 8191102043237306908684) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 14026940557) (lf 8486340029205837201436) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813337) (lf 136354072313928) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376087639) (lf 7674755344256643710998) (lf 6376087639) (lf 6376087639)) (lf 3408231)) (node (node (lf 102814874558611) (lf 963864884029227052) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 101164465455116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040039) (lf 7969876238833885413418) (lf 2040039) (lf 2040039)) (lf 981879286095626284)) (node (node (lf 12013887651) (lf 1053962166686400564) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 111062083518506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 1035940071326973976) (lf 1155085) (lf 1155085)) (node (lf 1433771) (lf 16644571208) (lf 1433771) (lf 1433771)) (node (lf 8191327264458147414166) (lf 6051225691885624573972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473719)) (node (node (lf 14161240211) (lf 136349911416860) (lf 14161240211) (lf 14161240211)) (node (lf 12550758555) (lf 1117018065604477004) (lf 12550758555) (lf 12550758555)) (node (lf 778273) (lf 7674728324857902694426) (lf 778273) (lf 778273)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 1117021361991925804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035945575865442438) (lf 84672461881366) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1062978719843958954) (lf 7969930296323065118788) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 16644137012)) (node (node (lf 6912663591) (lf 1035933479626129462) (lf 6912663591) (lf 6912663591)) (node (lf 14966972619) (lf 111063828348996) (lf 14966972619) (lf 14966972619)) (lf 2023607) (lf 136354743804004))) (node (node (node (lf 112711552835717) (lf 1035953265466703896) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1053959973434638422) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 7969732111551181389844) (lf 136903762043093) (lf 136903762043093)) (lf 3162443)) (node (node (lf 1237015) (lf 1117012564825030684) (lf 1237015) (lf 1237015)) (node (lf 12953526449) (lf 8486529212276024311894) (lf 12953526449) (lf 12953526449)) (node (lf 15772442819) (lf 7674611236765148987428) (lf 15772442819) (lf 15772442819)) (lf 102263909990424)) (node (node (lf 6375596055) (lf 112163071557684) (lf 6375596055) (lf 6375596055)) (node (lf 120410416439491) (lf 111061009776666) (lf 120410416439491) (lf 120410416439491)) (lf 1648378493358686254) (lf 1026922978950807610)) (node (node (lf 32438613270563) (lf 8486457137089800208438) (lf 32438613270563) (lf 32438613270563)) (node (lf 14430150867) (lf 130856380121176) (lf 14430150867) (lf 14430150867)) (lf 3227907) (lf 94562832187416))))) (node (node (node (node (node (lf 1138821) (lf 100059182432280) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 8486466144289054965814) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134467) (lf 7231790286609372577804) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 136355146186776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 136354073149530) (lf 12550824099) (lf 12550824099)) (node (lf 16644776148) (lf 7231889370199221420052) (lf 16644776148) (lf 16644776148)) (lf 3457357)) (node (node (lf 118208171532435) (lf 1117019161894895644) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 1117018066544001114) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 7674638258362913259556) (lf 195719848542244) (lf 195719848542244)) (lf 116557561364504)) (node (node (lf 10671579287) (lf 126456722931764) (lf 10671579287) (lf 10671579287)) (node (lf 8634058124478226456714) (lf 101165807632416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1958119) (lf 116561118584916))) (node (node (node (lf 2483134469) (lf 954863182198259736) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 954865381221662778) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 8191048000041778364428) (lf 121510599237781) (lf 121510599237781)) (lf 3277083)) (node (node (lf 1695919) (lf 136349911253020) (lf 1695919) (lf 1695919)) (node (lf 12416639155) (lf 1026937269984591944) (lf 12416639155) (lf 12416639155)) (node (lf 999920078253801626) (lf 7969714098252183502870) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490139)) (node (node (lf 48932092846101) (lf 105564659580972) (lf 48932092846101) (lf 48932092846101)) (node (lf 55531042054213) (lf 1103475378200330276) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 7674728331454972461094) (lf 16040911075) (lf 16040911075)) (lf 963856091493089308)) (node (node (lf 105563922071696) (lf 981901273039798324) (lf 105563922071696) (lf 105563922071696)) (node (lf 112713566560397) (lf 96768163708966) (lf 112713566560397) (lf 112713566560397)) (lf 811091) (lf 16643588103))) (node (node (node (lf 1368199) (lf 125357211287576) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 8634103149472806371386) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748167) (lf 7969786150348663422988) (lf 119311441748167) (lf 119311441748167)) (lf 3457325)) (node (node (lf 1543675923) (lf 1026926278626541596) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 136354877718600) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070935) (lf 7231844337501482516506) (lf 14967070935) (lf 14967070935)) (lf 3441003)) (node (node (lf 6862900449933387776138) (lf 136350985158700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 84672327663636) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 7453367412465659838520) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064618266676)) (node (node (lf 6778363941) (lf 136354877718580) (lf 6778363941) (lf 6778363941)) (node (lf 6376005711) (lf 114361021104176) (lf 6376005711) (lf 6376005711)) (lf 2007269) (lf 1053958870366240852))) (node (node (node (lf 42334217805837) (lf 1035944469373550616) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1035940077366984780) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 6272613642368306118676) (lf 1777753) (lf 1777753)) (lf 3473723)) (node (node (lf 46732801155093) (lf 8412670146501176623132) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581243) (lf 1117010369559838804) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 8781478929385495396384) (lf 1859683) (lf 1859683)) (lf 3383707)) (node (node (lf 121506840682637) (lf 963870381587218484) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852101) (lf 101165136543766) (lf 48933703852101) (lf 48933703852101)) (lf 15906726061) (lf 918834388870463542)) (node (node (lf 1035927981531652230) (lf 963870381587365942) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 111063962566726) (lf 1712209) (lf 1712209)) (lf 16711884985) (lf 819740897712504856)))) (node (node (node (node (lf 1204359) (lf 112155286732824) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 1117018064128081974) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 5903633720499123699724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869924) (lf 1053968769527660646) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275482) (lf 7453367392674450538516) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829)) (node (node (lf 963857191810515078) (lf 94562832252972) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 1117019166726733924) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 7453313358275015016484) (lf 15369789637) (lf 15369789637)) (lf 125353386082328)) (node (node (lf 14966579351) (lf 116553870278708) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 114359947362336) (lf 44535388921925) (lf 44535388921925)) (lf 16040943823) (lf 126456723202150))) (node (node (node (lf 10000375941) (lf 1035927976698888216) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1035930175722291258) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7231844329804901122060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522845)) (node (node (lf 3288473613) (lf 7896026204447548293148) (lf 3288473613) (lf 3288473613)) (node (lf 16577405111) (lf 981902372551442504) (lf 16577405111) (lf 16577405111)) (node (lf 14832853197) (lf 7453223278585886048278) (lf 14832853197) (lf 14832853197)) (lf 3375461)) (node (node (lf 1269787) (lf 981890283426496556) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 81373255860236) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 7231916403891613597738) (lf 16040911015) (lf 16040911015)) (lf 136349911965724)) (node (node (lf 11208532131) (lf 136353669611572) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 111061815083046) (lf 121510062301325) (lf 121510062301325)) (lf 2023669) (lf 954875280517398604))) (node (node (node (lf 221195) (lf 112155286896664) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 112163071557704) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 7969822179145682452492) (lf 135804250415303) (lf 135804250415303)) (lf 3391797)) (node (node (lf 10403094675) (lf 918820090991411228) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1117009269511323724) (lf 16644571321) (lf 16644571321)) (node (lf 14967038159) (lf 8191093043734633545754) (lf 14967038159) (lf 14967038159)) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 8486466138791496826924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687899719) (lf 96766955749396) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 7674755362948341383224) (lf 131407546245323) (lf 131407546245323)) (lf 116557561364532)) (node (node (lf 125905692565637) (lf 1116994974383554614) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 108863999754296) (lf 6375989319) (lf 6375989319)) (lf 7986798647) (lf 1035945571099918422))) (node (node (node (lf 81000834017453136398098442) (lf 1026938369496236056) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 981901279884951636) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 7969714097152671875092) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 117108525670533) (lf 8043744272225569259548) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581215) (lf 8634103163766457532500) (lf 1581215) (lf 1581215)) (node (lf 15504023779) (lf 6789149506826970382372) (lf 15504023779) (lf 15504023779)) (lf 85770966892568)) (node (node (lf 990879889489084556) (lf 136351656099892) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979623499) (lf 114359276273686) (lf 58829979623499) (lf 58829979623499)) (lf 15906676941) (lf 963870385144250422)) (node (node (lf 3825606695) (lf 1053942375476953142) (lf 3825606695) (lf 3825606695)) (node (lf 14027448525) (lf 114362765934666) (lf 14027448525) (lf 14027448525)) (lf 1941725) (lf 981870486713761816)))) (node (node (node (node (lf 1335435) (lf 125351036878872) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 918839889582719034) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 7231799293808627335180) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326223)) (node (node (lf 1302667) (lf 105563585675292) (lf 1302667) (lf 1302667)) (node (lf 1387139475112755220) (lf 963882476215304264) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610379350171) (lf 8191327227616722354196) (lf 122610379350171) (lf 122610379350171)) (lf 3539285)) (node (node (lf 18143619768341) (lf 1053936877918650412) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 16442900502) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 7674728330355460833316) (lf 15906676901) (lf 15906676901)) (lf 16644136984)) (node (node (lf 10625473221738958618640) (lf 126450682888244) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1495239061920104516) (lf 96768029491236) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1958097) (lf 112159514787912))) (node (node (node (lf 13221666949) (lf 1026922976333217816) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1117004870256787514) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (lf 3408169)) (node (node (lf 5436219409) (lf 7822257242551085383708) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1026940568519524424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 7969822184643240591382) (lf 14832738461) (lf 14832738461)) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 136352328155180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 90169349013516) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 8191183124523274141738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918828891312324652)) (node (node (lf 11476983971) (lf 136353803845684) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 96768432144426) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023651) (lf 1053954472319729740))) (node (node (node (lf 1269899) (lf 128649974579224) (lf 1269899) (lf 1269899)) (node (lf 1450159) (lf 125357211287624) (lf 1450159) (lf 1450159)) (node (lf 122609976631447) (lf 5682272796012252938260) (lf 122609976631447) (lf 122609976631447)) (lf 3522869)) (node (node (lf 12013723795) (lf 1026906483658915868) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 8486484170782192386124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376071201) (lf 8191120065332397817882) (lf 6376071201) (lf 6376071201)) (lf 3391859)) (node (node (lf 15944730714125) (lf 1117012565898772524) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 111060607123476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071986469458690250) (lf 7674737355146901635140) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 128651921014836)) (node (node (lf 125355399856260) (lf 963875885588070454) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 122058139484216) (lf 14966989007) (lf 14966989007)) (lf 16712130743) (lf 136354072715354))) (node (node (node (lf 112710479126669) (lf 1026940568519524376) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 136353670496340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973385241) (lf 7231862348601457147924) (lf 5973385241) (lf 5973385241)) (lf 3342663)) (node (node (lf 116558232961156) (lf 1117010365801742364) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499311) (lf 8412697199984778100822) (lf 1499311) (lf 1499311)) (node (lf 15772475619) (lf 6789167521225479897124) (lf 15772475619) (lf 15772475619)) (lf 9328558104)) (node (node (lf 2214846487) (lf 1053944574500094004) (lf 2214846487) (lf 2214846487)) (node (lf 129206509478091) (lf 90170288537626) (lf 129206509478091) (lf 129206509478091)) (lf 61030076833871) (lf 1035927978913873974)) (node (node (lf 162731479400484) (lf 1117004869988352054) (lf 162731479400484) (lf 162731479400484)) (node (lf 5839167571) (lf 118761215164496) (lf 5839167571) (lf 5839167571)) (lf 1958111) (lf 136349911056408)))) (node (node (node (node (lf 1597603) (lf 837769590141796376) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1035933479894564922) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 6272586616372495335436) (lf 119311307530389) (lf 119311307530389)) (lf 3277079)) (node (node (lf 1433735) (lf 981870486713958428) (lf 1433735) (lf 1433735)) (node (lf 11437512781245968695334) (lf 1053954470104891464) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610245066907) (lf 8191048005539336503318) (lf 122610245066907) (lf 122610245066907)) (lf 3490135)) (node (node (lf 48930482233367) (lf 8412535047308448284716) (lf 48930482233367) (lf 48930482233367)) (node (lf 8338874188302428700867) (lf 16443293766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7231889380094826070054) (lf 61029808136231) (lf 61029808136231)) (lf 837755301926486044)) (node (node (lf 88521290514576) (lf 1035940071326974004) (lf 88521290514576) (lf 88521290514576)) (node (lf 121510062301387) (lf 111061680865316) (lf 121510062301387) (lf 121510062301387)) (lf 1941681) (lf 117657073008712))) (node (node (node (lf 188423) (lf 112163071557656) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 8634040099078023069754) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 6789167508031340363788) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 11879587985) (lf 105563585839132) (lf 11879587985) (lf 11879587985)) (node (lf 3825655833) (lf 1035953265466703944) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 6051252716781923729434) (lf 6376087631) (lf 6376087631)) (lf 3424615)) (node (node (lf 120407060603027) (lf 981879282807144492) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878448541828) (lf 108861046964236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040037) (lf 7453313364872084783152) (lf 2040037) (lf 2040037)) (lf 1026915282369413164)) (node (node (lf 15235113123) (lf 136354072313908) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 101166881374256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763) (lf 981901276328181844))) (node (node (node (lf 24740957921293) (lf 136353132675096) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 954875284074168396) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 6125012668180596998164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 8043699236229295472668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 1117019165116121164) (lf 102816283967642) (lf 102816283967642)) (node (lf 729169) (lf 6789140497428692369440) (lf 729169) (lf 729169)) (lf 3449251)) (node (node (lf 1279039888305586188) (lf 105565330522164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 87970996813846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071985919098699946) (lf 7969930297422576746566) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 837769595577647158)) (node (node (lf 88859811120685952352403462) (lf 1053947878135644214) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 114362363281476) (lf 16040714443) (lf 16040714443)) (lf 16577781975) (lf 136354877988966))) (node (node (node (lf 112711552966797) (lf 1053967664244621336) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 136353804714070) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 7674593213570546450452) (lf 136354006221012) (lf 136354006221012)) (lf 3195211)) (node (node (lf 47832447000599) (lf 8486529180390187106332) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526433) (lf 1117018066275565654) (lf 12953526433) (lf 12953526433)) (node (lf 15772442787) (lf 7969759141945038684196) (lf 15772442787) (lf 15772442787)) (lf 12886007832)) (node (node (lf 10805829787) (lf 116561118134324) (lf 10805829787) (lf 10805829787)) (node (lf 129207314800843) (lf 118757591285786) (lf 129207314800843) (lf 129207314800843)) (lf 16040943847) (lf 1035930178205564986)) (node (node (lf 58827831877675) (lf 8634031089679745056822) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 5534689831825006821388) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 954857684640038936))))))
set_option maxRecDepth 524288 in
private def p27616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90a727c0c1033d393672685f086230c4c18885c29c9b00c411e83b50109392e0b385f1006208f42b580849b330ed42f84d9385fe02e4373c18303491b8e32c864c8dc308f42f846df81ee12d40b746db8a2e17c236cc0c107e5192e056864a8dab01246c946d3896e3682368c0351b311afe01a81d0826b013c09a406d809a01b2100c051040104de027813680d30134034437380a60dca1a8c04306a10d4e021835283bf01040ef4105807e0412081c03f02050dc6029837080d70134035406f809a01ba101c05104051ace36f86d88d5b1b7c35f469d8dbe1a7233ec6df0d651836370860c8cdf1b8433e466b8cde19aa32bc66f0cad192633786488c7719bc31d462f8cde18ba353c6ad0d4d1a7e356869e8d2b1ab434a46898d5a1a2233dc6ad0cf518b6356862c8d931b4c36446c18da61b02343c6d30d0d1ad636986b48bf71b9c2fd46c38dce1b0a35dc6e70d751aae35586d080071b8c00146718dc619c22d6c6db0b5917ee36a85ac800717ec0014e4984ba1604723c2e704390406065803f0201390e0ba8e429bc717546f14dab80b236aa6cfc0351b3d35e60248d788707016c1c1408980aa0222042c0550109078602381e0870b016c1c2438980b60e220f4c04703d1079602381e483c7011c0f141e7808e079a10ec0590439085602c8214842f016410b421980b208626b8c0591ae1086e02c821a885f1724217435980920d62086c0450219044e0228112822b011408a408380aa020a040c0550101021e02a808682230114088410f808a043a28dc5c70a3510d62e4843488631724218442d8b9210b2219c5c9086517a62e285e89adf015c6b7414980ae05220a3c057028d053602b814c86b701241ad435d80920d721abc04906ad363e18a8d8e9ad7011c6b54e4596ae055c5a04df1808a37c2721c04f0192054c09a4e4189fa008271fc5650be138f632986478da6191a71dc151033d38e62b785f09c6f01140c0810c9c6b02e46bf435f80920d7a367c5e70909189e36786269c6707bc5e246258dc21892718c0cf0041184e1eb85a28117184c0454e2f818618261eb80a88bfb000c2fe86089c5b05440ce4e2b8dae1af233fc6e30cfd0e1e02d83869c5309cc0544e2782661bc22ffc08b0bfe040a1c5c05b0715185628f857d8116185435586d10af91b7605e82468c2f185c04545fd8dba17f2372c53d059d1836306808a8daf1b9436b85ac9c4b00d40784df58006022c6fa85fa8c871aac3214df780b237da711c045031e11340874e218362090a33bc0cd1bd919b633686769c3f06c40e8460f8c1e022a70ec0bb04ed37f60d78dfc9bd301146f44e1b87f612f424746638dca198a367c6cf0c8138662f382ce9c2f190c355860a9bff015405d82371bfd38563fa881b135a039445247f58fea038c07388ea8feb21a407487f48c73194c36986389c271854045468f8dca1a3a708c27d0521383e13e82d49c1b09f41474e0b8266381a6f6c045031a37b2703c27d1c0d18f6100808b1bea18f2704c191015118d636e86349c0f0a3c702cdd705a9198637386609c0703040d246078dc6181a700c5071bdf16b46f786ae9bff00c404046758dc618f2325c17502aa022c035860d0dc2181230ec6dd0ce9184636e861c8bff187436e861084d3022c30a82690bfe192a6fec261008e0aac0f04dfb8d9e189a080c179020137e613082b69bef06c410e4df58dc6183a6f5c3c3032e022c6f586308297015c0a54df3812209da6f8c0cd0219186637186189bdf1b9c36a41db80b2076a6c6c05b1b191b1637286c49bdb0ab408641db84ba08620e9c1d30016076a0a7c05701aa053a6f5c6e10c1937a60c6810c9bcf003400f81d09bcb015c0a74dd79bae19826f1c5c908fa17a20dcc1b90376170a6d8c4b71b61378603b83c09bbf04cc0ad464f8dca193a6eec5cd069e11026edc5d70b8a0b0c2f44dd9836a008232cc6e70cb1375e373864c9bab0fe420a4dd381fe0a826e8c27b03ba0a7a36cc6d90b59373e1f885a28d4318ac348c6df0d21188e06d85c28c031804311447388e62dc2301c6030d4212326e6c48f05aa1a9c35686689b971a346e4c6e70d41371e05f82769b8b16bc2f84dc3891e37062d686a30dbe1b626dfc4410d1a1a6637386989b7b36cc2e14dbb852236e631586518dbe1942136c27504da02a26dbc3fb091d36d62ca85f09b67006c00e85009b63066c03b816e9b5f174423880ff088536b62d88d729b57097410a4da9896615bc19983b69b4f11ac6d2c3f70825368e004801d067906ce0d981b105bd36860c1819e9b3f03440784463862a118a6cec05b07b60c541c54d9b819a03c26ccc0f10036075a6cbc091012a134c2ed84609b2b0254052819e8c3f1b3c30f4d9386b214c629485310b85364604d80a1004106d60d981b50b85363e02483db06ad36361ee838a9b17179c2434d8987ca02a26c3c5b70b7a117a0d3c181033d06860d38091034136162b985f09b0717142e985e89b03028c0d1446380b60f6c1c1445d88c616e422e4d7f830a067a6bdc05b061e35ea6bec049061a0d626bdc39d07a60e0a6bcc3d506ad35de2b98d758b6635ce25b85f09ae306dc10a46b18dca1ac26b7c0dd029135b62008403004135ae0db825b03d135a625e8d6787f612326b1c46f07d6358a6b2ca7f08de29726b1c34f06d1) (q (ReplayFast.packedGroup 6 0x3906074815c9c5b083c2ac4e2b84e2168a711c27d05ad3866275854c9bff15b42f84dfb80aa02e40544633895e12a20cbce2b0a4501a60cb863300d137ae01980829b2700d40eb4d898c0e19ca304c185018218225fac4f70aad2fce20284a297df061c06a8146977b15cc1df449f893e35ba5cfc18702192df60588029072a01b206ec14702960374251402380462ef25abc4ff1c812d0628085c2964312cc094c5c90be1022e02a8170804f028c0d24023975e09340d68027004639dc5be8b8d01161684094461f896a17c2094cbef0c3e2f44094811d17e22db40668e2309b62fca30fc2fd0cee2db408f8e1917e1022e5c6817516ae187c091811717a2022c5b646758bba17e2321c319062e170a320c0bf0dcd189e188833c816b0f541ac4027804e2ebc01180b5168202c431340b5816a2c847388b9f1b2639e2318c6b30d46123205acb8d016a189e2d08bee8c3f2d5c0a98b8c8c1b16242fc460b84ae09da2bdc257017e0c0413b4027804e2ef21e4c3e106bd08ee00a810c847310ac2f84203896e15ac2f885c703a5080600d80f0833b167c2f841378a7e0b3a080c18f0219009e5d78023004e2df2020c58f0bf1009e12680510082009c05f80c3171a2fbc0ba81011c261aac2cc857a82030f242cc8bf4811719dc7408b5705a20324313402784ae09340d680510082022c5b68045031a04045e88027171a05d40f68b9f033a2d040aa819700a218c409b860c833b01546ff80a902a237aa013c1ad049a022c5b6810117a2063459082570602080c11d8b41004e2e7c13b821f047208042f886430c1639140b2819c878715842f8423b964239c40f68b9e84070c040c68e2c8203063417e86771d022d5c16882030c8237ec72181a51719022e1268051008205e40808bd11b12187c04581378b3216845fa83c917dd04060658257049a06b4028804105fa08ec5a08101171a055409b410185fa040211dc2fd0196095c12681ad00a201040808b8d047604de09b8e7c84770bf40808b8d00aa05e4590824d035a01440208e7b02a6087c11d8b57040200bc33a860f07862fbc22585f0820304040a88e6e9cfb39f413b4e8383aa18f62b0863c9d03063412b82fd055a0bea73fc561053316042ad410183060c0412b824d035a05e4065862705a20bec14c81010c3609dc33a8e7d843e080273dc15101022e34017815316ad39e60f68bd09cef008c0c18301017e069273ac0a707e539ce0c882fa9ce302ec6ff8031046e059c22c80849cdf060c0ce4e6d8ada0912735c2e5015139a612b81911c5d398e2b58d72978b06445e24e4b860e0d42690c583015111662b585f08047116469080231c6634fa319c6070c65385e18883409b130a6c08042b5856a0acc2e14bc584ca362231ec4f10ab918462b0855c88b32ebc0118e6883bf0f841ab402380462f12013c225004d041628885c28047077c5d7810500462df2037c27d05a5008e5de861108b218f422c8023035a02cc1258117023e2d045ab8bf104460554014820117ba190c214860b01ee01bc00e838d067911660d6824b08b118460d6824b08b218f4020824b035a184231fc4b3085d116622c8b408c7b2d045b680250cee2d5a308c0cb009e02cc5a0822302aa04dc1004459816605541118e16820b2df40828bbc88a710a46c541df83be2f12228c519067e007c0eb4249836a075a11ec59d0be1077e5de8baf008206b40ef80bd03d62e7c5908b7d006204147258249047a112e05e8169075e020a124c0b316fa05d45cf8031164209240288b570896049408b8bf116da0ab40c68ded0226006c06c80d7089a114c22885c317e62f9c28883cf08b20752225c24916fa2d5c0a980c901662e7c01880bd00a204dc22582008a4f14fc0e9444b843e020404283af02d9077e5d780410896024405580b903d62e7c5908b7d17de2e3401881df16ae06ac03a81690db6074a0efc1751642054c0ef8125022e2fc45b682ad1bda044c00d801d01b2035c22685db0b8617e429385110b0214020efc24900a2065c31881df0c1912fe00f833e88972ebc0d680410492014402a81eb173e2c845be8bef006204140ba80b70786384c3218201043e021427084db17e22fcc2f38487090a36a41fe844b1cc5116610f863c878f17142f843c387860f1c1e283c917e62f9c5fa81910092395209bc1750c7e190433a86111bf6183c09b83c3091212fc5f981910bee134c5fa843707a2040c5f3845916d9077e1e383c903bd18d672d82fa83bf2fcc2fb8bf4820b2ebc7358b8d03de07ac0d68041049201447378b21173e2f445a0803505fe39b433b81ab015e0b14167820116da054414c85e70c7e19d4321817901962fc430886350c16183c08281df00d20f0c21b843b0a3a00a45f38bdd061a0d7a737c2491cda0804321860b1c8a02bc5a04e6d84462d02735cb8d1c97392c734c1ef17a1392e0f582ff0172060c0ce8b211c962e7a733c01b00120742313c1350c4e080a732c4b30be1398e0da81d89afb0f8c6be4e618172069272fc5fb0c9908f611e85f09cbb0bec2ed8e5b84ca17e272cc2ff034915ee2bd8bf4847b08f41d880849caf176c2fc4e45968239145ab802500d1395613280a89ca714641a042af8d3e16b20d5c6d11b3e03c428880d30b860abc2f282ca804f009c0d58e1780d2385c1004e518ace) (ReplayFast.packedGroup 6 0x16c02a8019000e14fc1a083b90b3a0efa030c4af1e220064003833d013602341f985ef0df608ec02a873100c21c943d7879b00ce14fc1f587c1064a314a030c019000e0cf402c8017007e1e5c29f82990f6607540ff871c807f10dc04d808d00aa012c00c800700b2005c02b835707e60cf401f872100ce14fc3d181d50652071c61a403f86460fac66e8cb91a76355c6298179019600fc0fd81fd06920d2c03280611be91cc621b809b0132006400380170e721cdc29f853d0e7e0d0c0f0874106be1cd419481dd069e348a383c7071d491bee37e877b0df61dc4788876b0e6200640038059002e30743bc853f03fe1dd43b1876f8682075438ec327038e33e237dc5c50136025c244876f0e3a1bec25a8de30be2134c3b3c5d30b2b16542fc46fb8ede1c74398876b0136023400c80070df61d8c3db84b70ece0fcc19e83eb06462f7a3dbc5c500aa015c0b885f101c21c7c34986c90a7e15842b587750ef23c2c3b3476f812e023400a800700ae0544099876f1bc61dac37d819f01e606540728c5a8edf1224398809b012e016c02a800700b2005c02b84d30ede12f466b8c2703fe08943bc8e83199d0a6614c87b6983b158414c4c0d9842303414d8c1c9c2716b4702c6950825327607b8170993715a42f84c638f8e18f43e04c0598d2318c0aa8c0499331c643798097011a015c0cf81951989319e2838c618d6a194a615c05500b209c477f4c0384f6038c1484bff84f60a42396c0e102e11aae3558e128e37016c02c80570e3618f439681ff193a318408b8cc28e371c6c10f8007002e015c0ec872b0396317465f811719352dfe632815518011d560ac8c988ea707140e387548e9f071c779474b8e521f540ff874a8dfb1bf4165474b80b23bd43a5815502ae319a3a5cef500aa0164601815318551bf637e82ff0dbd1d2627581ff0a9112361b7848c8e3f11dc6ea46fd802e0054145823b17fe1c7c3a786fd0df6038c3a446fd9e221d2c37e870d0266015402b8b3302b20bfc5ba474b9e22015c071874b0ea604cc70280ff02361d4423e8b7e9c0b015c5ae474f8136006438e86f11c0a1d3c39380ff08e61c823a7c5c51e251c7e5ff8015002e0a2c2e282b90476026c00c874f0e3a1c7c378871b04fe0a4432686591c0a3c3c3938f1387fa175436a84609e1f09fc6e94e059e221ca404d809708fa1c9c26980ff097a2dca3a7cbff1e220ae43a78f0f1c0a1bf2788c05b00ae3c062568f009e1f005400380f1011a025c789474f97fe005400380f1057208ec02a80570ebe1bec3a4874f04fa0a4432a86010c5a3c54233811f1d1e056c099877097ff005400380f10e0e3c4437d871d0ed63c3c04b808d033d1d3e17f8bfe8e0f3c5c3a786f701d21c1a3a7c0e501c61d3a78bc6f10e36039c3924f119e22005400380f1012e0234392819f18b21c1a788c015000e03c415c823b1e221c7c378871b04fe0a4432a869505fe2d245a280ff023e1c9c20a83f91de21ca2788c2b91e221d2c13d82910caa180437e84771e2b06540964f11802a001c078808d0572025c7888e051e27067c62cc19516912ffe62b8bff02aa31626e9c5d11ba5381613f86f70e1a0a440998e049e23005400380f1012e02340cf8f1088db0fdc23684149e2309fc15c8f110522195434a8ea51e1e3bc43854f118dee3c3e23b81950bce31ba69cc32903fe0dbc69c4f0d8ad215ac2b087dd0f721f8c785c4eb03fe3c261b7854c9e0f0fe423b80e7082a3c161488f038cae1a5a36fc055002a001c02b86df02d53c061ff84a88477025c11d4c5f80aa015c6608c5f02b2307277fc56d04853bf60ff82d70a923bee36486669df31ad42824ef7838e3a9a77ac05500b2015c60f8cc302b23182779c4eb0a0d3bc602d80571ddf101426384aa8533016c02c82988cc7198c32d4eed80aa015c6628c2102b2318a775c40509513ba637182a09dcf16042d14c3182ae30c2772c25b036e078a771c03301093b861f086d49dbf19841694edd837a06fc2e14edb8b8606fc16f4ed9835e078a1e6c3cd0616147c1a94bf9870a0e2c2578ea089c3135c2708bf89daf0634159810c9dab062416e81469da702fc0c180a8830b02fc0c280a89da30f8c1ae4ecf84a608bc766c1b104293b2e0c1825706020bea2d2c0450b493b262028e6e9d8f13ac2854ec58072385a761ceb90152015c16f4c0787220e3c6034d5b864a0dbc6ad4ec1858a17a275fc55f0aca0e0a2d2c04908b90a961f185f8853b0a742d282a48a6b112418c85f90a6a0d6275ec03501ed3aee12b82fa9d73016412e80a89d6f131c6f243b1876215b404245ff807e17fa75ac26f0ae63ace03c82429d63061c06a81149d5f1124756c3e106b93a761ed8e9c9d57062416e825d05f53aa616e8daa9d4f13a42834ea587ee11a420a4ea389d23802750c405094903ee067814681eb03ec00480f49d3f0ffc2164e9d862a0d6274dc1c504553a662828e978cfa1b1a341c5670be10d16341839886770cec00683449d2b02f40424e9384f63a4632b828e9d1f12b41ff842e9d1b1a3c35885050b4e104a745c3ff08653a260a081709d0f178c2324e8587fa10c2740c3fd085d39f6199851a9cf7083c16f4e7989e2155a73bc4af06f6128a738c4b11cdd1a0e36186829cdf05042524e4589ea13cc0104e4387fe128a714c26b1c51))) (q (q (ReplayFast.packedGroup 6 0x140088bf70b422f240f5875317451db63e781dd0ed91dfe3bf879f0f472d4408e8b448f3f0114091879b822e2d9a3bfc04516be2d2408c8b868da7023c05083f30da608f23bec4b1028205b23afc5e70ebd1de62f884b5096e0cf23bac4b10be111b60738e110caa1a5423647719e0638423b7c57303a91dae2ce8e648ec71c44380834f0e111d7e3a38bd3000a004429f81d70b421d7c5cc81eb177d1d7e0238ba88eab12dc11e474d8ec207743d247478dfe0bac37cc6f9057e0aec37a46f98df20b043a346ff8dfe0b043a642af8b9a0abc6ee47538a7e075a3a8c0e71d491d2e2de85c103811d0e258817286a30c1c1b183508e8303dc078873f896a10b239ec00d0026006400f8d6d08611cee6c883588e730f8c1ac473789ee157a39ac0a5012a0692399c30f07051cc61738eb68e5706e40f04729880e1aae18e85c28af31aac2bc4727867200d428d47258e42170a391c0cf1bc91c861ef8551063a0e1238ec6c90a8d1a9636486a48e371b0c32647198e321c6c3f880e711cd1c6e07180e910c91c6640b88a101ca26a2389c27f0266370a386c5870e1717642fc470787fa1bee2f185c285270c9c20c86930d2e1ad432b850b0b520a4a379c3270de313ac28246ed880a128c74e84648b2b0c9428244dd83063ae226cc5a70829130e1bd83be891713a4282839706931a2435b43438bc6116a14cc4eb1d32151a11dc4eb03fb1abc361854683f715cc03f824282f700cc04441318386141a079c4eb00c3141c02fce910d7100fe615802380461e0c01187330ebe001c00b80610a7a1dfc29f877d03aa071c0ee8b9280471bec13f805b00aa01640118745007e172478887d700961ee460e87e303fe0dbc620806705a61cbc33384b50be21b24786404b8966172422c403f80461f2c01f805f0e8a1bec02d80550ad6012c1de84af096e1f5c397813301e630743f140f384fe016402b81ff19aa13646e6404b8ad6012a031c75d01d21cba02fc05b00ae0fd41fc86330fad012e3a2809900b6016400b85970ab61f8c0ff81e100b2012c29c87e103ba2e92025c7ad0f961d1400c800700b2005c3b787dc807f08ec37e86fb00461ee43e5809b0132023400c8007002e1eb419e83f303c20fac1918d2719720a6c6a440238dfa08ec37d8061007e008c02580630032001c02f833d013602341f9801702621ce43cd87af07d614fc3e081d5064a03ca098c6fd04761bec030803f0046012c0318019000e017c19e813103f61e5c29f817b06521e8a0fdc53f02f60c8c19387b282f7001c00b853f03aa1d4c6858cad053633c2098c00700321bcc39a853f0e7e0d0419382bf1799032e0e3850c80cb12c40b740638136025c02a805900ae3c4425a8de302de1cec26980cb0e161d4415e8d3704460c046a1404b804600fc37e80610df608ec0258f111bc6018c393404b8dfa025c046804b033e01942d0830480cb019439087250e32006400380170a7e1cac1a081d5064e03ce0e38d1680cb1c8402d80550032001c1f587230a7e15ac1a083ba809700fc37e80610df608ec04b808d002a001c025819f01e607f40998c1d0261018e04d809700ae1f34269834880971bf4030823b00aa00640038ef10e761ef43cf80630f62019c191833d0095018e25780648097305c624829b1875008e01f809b011a016c02a8019000e015c25d80231e223bc4253804b0e761c9c3de84af067a0fcc3d8879f00ce0c8c1f58c52804700fc37d86fd0476025c046805b00320054003805900c605ec01187290f9a1f546f1863d0f7e067c079870d0f420d043e8819501ca0c9c635402380c2016c02b80590046025c0468015000e122c0fd819f01e607f438c871b0de107f602b8055181a317c776829b0eaa315a0fdc097011a015c6f187270e16067c0ca8b5d198a0a6c660417b8ba6025c046805900ae150c098817b1bc61cec393870b033e07fc0998195198505ee0308097011a0054003805702f61c64099819f01e632645ae829b18bd05ee0ff84bb012e023402c819f0bf2165c26c84dd19c104c604b808d002a001c39e87cd1bc6067c079874a80c7307403184b7096a1bf42e985e90976018437d823b0136016c00c800700b2005c02b853f0a7a07541ac85f90aea16641828165090211941fa81310e861f1c38987d500461d643a9848b01ce3172098c019000e0d0c13f817b03f604c43e241fb80b6016409887410f6a34e43ed413184fe173c276813082f71f443e984eb0b9e04c60ee819680c7174c25d85c50b2a17c2025c05b00ae12c4253403f807e10dc37e809b012e174c2f4804b09a617e403185c5096a36d2031c4370901017e25b80648097015400a800700ae3c442588c9c807f10dc04d8097007e134c37d86fd0476023400c805700c20d5c0cf82990e0e03fc5ae804b097a1ca2025c17b00b601540258059026604c439e86ed098606546508c0f194a328c0fd81fd00be018c1858df48e0f12f4386429980ae0a643838e270e191c1e07f8b72869304cc14cccdb193e0a6c66840cb98a2306414d8c3c80c3026400b81e0807f1bec37e823b00b6015c78885d300c2129c25484bb07ea019439885e900ca026c046805b00aa0064003805907e60cf401f87250f5e1e6c03383eb1886314c0ff832518c500fe03284670e0e1a3401f86990f2e14f46ee87b480cb) (ReplayFast.packedGroup 6 0x6b41848025005a2cfc1d68bda86130e343038049008a2dac0638047175a00f42258b3f075a2f6c1d085a517ce2eec18480508b4b023c0028081008e01245d685a504622e7430bc1eb1785112e0ac844a8b4b023c0028235010106b60248b1f0ea9014602881ad0005112e056806a879f01241e78bce887316f421943cf886e01243d986cf17d50d4e21c85a50ed20d4c050808f07e6179c3e78487090a0f3625983fd08650d4e3b485a5079a01240238045007a001458d8b51179e2ea45b38bcd079e05f421f83070b2e16845ec8bbf0a3e0d4c3368617167a112c11e47698b4a01243b487bf979e2f341b08bd28ed316943df87688fb701243eacb89171e0d845c54617809a092c0578616849b092c12647d3808a2da43e8c36116dd1da63b48b58849b09345db47bf88720f342f384bb0092011424387bf09091f3e3e885e70fa91efe20f85db08c91eee050808f07e51d7e1d98d988b4b16943ef8439002600146c584250e0218722d2c7df0b4a1d7a36dc6970cae0a5a2d2c439084a1f4c5a844e18b8216ec2324439879a12ec2d28b350f9e10e4050808f0fb60fca21cc7cf079a1b6c59984e109762ccc2d28b230f7e0d9421c83630f7610ac5ef4b33813a023c0b2819e8f9f0f34023801116662d1c36d8b7316f62f245fb8bb306c22f843e781eb17452dee25d85a50f652dce0248be909aa2faa5a3cb470fa208f25a3c3cd0976169459ac7b316b52cce59985a10db7012436d8b5496671f440ce4b239722136c5fb44e1897601245c584e117d52c760e58297162b318428648e7809221965e78bd506ca2f4a3efc013000a17242e383408fa3003c00285c901ed1dae2e3856f1ae51b6e5ad836516b10f361b886f5079a1b6c5ac8b5b0142023c1f9859d162a399424343cd8dea0f3236dc6f5079a0dc43e8800f000a00443b58b2317422fdc75e84270db6075a3b5c0a1011e1daa3eac7d5090d1f6e25987d28fb316f42db84608fab109c11e47d18142023c3e8876b87e61f4c2e4876a8fa7003c00280f68fa30dc437a87d1079a2fda3e8c37116461bd424384270fa206745e347d1808e07ac5d847cf8a32364a3d8c5df0f611f3632782968f8f12cc74047c5813a023c0d247c3873e08f23e0c3ab04791ebe00980051ca50dc6024825106e22f3a11bc519046e07523cec09d0e63023c72c47018b8e326a340c5150be118762f8856b067d185625787b687db0dec2ab43e98dea1c521e6c47b0e290dc60248251013a023c2728e59171509461b0836507d20fac1f686f501420274007879d17c22f345f187af06e2134c1288b7b1bca0bc439882c884a301145b48047175600f402781790bee2f94128861486e32c745f186f507fe12b4242843706e212a42f880a100261c021b8c489163a011c5d584a117ba0c2c1b886810c3a0f346da8be48f5f0d841b2848717c11e7637a879d090e1eba3dbc09d001e35cc0a447af802600143ce83410a720d9437a8bfb008e2ecc2fb87b70fbd1e763a68365014202742e4879917f61e943ce84d28afb011c5d9803d17fa1edc128857c8f4b176c3d8479d895a17c23ccc74d084a04a23c2c1c91c191dfe3b18b49165e05545a347638ec62cd40ab8b748ec705640a98b328ebf17c43a6c013000a15ac28a833e8e0315ac2b083848dd7013402986eb167a0e9c5e846ff8dd217fa37cc25104962f642cc8bbe8deb0274047875f0e9a1bd42f386f90dfe1c0423e81a50efe0d845e684290ec214f43b1477f8bce01245e7470f884a17c2380c049179e004c00283610f822f3237fc6f50dfd1be63c286f58e9a179c37c874d00920014008870108fa14f429f87630e1e1bd40eb81c917391dde27485048ee709c418247018df21c0437c8049008e004c00287050a7a14fc38883410e1e0c9c5e68bdb175607bc28f8bc10b322f9237cc2eb0df11db60228bcd02322da23b4c0490ecb2d541b08b528ec301143bf46f98e9a1d942f3875f0092011c02286f9175a2ea45b18119169a10a45d583610f311be63a6876508fa1be43b087690f391be63a6876508fa179c024876d0ed214f43bb834f0df22f3a3b4c0ff0ed11db629e876c8ed31d342f38045057e2d9a3b2c7af0e9a1d7c2f3853f0b8a14f40098005068201243b487730eca0afc0ee8bcd179e0d843d24765813a023c022876107d60c9c3b28bcd16d215ac08e8d73033e2e223d7c74d0bce1eba3e0c53f06811ebe0238045001e00145d48b63023203dc5a64799857e1d823c7c5710be11e2607384188e9b1e243cc8d830f0a376c0238bb3000a00443a6878e8f131e643af8047000a00446c185d30f122ecc29f878f83ae2e8c0f582fd17911e260248013000a2fac1b08be10f1214f429f87af0ec51e2604e808f034a2e440248beb008a2dc40078005022e2d6c07b87c10f120d3c29e878e8f33174c3cc47c18baa1ec23dfc46908ea1e723a6c53b0e991dce3b981dd0fb11ef60f58bc880bf017c75347b780922ff428f8bea8f5f1ec41a0479f96ca046c5a7475f8ba61d7c023879f1766003c00287b30f6203dc3d78047008a2d8c023811b16991ed613d81c909d23a9c2e78dee8f3f1d7c2e9879f0f331e643d887b38f6611c423d879c8f671c0423787088f63012402283fd08c11e663cc87af8e0a11d4380479988ee11ec3cc47698f8607743b4479f8ebe)) (q (ReplayFast.packedGroup 6 0x81c02d82710e0a0e2c009830f0e221cc41cf8e490b451cc61e083f11cd51c46138870500b601e4735470587de1bfe1ef85a2801f1bfc007470384de091a37fc07f06ea016c3818705095e1bfa382c13b0e0a1c2612e821c8e0f388c6eb8e0c8e0b00440d88e29048d1c0e25781410dff35dc25246f98d661b1c2a646ef8362146a375c3271b4d003e00784af0dd31294369c5b30be119fe32b8bfe8ceb073c28d4673895e0f1a338ce970a0d19be6fb82468cdb0654423464b8db610622ffc0e90bfd1866571846f154d003e16e8619001d18de23a846914a5189623a84691321186e0db825b043918660498091043a006c0a34615819e03e2307c47508d22ad2303c47508d2214a007c37500b6097476a8189001e02a2302c5c70be117fe6378c9509b6325a29ac44f0a69122e192848a8053159c01444c3895e130a2fec5c90e0d0ec605e83b08b4b095c769434b895a0d2a2bec4b11d9113ee06a8b9e893f158c73c40258a560092225c18b093d0fa612d8d70879f0e1c1c283ff061e10ca1e5c387070a007c18d8e6f04350ed62f785f90b720b7425243a78bde0e960a08373894a170416f437186e20214044809506960e1a1b8c00d005e3a2c1c4435387ca097c054435184ba085a1a6c1cb04550d2e0a0804c865706bc0f0430b8392141a12ac25503cd0c260fa8ea70d6218da183c01b0012075a128c0cd00120074126c3410f8e0cfa11bc1af03c906a675f855882fb02f404341358bb61014263845a824f131c7504103806a03e2075c3291d8d01460288c31199103265ea80c796e204645ad40b7824e2d12059c995154e03a446b409f95e60ca456f408f83620752026c3ff0949012627d8020808f14b439c40458cea0bea01ec03d11120724448403d838a071c450402b819a0aa40864029841e0902012c5b70b6216f40dc825503c50016019808080070d9c1ca8029078a0c1c23883510ce619c423b832a80030d4c0248003000201140708b7106c600ac5b44001808a000c0008049008e001458b8b6316be1b4c3e287d306062d9430a80b0800b000c050808f008a00141f9830916dd00161a98003008a00145988159004a01340238b63162e012404f803d00220e3422586050c4a19bc1848b6f0b3a02cc1d584af073e2da43db8b6d060e2d741e58373019205d432581350a86168412682d1043902ce0228b170be102be25b8172800b000c0228b17009202bc3e983cf033a2d946cc8045008e2d8c0098005067e1464058c1eb16c102be0228b170142023c0d683f2813b17242e2848680db12cc219400380da000c1a98001015e045c2f3848501c2028404e808f0bce121c1fe8433096a12cc0cf83f30fb502be036800300020d4c0578d8b01c20274047800f000a0ff421984b5096612b40cf86ef0292020c3b140af8dea1212056c3f9082501b600180010f32362a035c1d10a3501a60ac80ad00d1014e20785c280a305640a98c2480571ecc009800500a21e9419e400386a600ac00140518f8e1bd423a87c88057046c1f4400386a6031c02480e1000600ac5c8817700a20f141a6834b07962fdc388870902062fc43d8861b0cda1c143038be1064600b4381844b07422d0a028c00300561ba45c8805117220c245fb405182ee16845e480b30b2e15f2015c09d0e620002001cb2500920d4c08b8b9100062f841b086d317ed000e1a9811717222c9404e808f002600140cf874d0ef100061a98001000600ac08d8bd4805701145b34003808a2d9c0018b1b06a60384000876100921db41b086d317a5000e0238ba9163601b45e98051173206a40018013000a014c19e833f084a1454015405380020d4c1c686eb018e03843b08049013a023c01e819f02a212dc01583b5074a2cf45e880b100d60c2c2fe4051800a004c28c833f0f5e1094008876f00572c6c2f8400386a62c6c0478025005a00ac59e8bcd17320f3c726400180920d4c022800500222d9c063805117a60d841e28bcd04a205f421f80b7177e0004012802b167a08dc5cc400186e200041a9804516ce031c0288bd300920f141b08bcd04a205f421f80af0c3618640298047175200f407587af173206a4001830b17a20e9c59e80b10df217fa075c04516ce031c04e808f082238ec075437180a2239c5e9804906c22f3458d8013000a1e72000c0af0c361864024805117a60d845e68353008a2d9c063804d00021bac59e838d0b4902de0228b67008e2ea412580b70dfd0946024805104a22f4a057c04900a22f4c1a9804516ce031c3aa825080a701445e98309170d0146050808f07e62c6c0d68b3d0f8601245e883cb00a60e341a9867f179a00b4183804516ce031c0238ba9163600f4028859d0df216841b88bbf16f202bc0bc860e8cff2c6c036c7c10f75014602680471752027c01e80110cfe181c001805106e606a45dc85431732085c10f822f00da02bc5df43cf802600141d983ce8f3b0cf419f84250d011da61d185f08eab05f421f81028d9f14fc23f45a5811e004c0028083067a05442d2466d802600141ce8d7b1d1e0cf230ec51903ad18563ef8013000a1ebc28c84250c39169620880ea879f109419e43bd895e0ef21b8c615047906b61d7823c809301240228b6b06a62f3c1e7879d171605dc06381170206186c0d68be90613136c1b841ad80922e2c050808f07e6) (ReplayFast.packedGroup 6 0xbc430685db05ce172c3b6870d1121314e0f0853698a30ca41938a9e9887039c20a46ef89ea1bba61dc3f9186b11d4193841286e712dc1b94c0f80720d025f3c3291d192c8e1948ae1981e1a4c209400f86e6003c0fd462f80d618541c543cb812a029c13b43b5839222821d3c0b90101004600885eb0bde15ac1d38c2516690e9e008856b0ad215b42f785eb06da1c3461282e7074e0ed41e588cb15c22c44317895c87972c8c45243b5802215b42b583a70bde0b9c2f58c2517ce23321d3c5ef074e0f2c1ef83b497cf00442f782e70bd615ac61285690ada0db45f38937151a18bc5354c27821a11925f3c56b0ad215b448c89a317ce270a612c5d30eda17e41c287210636129416d85c296633c1420c48a181d22cfc763488d81ce181659886b68bff0ca437841fd86521412008c1fd095e18140fe84af111a0b9c2ff8c310aea00441b68a7114ea24ac338c4eb039619c2446c5ff03fa12bc61885750e1a00441b68911135a26ac27685470d8e19f44468605135122363868ef7135517fe0fe84af0c0a17fa3a9c27b09da173c2a386c70d660fdc53f45ff83fa12bc2ff82e700221d4c46584af186215d42ff82e706da228461284eb0a8e1b1c33e8c350de62232612c5ff118d2286386836d1142222461288a28ea707f4173801106da309c3a98c3a987b194c35a8ea6987712bc1e38a928ea712bc618857505e20f1c0748a8d09d6151c3638651126e1d4c4f04c3583963bca618cdc50bf1309e25783c71831309627585470d8e19f477b4c1985ce262a60bc27b051d303663082969803039c3f5479d8f3a0a525eec2c10ff51d4678287508ce319c42a3471d8ba617e20fec01105ce0e940fe871d14ea0b9c1788a71125627545cfc1cb111709ec445865311830aec147488b89d62e7a38ec01105ce0e940fe897e874b01ac5ee41fd80220e94173871d1802232c1d282e706da231c466888b118213ac2e981cb0bf203ac2ba81fc98030e941738896874b12c41d2876107951c76173870d00220db4606871d14d224d45458a8f0652072c03384e9125b0e641a4850a8c5f0ca4033862e8e3b004460680e905ce0bc4374836d18021c741948c0f0ca61a4c20c841708ce16ac1fb8135052a072c496471d89d629ac4e989290ba609ec0e585f9052a15d438e8652981f1ad43784c0185ce004460680e914ca24c403381510c2a0e1400f801d001a076404480f9038a3002606c2e70e1a0db46068b239342245c4e089c50652019c2748b22981b0db44c2897d065224340338be297cf019c1948be387320d243784bdd8c2a0e125e6c5750b452eee0188088874b12c41d246ab86361aaa317c0e907321a1434586910c5e105c72083f5025e12925cfc6b50a0d2afe29e8abe80d7007c006806a8c2b029c04a861496f7019c1cc4b2387322c8c3424753839609ec14a461584ee1bfa035c31d061e01aa24cc33d0a35004e01880828023016c008861509322dec1e3849b05be0a1c5cf876d070a004c0068e290ea609025cfc091014a0e1400680830ea609125bdcb350c2a0bc4173898b119a1c3407489e1152209ec2e781dd05762dce14f86e317fd2d1e6308294967f1adc35c86570d2a0a542d5841696631a5420c449980222cc424c8b3585ce29da598c01109322cc4599c2e715252cc659885390c2a0db417381f913160bc446680e915222784276854d0d8e194415d8bfe966307e4008861506da0b9c549898b14d62cc407488cc96632a3470c83290d8e1b2c34886890832137c1cb4b238cfa141237fc3d30dfd2c7e206814509492b8e0e48ea691cf0fac245472587a60e1233fc0e90cfd12662e285d3078e17e416c84990e49136634a84d88f270fac1cb470586523692374c31507b60e1230ac4b10bff05043744373801e0044050870500b60bcc17a82f111ce02541f7860d0eda2b8c2dd85db1316068c00482df1d620b1c30a85fe8023003c25785f10b8e00441b98143078e0dd402d82f30f26239a571c2f515c6052430685bb05bd1c16138824104861c141d486e1071616d400e82df162f06240a44ae39c52239c132c2650b450046257837500b617c41388eb50b66090412184a500fa050c17180a90022075a473ce291d6602a2398c0910e61214e2ed85c28fbf0e2c1e983c08cdb19b446347b780b610b4217830f1c611cc60a48095003a0e2a1cfc6c70cfa1bc2007c00f0f6e1f7c1cf873114ed1f7e1cf88530fbd1e66074879890a70db4398870d10a6172c2ed85dd11232a4c3d2ca87152229fc4f083f90f49214e10380a10c1a0e2c16c82f506360c7418785c31d8617b403c83f107811f7e398898a8fb700743e9c00d01ed1f3e00681d68143004c05047c9880e0082050c0a107151f162ea845a8f83375c03747bb8d2a1ada3dbc7b104ba087400f838b014a0fbc71580448f630f7c12f87b08f67176429b47b1843a007c1c547af8b7a16dc22d40d5830e03540a447a59ad209ec2768dc08f3b16ac20a47999ad2372c752447381fe11ca303c4770c0d1ca618d801d0b8a1754232872905020432398c5c50ba617e41ef838b06360c74398477980420a243b7c4090b851db62e9860c8ec33714306475581d2039c3f4474d918e2a044ed8a7901d20aec5ff87111ad11cc62e982d90b8517fe2428d65019221042ff87e88e231944351439f8416)))) (q (q (q (ReplayFast.packedGroup 6 0xa8653189d9125e2a144c18a55039613ac13d83250a161ae432b828f057a2112143cb35125629a42e282f1096a174c244814107fe0d2c2548e9109960db437483850ce216fc14382f30bee003462981d90bce0a8453a8c9b03922e6253ac97b11ce261a150ca69054225f2534c92b096a3092301c6030d5d24ae3e9892b1cf229a42758e6f173e0fe453a4b9f9c4e298a3e9ce790fa529d66528b23149d24ae53a892b05e227545cf897e9da709ec2e886b28617175425a83fd08fa1f142178037067e03b4186830b02021182764ce2b019519ee33d86b69d6311f474043519d62044400d828906a13afe6e08d689c4f389c52a4eb7896a1f12759c47d0f8a3a0419080e10d953a6627585489d2f072c1158e831de53a4676d83509d1b08ac741c6490d7139e62e28e629ce3072c0794e6f88ea399623b883c9cc3193c310444383ba148a164c0ff0ba20fec25e8e1b0592110a72cc3dd09a5394e00f840e9c9b09ec15e8f0685430bc453189d319aa09ec53085d11c8220fc32680ff057a19641504e41907e24a44e982bd1c77072c60b4d3b94ca295c6898a8a98a329941f58a5694d3314469d8a5b14d20fac718ce8d0cf20daa713c3eb064a2114713847b0a1638ae35b867b06d534ee23a847710ad329623a8752992b174c76047d3828212c46528d3b1ce212a41a884cb099a0a241c287d31929389e0e3892e9c0b190c1af4d3b8016006c69d4b358a7e2cd26fac27b01ce37861918b309baf05b40b7802f01ed372e1fb8e129a87350c551847110a1371674a860902dd370e23d8aac9b7702941f94d9d8aea12ec38e4d9981b204426c5c40710a535de1ee83869ae3101c2e14d5786da0c841db4d4388de11ec4304d3b81ee336a460c27b038a2302652c1410962329269cccdb1a6f00cc0b84d278976151c2ba871c8ea3039c3a84ca58b8210341a8800b19492cd659a8d0b89621c02678c3dd0709333e1918da6983315d42fc471f81ce1c7a59acc1905e21dac59a8ccf05ce2a1a667cc5f1a2e333c66883f91a160dbc6788d2385ce2972685c27b1592257419184130d2e195c0e2828f057a221a667c3f9142627c46678d0a9a2f0b9c5354b3598be2cd2689c3f906de11d4678c32307d633c2685c32307d60dbc678c413072e3386343869299bb0fe42474cdb82da05c405c808499af002c00f833c99ab131c2be4cd188ee3322667c47513e1329607b8ca49993216423a886a8c1f183c435847115cd32ee1a78cba99870e1c660c3dd07be1c7265cc485085932b6656880d08e22642656c47b08de204a652cc95030605b2651c3fd10a532860468097034a1b7a64fc09509a5327614382890041022e02b808a99370b0415d88209933277c15e884a992f0aec4f04c9582da39840b847df8fbe0efa635c0a709a5318e187838498bf12d43804c5786de1e4a618c1c5051d1cee27a84ef0e751f161fe847d08591d860e182968e5b06d40e8469d80ba1cb2220c56f0a350c2e1fe830a86e31104164c69d0d45003e0078c3105920b9c3b0400f801e12b42e483710f8930962b583c68f8b0b9c54982c98592003c3e2804b18ad1f16164800f0b9212b41b8c45918490c2e23e87c485930b9c4c5837118620e241c382f10c1a176c17385bb001a007c00785c9061612d42f8856d0ad20b240ec8a8d150e21344f08a7f126e0af425e81cb1a250c2e1c48387061e0c7400e83df07a602941b6814918be15b416f85a303f208bc28d8a8d09d60c2c70c4c5f803e0d4262dc01d001a03c21a8c35105bd30c6025800e981b15ac732437185ce0dc2317c6510cfa0a54317850a963f22043ccc27b01c60af46dd815c8ce312b41ff842d1d1e0c3c30ac037067d0e962b483a486e3003c1b8856902510dc6007861513162a341b884ad126e15ac1b68c310aea19c21b8c00f0696233400783ff095a0d2c58f8a8d09d618544c5836d14d624dc03381cb125a0c841b88433034221340788195014230a2394c5df0b851b2e6068ec68c5f0c8407084328c2b15b40078129895a04a2050c4ad07fe01ae01c80350865003e317800f05ce29d2008c56900d5003e173800f18b61e6431780110e1a15ac30a838b1b3a0db4050857505ea1ca453984ed0a8e1b2c3538a6f1ad229b2050c56b0c2a0282007c00f18b71e640088c578eda0e1a3ccc2e70f311bbe3778216912315a41c3838907a60f7c715806a8f4b15b471547998c5e29da3b0c3870eda2a4a317c62f05ce00446ce836d0ec217143b682f507160e1c394856b1ae626245428a7d0f32232a3b0c62f16651d4e19386f31c0a1ada3a6c32911411cc61fb8afa8c5f004439882e70c5e003c1c3876d0e9918be2b4862e8e9b1cc4173874d05e21c34008836d070e18342e585db0f491d3629f8c188e630bc40088d9d06da22442b582e70e6217142e9876d1ae617e417a838b0aea0c6c18e85c304f21ca43a9874d09d6151c185c6c70cfa0c2a3a9c70d06da26044c2898712be260c1fb8d6909d6173c6e0473180220bc46ce87310bb6183417a838b003a0c6c613473198320044448800f05ce0bc4386836d0e6202842ba89e10ea62a42398c56b0c2902861c5801f0ad6028402d85f905e60bd42dd85af042e02a46b9873105bd0dce25b8de0801f15ac00880a100b60dcc00782f50ec238a2448c011070e1db4173898b06da) (ReplayFast.packedGroup 6 0x3efe130872a9f7b0c6c24e838a897f002c25f4f0d89660ccc2164bf59e1a00821f2c3e507ba2fd24bac4051e4524ce0ee827f053d24564998a8f03fe287a0bcc91512ea07fc4e2417582f205d45af4f7f8bde090a6dfc4b51efd366e1fe8e81085a00dc6cd460387f213ac194850506de180a663c037085933166d283f71b7d12361fd848c988f13dc6234c21998e30840ab8cc49f770e840178e949f7312d42194fb78afe2fd27dac5ed02d9331e0ac8c20985f09840f0425f84be08721eac3d506b930b625984349847308c0ab8153185d308e6118159198d3086616815318413ece0e281c71385247e7d98969038a247a7d9c1c9038e242a7d8cb65023e2f227d7cba3023e2d827d6cedd04293eae1ee87329f533b746d54fa78ce212a206cc0d902293e9603388049f3b00247ce4fa384fe0b527d0c18b028d3e7e0c781128f47048c3d14f8b807200841988f8a9f3b007419f425b803e00741458310836f06dc12d81e09f370f6c18a835e9f330ff422f4f738ac63dca7cbc56d04813e561bd86329f270334088426384c6079a7c8c18d02253e3e0748bfe9f1b12b40934f8b807207627c4c5bd094a12a418e8cf09f0f12c41e34f858bb617e42638f8387ba0e0a7c0c565078d3dfe6b6842c8b071bfc2c185569c130fc47044f7d881211827bdc039061d3de62638eec9eef06e40f24f75843208540df85569ee713c42ac404d895a01327b8c68f0cf13dbe7b58e109edb2ffc7b5cf031d493da627b8e2c9ecf04cc70d4f659bfe0a1a7b1c405098e11927b0c5bf0b6e0ada7afc27d0bf53d765d4851f179d3a7e2c0849e9c5b159c7164c478ac2311a741c07f1d0532ee2588cba8f6315543d84e7d8ade39f2261c565098504fe258813e877712b474f43b9877617bc1dc4e5b8ba6396a7adc6b10a193d661a78d4c9eaf03a47084f559bbe36e47084e558b123952350c3f901ca10543508dde9ea70bbc17680a88e0701d43814f51806600dc0b543e98ab20fa429b4f4f80aa016c1df4f4d80ae016c2544f4b821211847a4cf1f08bd3d1e08482b69e8b354c21f8d4c9e1b370c7864f4387f2105a7a0c3ff08063792013c093004d05fe0bf8de49ae300dc07b449989ea12626a0c407063d34d62f18d709a670914123826b0439094e2c282530b4508a60ff82288f372e1c3cd8b509a1307fc78c871b8e36152267fc331080210ca623c57f0ab11dbe2ef876e893315a424c4c459a6a35041118c4e861f016c1874c39987234cc62382251a1130e661c8221044e311261ccc39044633fa6e2c08d013209da09fc13f1b891bee20286fa9e7f00441c54f3d80220e1212cc4870685094e12982590ab13cee12982149e7307fc1694dbb812236ea6f9c0a31be53cde0d8821a9e6b0afc160896e9e670b841654f318126029c1f985a29e5f15a427885990ab13cb60c48de48f532bec3d48b04861f0c3c0104f2b861e1bfc1c144998016007c24c4f279e4e2d6a794c271048d3c9e5b88117822e2e42792c2cb0ee53c4e78989189e470c6c1c14c518b8216fc6284f2184c2078a78fc3e106b104e609c816d0302037a78ec379076d39be11e83b694eb12c4206813f14ea364667884a894eb12c473784a5070a04fc6c8473194ea1cc4575413b8276129278dc6ff070d17862f08dc30b853ba67748b989e3307147064f1781b2170a789c97903fe2722786c5e30edd3c162ae85850429370e1418dc29deb02941ac4eed880a39ba774cee9177d0f661ec83f29b870a140104cd187ae0fca664ccd11b863322774c1eb1751350e1f5836a934b178c20482850b85189631289a508de263a303c6071a853b6e4c582c110993afe0858e869d23034406985c29d0712dc5de4e6f8962128a735c1a502d5390606b84609c4f01d40b74dc5881a129269dc075048534762b384f1041e346e2c085589a1f171c3ba42e385c639aa670c07504de090a66ecb15051d32f6230810108b532ee0a084a89933256c0e589c6992f33fc68d85451a39314618f8c9c983333dc68a85451a1d2e7e186835a8a8f13ac2a347a986de2b4a000c0010f5129f61948a7c8527039c1494b4783f20d4259ace8304592a161fb8b2294fb0c9c5504a7587f20fec573434b896a10ba143c34b050d29a6150828e94c3072c5a38ec689f309b418240498bbe170c27c804892570cb4219448f8b56123a3e9c4bb18311e362b583c0850f0b9c59a828715190d2e14382e7126e0a1c17882e713162a4c4f081cb04f63bcc1a586b88f17372466e439f899e17e21a8c39f1d310d2e32b8c97051d0c2e2e88e12850f0b9c59a828705e239e41a58cd5061624aa1a5cb35050e0bc44ed898504f639e45328a8b14f20d2c540836f173e13b429e8a8886970a1c59a8a790fa6295c73c8c51096a0bc44ed878d0f1605041ff834b0952132c3748385108e0d44179853d001a03fc5448dc519751f4e59a8287130a0bc44ed8a710fa62a04726884693bf33841cd492b950234ec53842a198c23b1a030c5d30bd20ae40304287925629a41788b3506160a1c1508cc306a20bd4530893513be212c4c48a7d1932072c13d80ff0ba23ba41474a6189d629841b78a8514e92e7e2e883fb1d7d2a160e982c5193607246874a759016257c4c0897b14ea03fc1f5870d197a298e1eb84d294c3274c530897d0ba20fec13d8e5f1c81)) (q (ReplayFast.packedGroup 6 0x36bc4b68917922e40a44cc90311d920fac73c89a0a0630c841938eb7135936be818899892db1d643ab865f136a1c0e2b685db1faa0bb47a9870319c206c4723469f8ee6066c7a9465f93921d5c3ac865f0ada09c417682e705de174c60a87031bee338232fc65f05d625b415f881a8cbf0a1c4bb82eb12da09fc40d8e7913420bac4b68dd30cb6197c358869f1b5e169c1fb89ad18be27042ca8998a067132c30650198ada09c480c8f289c5716541928e2aa06311ec40d502f869e2faa816c4e9088540ae2f387729df314fc19d470586521c1477c86928a4313a429050298a7e2702813c0e908314096074815a98c3141c630901e8abf13342af8189094d037605484cb0b1e03742afc5ef1921037625384a301ba16f417382f11d56157a264c4c9027540562f88ff3048d3e862e285d512ea170a659c4292029304e01b8fa0911332cc4448c128e5313bc39450238eb6190a810c461019a32f2095c0ff0255407e13e82949287243c3fe853f0a7a25040e489430582038461e8296a03b0adc1308e4a9d0309840f3431389d207f2015c3fd1d0210b401b833f003a0c4c186845b08c2063c086802b0bf935ce2b28d729957158c65546d784fe1b5a7efc1cb0d62193c7ef8506a03711a4382501983a6075c2b68e208c232d5c3085017889a3e7a461c0e301ce230a66ecc5b0a0236cc00580f08a5f09f466e418b8a5e098a0a6c147029a062c2515015806e1f6c1a04cb380ba222465482271965404e3218356a02309847394d8181263602807c995131a0ca44c7500d806e385a474c227044633b2433c8e910ce0394074881890cf219c07189aaa01702e40435009878212bc1c583b887a70f4c1c14efb811a025c0d147c981a61f222a4c5491df60b4a803c567078d40162b68128a00702e4800c02f010504ae07182bd025639845ff4fff8c860d6a7fec1f904850fb62b283ec9a0f072468382969ed317642e985409cb30dec73f4b8597022e140f58b82966b2cd42834d318ace083c1224d2f89663092690c57f1ed116162c28d20866b0cd40364d0798c21422680c1c901e533e62b98246913f227c47280e3134d227e07280e7113d089667c8223044a34041ca8d0699f333e41138d2f072a34c267cccf9072a33f25b3c18b1cb103260c58de4816f032405b8b6702362d423c7c5c70f1d3f266088bea9f7b03a43b88418997312d465c4e23825e388a78bc3210243070c76340c78ace083c2ae40b7818e048405b479b81ea1e6a30ec0390c39392e0dc81e28b3b3a7405a83190b3a155a655c4f10a35324e2b382468aa315441c58385095e12922a9c5f30aa6170a648c5f90b6e155a645c3df0aa22fe2643c3611c950f8e76e821c835312740d48fbc86bf0f8c1af4c778c860d62610c0d71e2d30560548e550c261832608cbe106c22fda605c3fd1f9130166108c04922331dc64382211915223e274852491132224112822118292226608822319551ffe53b88cd01d2262a3f2c7e50ffe223c07388888fff038c07289108fcb1ffc3f280e90ff104ee258813a980f301c6484c099812324c1c98c0a98130e541c78c08835f171c0d781d69ff700dc07c4ff980aa38f41224ff787c2183258dc2710b8a0b3c76d8b1a91d31fcc47480e711453fd60c5849702953fce05e83af19a13fc62e182d90ab93fbe06d81469fcb04cc6e647a38f361e8c5a4811916bd3f861d184951f553f461fe8728983f15bc7e8478183fe016c02a805900ae019c6208c1f06de04cc3c04fd189660ccc7a74fcd84fa3c1a736c05500b239b271ec007002e075a639c225044631ca65fc5731ae51cde02d80590e6d3176033839a9853015402c8e3d04852dfe5bf8c5c82af30a465f815718c938f602a800700b2005c2b881d7047d2cee04d80971e2211f42694b399e3238f411446398c72383259bcb391f9a2cdc1108b3a9f9b088c1128b96976b026404b802305f52e965d2854517693e862148340972b19847074b3996722e541138bb696331014255475b803e007414547158ada0f1a21cc4b3066610e473e4675803a102c3198fa1094517ae02c805b0c790ede2b883390ce900a6107802905d3091405d8082851b13d40e68e7c8247131c72b40259dca00942ac40638eb6048c2e2881d051a03842f68fcd02e62c6405d8fb5025e1c542e3888100c63b6c15d8fe105c20ba412b883b0152383c332867d1de6221c28685c50b8e22042e4886b0bda17ac190832910be0ddc1db4b198eb6171415c83051db5048e3ad812316313f362e28fd101ce03a43fb475b9fca3f342e485c5135e17ac2d18063103a03944538edb0b8a1d6c0cd81991ca93f362e285c91f9a0b044354fcd80c63f3407380e90b5e171438a87f7109a066c7ea8f529f9b17142e48fcd15cd3fb64038feb904e03a43f34fe986ee155a7f3c03903ad3f962e283011db53f8e13881d29fc317144184fdf8b520a3a7eec5c50b9233227edc03903ae007c1a045059bde14127ecc079048d0eb61d68dea9faf03a446e4fd5899e18327e9c81d039622027e8c5c50b9226bc43580e311d93f3e47680e7114d018e07085ed0b8a172404580630f953f364db80e710e93f2e44280e7138d3f2639c84649f8f09f47e2c1ff05ad110e2e784429f8701d4123461f8b92187a445c1c911153f0613d80f29f7f14dc7df82b10b85) (ReplayFast.packedGroup 6 0x8a477944438fa620d46c48443153e2a645128a9515361b7417589e28dbb0fe482f8c531a4e173c36e44438fa620d46c48443154e2aac17589e50f43222c4c744438fa620d46c48cc306762afc175800120b2364c55d84eb0ba61e8419485c513d214f455c850503ba1ddc1fa83f70d5e3ddc55786bb1a4a26f47a98443012615141f18d1e9b270ca47ca8d9305d627ba6c9c3f90a0a416a55fcab7145a2b041fc836f157e349c17589ea9a4f13b46934d898002174c2e285810ac2307438e82ed1fa2417480382711b121e9425c8609202a3fcc6c983070e8520d641a8a4e845308a435c506188da263282fc53d1539417612e8f7500823ea241ac83514a1349e13f85cf0d6618c43638d26906b1f4c52b883514aa3e5452d505b8a7a2b1282cca2b1f2a28c241ac3290b0206bc38e8fd103f220d482d86af20b219840378992a0b70ca43bb850d0392265a82cc1f90d5e1adc330869500de0cb40564835945628bc1fc87770d6e1a5420b897301ce20d27e8ce7f1fa227223e9c7d315411b7627586b30cca1b742a282d298a709f44c646dd8d6617ec36386af1d323bcc0fc81ff038629d449c41af80021c340c885870bb2158427b8187188e0f94231804107063ae43d983e91f7e003413981af0dba168a3e9ca3314ba2b0c2a085d90b0e1c3417582ed18a62af43e98aac98a7158427b818707ca118c62983828fa72b2427583f906521bc43e986af0b9617742fd827f13e11416274827f0b9e1412629c01f18a51a7e000869ea0af035c6f64f9586520dbc3018d9d05311f4e1b783290c061f4c14c4f23857211b44ca4e538036394a020c5b91e4640940204e778b7e17dc2ac461180023e540a28e7706f6158416e86110ab62f141f880730779415619c87270865414e044817b006232aa828c5c1197529f65568a7d1585413e28785c2a09b170c5abc00116ad3f5e7eb8aac9c7f12bc71f504b865229421bfc37f01b93f4627e8f829ee33f447b85049898e171417f85f11b0612b424050478ba604ec31a50458b1a1c2a6aac17f02e50f1621f83c498433084087405f84fa017a5ebc51f1aa9136e5c38bd709b62f4a3a3c3c3050d1bd62b3855880031d1c000422d80ce08b2000c6f500013a2e2568e8a816302c45b14fb1970a3ec408f8faf03d62d8a821c5710c3d329e07f8ca6a08301fc67c4d159a2a34325cbc1ef172d40fe08e8b8899df34346778d158a3e345281ec4f70b1a1eca713c19b1c4d40ee10982de9a6f00dc69b503983fe3b7c3574fe587f63f9281bc25d0b7534fe1b68d68983712d421a46e38dc60a8a5bfcf2908c1055e0ab8b7e82b3151469f415782ae05640a98c1a8453192411443db87b625d46c7503580ce2cba818c16b050e3792814d02701d23042812c49d07ba3c8a5fac5e308c21f642e08bf49a6b35b42194bf59a6a2fd2801c5c31ff7103420580208207040c7fd851a96eb0ecc6f54b5d818e0f7c716417582ea2dd40bb8b5c9b13159c27f820d0ab12df61078e50878b0f146c48b7c86a701641a94adb83120b6c7f74acd953a2b341938ada8a1313a40e485089b0f003c4e0486390c6361a7eac40508bd31ce6398b2e829f053c0b5474382d605cc2588f2c829f1d0c0a74fd188e221627e7c3290c0a07f27b8c87508f62ad26d3c3e509a50da62358da71ee20da27abc4f10a813d2627485949e1b404c29b4f039e1a16f473e42af88de0fec25e82ae9b5f13a46d74d9b909a1e2e0ca82c11f9d18ae0e4806089af04cc3158f5709ae1e2c3264c8b9e0637523e2c19508ee1a82196c32d101a11d4408402b8a7e00aa196c47b08ee263a015c5d507fa11f43e28c8b1bc6366c015832d1e913f3e0718e111f933984096c47b02593d961628de29e53176c18682a506b10efe02e83be9bf322fc071883c968b0f7c1c1489f823e2d12431cf1f0fb118ae09986299eae36e481240998132370c2f18df8891f227c43180e91029056e0ad862b0c5219446e4848f05213c767aa8aea8ee31dc46ea4b95972a1a32782cf051f9e039407189ae9e0b21ac3fb80e910393a862df901c9c873fbc6de81469bb309f46804daf839231826b9c2a908c1358e4c282c1108d346e20284c7024e176c5f7845e991717546cd8460990f1064781901e98233c0c14a4be98dda11345f78ea097bf160409145bb8b7616d42e083e2854b133c152414d829a12a23accd730eb12f6e18e8c8a96cf17247e8467586f219d22c1c5610b05268600d89a0878b0f14643492b896624aa53ac2711f2d27262b08d1a938b15b479449c1895a390a0b1c163200526f62ed8fd4830f15847db414f830e053a1d6c0bd075906ae01a81aa936b158478249ad8ada34ca4d0c00914e9045e08d8116933312bc78e42538ac2094a39dc4f30e7526261868317086525de2508b6692db00d46ec4933926630441b2836317bd24ce7e48bdb06ce2fa248bc84b032a232a33dc67b1ac5229623e802b1bc5206e2588f648ecf15b430f4759997e0a1a3abc5d1069e13a40ee85248cbf197c4c446738b9e24ca32fc65f138214fc4e4465f9b5e2724173853d138a13a44cc865f0e06268232fc9771a5e26b440d865f114a06542b586a10ce626f2381c3eb1c55197e32f84bb0e0626d425e89bd0eae1d9c4e447579f0e2722381c9c91b5e1d5c3ac8703122d197e4e4865f136a))) (q (q (ReplayFast.packedGroup 6 0x16fc2db8e7f05be25dc2fc43b59fa217e21bfc0e901ca2032185c4fd1b150896194884e827712ec30140b3844a02cc09d837f076a0c2c5538443131e14f455484e9039209f42408060876b00042e990330b8a10142638ef117be3d4c38682eb0122103455184ab095e1ba41c28465003a0432185c13b06fe08940598443092e0c2c257833b077e0ed424b80b3061612bc221813b06fe14f411284690c6e141427243bf800212bc2f785d32066160460e871d05de09b482483050bce1e84303832917c10c2e24b813b06fe0894221854f0a7a0c2c0cb8637077e279c559888b13210efe2af88d9132e27b407483be8abf173427483f70abe09f40e48e008abf13a448789611dee09fc6f7430b8276089429e854f092e0c2c1dac8d315662a5c19483b513210c2e1fb854f02760dfc24b844308d218dc2af8ac5153a27b4275832904fe0c2a31bc4811bb5157e28284968a9f04ec2e283c289cb265c46c84e5153914161fb844309d21734282827d0f6a384c19489e28a0b110c807850512c1125e4f2813a877f0aec7b7437f94a20894059813b0ba640cc2e2837f095e0efc20284c717be048c386840d09562f6c37483851f42119400e8ed6877f294c059813b044a295c1bf84af0676157c00084af0bde174c81985c50b02307438e84cd0926125c24a8e7f0aae3ea475c84e71c52168c36c80bd14a611a452788bf0652308c7e7437f844a02cc1bf8a57088602cc09d854f0c6e14f4529846907ee15ac2e28a5b14b213ac5708321144e249c0ff81c71dee1abc35c86c30c921534115836d077d18de52b854f0c6d157e23483f70dba293a206c189028e1034721454f94ae110c11280b301ba294c2348a4f117e25ec272c32901d207246434225816604ec2e2844309621c54272893b154e294473c8ab90676153c54a8aab090207fc6c182fd047a076c4c781d3044a3a5a272c13b016612c438a84430abe39e455c833b0a9e2a1459184810c0e360c27287a103b62acc19481ff1a79139623485c51b061e8417f823d065233a42728d5c964739e449c8945127a2a961fb846916452a16059813b0abe39e42a789e593ca110a2a7c4c70a9d157e09d80b314ae157c73c84b10ba6171431b8405098e048c7bc870d208e1c8415a86ec8c6f293c5298a5b0c6e2a122afc0b3088604ec2588a570e2a2f7c2d6853d149e25ec5298a590c6e0ca413e83f70b9a13a4709413b955a02cc09d84af0abe0dfc059813b0abe037452e844315862ad456488dd13360fdc275827d01d23a9434685fb0ba20bac4f8455f8002297409d856b016612bc6ba85f11e9a16bc819855f098e3de47a9870d06f23a741f8819b00ee0dcc09a8c1302e5157e059813b095e29742b585f115722afc221860f08fe2b0c564899b128e07fc0e58b2d1e6e2caa1bfc4c70e1a2a8a06ec0010ad6160460e837b1cb20dfc2d6855f041238a46e780dc8b5b15ac2c0837b1cb209747ba413b955a02cc52e813b154a16b420285db098e1c341778aa30bda390c25586e9090e04d22d6caa50b5a2972552c13b14ba0cec05985810ac230745ef837f0c1e11fc5528be9154229f44a388dd00ce31525f4c17d010e02ec2d14aa580022f7c60e85610b021e946dd86d907e602f427c89c51bfa3da42a085379f6e13dc6c785368277297405984b1154a10142ed84c70e1a0bac09f813b021a1bb2552c0b314ba2ae42d6c44315860bac55a8ac9154a27c41fb84eb0d2a09fc2e885ac9573000425885810ac230741e185af0b6240cc2fc85571ea6128413a819b1f6a389c0b78fbb0b450dfe00080a7012a02941bf4aa59542406c55a4aa38bb62fa468d4127825e049a513c4af1b0928961568f908a9f101417782eb0e3a174c258813f0a9e3de23d0ca970f42213a2a7c3c7021a153c374846493cb2ac424088551e46360a3d0c2b920c11b765918a5a888702cc5198443095e3092221ca33142a02cc5138a2d144a25cc0e483290a1a1abc35b86bb0d2a406c51484c705d6272c38e870d0aea40b451741978ae60f1a059c001088615ac36e8c531cf20bac01f853d18c202cc5528aa711a22794554819707f62a8c4de8f5307e209d42d185810f422aaa059cc6108861b7462982eb157202ca630cc8b144d2ae673c853d1a4e23544c98ab9039203a42748c609a4f39e469383f91b12065c4cb8d938576135e07484d69a4f39e469388aa9b1322643da88d8816739e455b899511ae02cc26b82c110a9135e26b87709a4f1f144114c8b8dba314c5168a2b0a7a0fe451789730f6a0bac4e54c5394a2314c50a8a55117e1f1441e419789d209fc2e781dd0e2636740cb4c538dba17142218cbf142a295c52a897b124e072c13e883d08ee0fe40738c1118851b76556800114ba110c2b586dd0c1e26f43d68f5307e209d43e9cc530b451b7655e8c8b0dba28cc561894713363f5c0e587d29917110c2b584b70be21b7456189471336072c24381d316551b76556844314ba322c55f8a330dba2af2645c0011856183c4de8f5307e2322a36ec8dd0266266c07486dc9a4b000461582710ad616042d183f107de3d4a645c7a518a7161c2a04b9586da061a55fccbf163641040fd81b10e122a660008cbf163630a40fd85b10b5e15ac2c085830412168c70485f8906b061c2a047d39916407a36ecb951ba90fa66c783e88453) (ReplayFast.packedGroup 6 0x6d4248c03103ad047e06580b300c24014697808b05ae330c2e48dff0ba612444e28a7505da08741f1800b003612fc20d8083022202e405e811e892302cc0658061011614f480285ad069a0b5c6978cc3038608dc18381110922056c13f82c905760a3c32a862d0c4604ac0ca80e31bbe2aba164c9911326203465682c882b725844f4882317ea038c0998171032a056a16bc56d0a7a09c480285d30b92160438e87a505de16741eb901509a60c1c23e83fd1979022e05985c9096a1d9c1e182870166172425a80610786032c73c85d3114a1d9c0e982d707fe15dc045811312861a943d681c70f6a1fac445897313221c4440647eb9566215c07f8b608f6b272c4b0882313de09f40b88e708f5b02cc2e480cb0ba61d9c25a806107860b5c1ff86a51cf2074c0458943114a15dc0898a2d13d621545608ab116461c4607f81ff19511a9676e821a85af02cc3b380cb0ba639e40e985c9096a0f0c45282d719861d9c7c887ad0e221a94460827b0576193432c888b18951a964e589e913ce278c4f78bf51e161a94246471192c226444c9880d0cbe26340e387108f5b24743fe893f121e24f44a2893903921c4607f836f195d0b5e4a089eb156e2b044ca8ab11536230425e87110919018603082f105ad191e45588991116236a16bc0cb01663d9403080b30e8e0b5a2d6c9eb10aa235c4ca812b1561130632186d489231fac46a42d793a2124445f40618166018452b86470b9212b41e14061819602cc16b8a57098216b429e847d142a25ec52c8a4f04fa13a403045ad8b5a191e50a897b149e296c41e827d058203ca2d6c5d30b02158460e871d05f20bdc55542d794ae130405980cb0ba60b5c2bb85ad12f627444458a5a8b5b16b43d642d78166032c7b28a570c8e27445298a5512f60b5c52c47ad8c6a16042b082fb0126095c3d5ccd10b451e9e2c08713971a1c72353c90f1bb22512334c5810ac2304a323cb8d0e19130605980cb0ece295c29e84c1142918ae4b989cb111628c22bbc4cd03120132260c97b14b237e46d7449194a625ec095883c869b0d344e543939326376455d434d945228ac4b98a2f05af0fec3da4269939627b44b084e904fa18aa065ca5d05ce032a098c2751b9d032e13488dd0262251c5198ac314ba02cc0258aa11336032c16b8ac905d60d344f842d784fa019c27581ff0456093c32282d70d8604bc099854d157a0db4780434d809628cc2b08129157a06bc6118ac7156a13a42e784bd07f61c4a134c131128e28cc56180b30b9212d402583c315422b244cd80cb03fe01bc127c4eb0cca199c33e86470d92142c1a683930a9904c65618a5d01661724802876705d6012c4f88a33157a237413f824f158e04cc1778fa30296199433386690cfa1b243538130849f06bc5b741318f5a2af470d8ab50f3a02ac2ed8aa104e215b410f87a70f5613a40988ac91e360dbc2a3854d19b212441278577098209a2098c2710ada16043d285f9026240523f5c8cf11b222ac46d88d30fd60dbc07f81dd19612dbe6ff82710ada2dba611c5810b92176c1fe85f91f523f425b7c5d90b0e1c3461187a505da0fd47f98b6e87d315842c085d909ee0fa40c346f983fe1be2625c8571ba62aca3a3c7670e8d31261f090128e8f172425a8746984704cc38684bb1b99305638681911b4d304e82e8fd082570654238812a859304cc1644c018d5e1b0c74c4bf593ce12f44f44b8d83222e2663582fa9547131c55141818302044a5b7c3e304852db626780a8964707140e3899487233ebc5c0411f8c462a7c1c88b23023e2e345c4838f171d2c8e5f08bf7071e2fc254fca9b13c626344458a9e8c47215440688231116215a1c8cb6916de0e3c5b6417f8bce0c120b9c17302fe0e441c78c4882ff351c1ca8c4a82e731346a783931a9105c616082bf12c1022e2e984b50b923ee40458bf502e5022e7dc8f9d096a022c2e4819b180205c4311817f099624ea311c5d30b921c7449d8cc10b1e164c5918db30c4530062e98bf580660cfc1888bdb85d61d6a5e2c2eb176a24ea596cd5502e12cae17582ca964727047964ae18866306c1fe84848197032c4cd4ac5831a119255cc75b2025293e0e4897a924f16f42e08f0c8197072c4a340b381660b9c065481b86fe30023cec9bd1275032e0658a508b5302ec04340cb8166295c52e85c51cca25ec0658a4f0eb214f445f8a5901d2072475386b70d721a5432b879c81970ca406588bf204e1a4c35a81c90a1616a481440cb8b8a1d64065881b1f0d032e527832914aa3e540568a5b0d262ae435a80cb124d2ae62c0820f1fa21c7240dc56110352aae269809507962a12000c0011a690d4e0008352954f00045fa4a9d8002400a54bc0011ff525b6000896c8133000404c47c980021f22024c001009116160008584952b00047bd4a85800230522f0c0010bc127960008e448ef300043bc499780023e2a4bbc0011b7d24ee0008f52909f000472a47b780023142187c001061d0b8e00082e28f4300046e144f9800213e236ec001193918de00087b689bb000426e418580020612304c0011d71180e0008ec28b4b00042d2455f800238a22a7c0011bf51416000860889cb00045e244ab800239a224bc0011c5d09b6000826c81530004054402180020082221c0011ad910362c0820f07690efe2c08e2d041e)) (q (ReplayFast.packedGroup 6 0x6dc0dd89c89043030c1f947d5965a26d469c429b8faa0a6c4104b35864e38c253ecea515f51e0e2748b348f032b9c579834f15590df61be8a7c8e8b16045f9472f97922c42234cb0308d22bca2c8c55d0aae164476646e98fc61cbc3c187450f721e043eb413f8dd204fa608d0170c693026535832914ed301e2db89c888ef11dc5784c03897e0c442804bf78ab2156c27e83828f9306240a540cd80421f24066845e97eb00a40178d3097e739cc2fc4bef98e631c2029c31100a52f8e24a85f896af3c445ab49b5806626d2551c4ad154519a62c085db17be19a25eac5810cd319a42fc4b5796ae0e4a5e2c84d032a2332550cac915420dbc55e48f19d3a35f42ab41e9814e07a21e7ce9d178a007c1e7485591e20d3c47f422590a2089442a4bcb89f6405c0264bc9949207fc4ac49b5965a02140488de487030504258840b070212a218fc5c1063d0f3e27e89b485371efc14d8a9a85d30ba4120437d86fa2bc4191832715b90df61928327159d05362a884ad178605341be83ce978b0d6439c8e9d014e18aa4dac561136a155a5e1c01d095a0e040a6439f8bb6163c1cf4bb9847e091c2b383e2976f190c23047d58faa1efa5d8c1b11c91296e1f880b9077105660ac8a5a975f14642a04b7b96f6117a561cac30f7d217641281dd10b90d9e1b38bb28fe71014429476f83ba1fca024c76f009200823b2c76516b12eae6048c07191d2d9e27b8b66974b2d2c0f58b4c971b019c1b78be296f702946f84b6f803a0d025b6c5690a352dae25a84b706752da61c38d770c192cc610e824296473efc2a04a5988561c023e8c56909ea146a14dc29b0fa22da23eac7d514b204743e8c7d116d52b2e01c833e94af295c7b84ac3953607bc1b0cbc3178e0d845e0439597c22d0c1ca8bf695832eb41b18baa86cf2ec41b38baa9577311c7b985408f7b2ecc3de8ba2956f018419d8932945724cc030454585da2a120acc15903de28aa0acc5451a5a05646a24ab397620d945d64aaf97aa2ecc0f78bc89557071c5cd4aa78126028c0cf43c5988a32dc6a98c4f1a9a35441e28d4a953f2e745d0836117352a6e54d8bb0847708ec7794a9b97560d845d645459c662f2c2a28bb694b72e945d74a59a07e2da252bc47b08de21d22b7c56f16410c7e2df831e8fbf3ab4768871c8d8b1aec346460581ca0c9c30286f288733c8415b436986460da21c5c323069e0da2146c9e50f4217f2000c439183e0ccc259856f19fe1f7c0188001051a020404a80bd071636a22a3c6b10d8a1bc46ab85468993335426444178b4e105a52ac05900aa0912529c4af0ff913262ed84c8949f15b402c8ff894630c948254a2f8ae2343a516ce6d0abe3f0c0544a2b97a22f642a28bb893cf13b44f34a298d82149250ac36f16f527ce1998e8a93df0ffc6c8804c933315bc197899893db072460b49eb890e32f24f4cd8d001d230e3aa88c31081279e1a7852493c703bc07689e493a309540f382631e61272e0e481c71219049e2578126903713445b6471186fe206c44c41398222044c06b8138862f0c5c2164535854a14d2277c4ef0e2104c62b5813093430b9c5e249959e522e7a0d4c3dd03510c762de831c857b0af4601492b89623a22152c5db054919d62578674924f00744d048a585b240da2a8c40112550c6e2ea88a483530c6c0d4431d863a1542014c5670051216e2dc89268c6f0c9c19289f310b603fc565462381720c1207dc623070a029407d863693270c9c192885a8c070bd417986029323133c49d498d84fe3f124b9ce410b85037e2de85bf031a037a4b0c4d11cad050e0a18191094d1e662b6879914e925160718f54928726f43ce8091033613e2264c4c9098e18d209fc4c9080a04fc6134941803a101c65e493f8322063422e493d86da2c6237cc27f0df124e63cc8240923b03a4598490f875a091a46dc0e91bc1236605c824291af15cc59048d5817a090a469c0bd0025233e1b781ff00ce310245fc0f5165d22ae0518c6a87930d7c1e485f890af02ec80048239ee618f42c783828ddb131c25686ec8ffb131c5f947eb8b8e13c44d247b58bc63d2a3d6ccf1001d1e6600982428e2313cc43146a787e20fbc05441d5803e00340ea46a59dca3b64120464787fa119231bc04d07ba188a264c405099118ae7ba855a8c470ffc256814d019e12a22d6ceed17de2c62248c5c90b850e4e2e483ff0b850d3617b80a8859305e431b4269848212441214179998e10ba0adc1910151047e0848aa681970fdc0748c11082902ce3d085c28093101c024408b80fe12dc0b7406180c20bac03082e70166032c69780b3019601842e9808b02b600fc819857704da0ffc388811f03a617240bc853d0c463ddc0b88ee882f3174c2bb84ad07fe172429e85e71c863e9a0adc711023e032c2e9806103a600fc04580b30b92056c6f1853d07fa00ac3ce82b91eee1a9425980910c46052c54f8269059218ac1c986470d4e04cc5918067199a332c3cc81dd02f10b265168941156e235c4ca806702661e62134c0b3019614f423e826913d5056e388808b019616b429e834d02b6188c32387ad0591056e0ad88aa8f5b222c0958ab28e23047c06580b30ba617242c085610e3a0b5c094866885af1584590411f80c200fc06585d3016617242b6827105ae047c1fe879d01260f8c53a859d8486) (ReplayFast.packedGroup 6 0x3b442fc4cd594ae12140d08bc519c9334e7e98804908316844204c7187aa0d747688c70999f240c5248b07180e1cbc0998cd297032e0442f438b87d60e2a642c54f048d20fe41f851a9083210454f4c738bc61e84687802098a315c427a81cd0a352f7662d873c91b3236449c4bc3895e065a5cbc5e31aa102ce2ee85c70a1e02ca5c9c5c5197d021e04388048baf2b1c5818af3199e2b7a043c85f01ea3c1404390350fed12762e385dd0b02327c2fc849f05f20bc47d483dd093a134a056c0ad0bad2e0616089a293cb0ffc2e480a10e59186623a8618815b0bac05649e38a1e278a056c0ad0a7e358a4bdc3ff095a158c2788393178641543d048c3970207b45c1484183da2a6a41fc03b13c9107620e81e2907b1a9c3c6441d9ca6392a197c32f066e1e82059c339083a0cc405947e9967e14323e2c74f03fe1d56357866100dd057e6dc815e8ea724240748af48e072bcc07489068c0b25340748892815b02b42ebc2eb1db503de4cd82c110b102b6056808d000e025c02a801500ae20fc07b82eb034a31443bf87e88477260c1608844815b20fc11d856d05d602b44bd82eb0572175c29e823b107e17a42b680ad118613a44bf84670eaa1c0c4be86050cbe1f1417889708c0b18143a987e907f23e1c4c147c58b8a38fc73c89830f8a225a3aac2eb047620fc2b6880b015b0ae42eb853d0bd2119c160883d1082212419385090d6e1a5420c80ad0eaa3e1c422488d911a1dda41fc5c50a060ae40308de305d614f441f898118e6230a41fc2b90a7a378c28180610b8a0b0441f491380f20312461c8490582261a425c1c90cbd210e0e481c7122508ee5c982eb0bae171428182b903a617a4233853d108612045ee8b9705ee0be44de80a904760b044bf8987064e3a9c76486b707d61a544be8419186a02b407283f513061fa466a812300ee3eb42cc8b368477202c4208d43064e1adc59f8695118602b44228f7917be048c1b6823b1095210e15c853d0b8a378c281806110860b044c0898718e719ec606897c9087140c030883f9086212433d8c0d107d2f765ee890c974f11ec23a88408fd31fa41608896972f25ec160883c97270bac4e5411d823a2e02113cb2f18e6089c64241f183e22e4a08ec11d16c12e4e5cb8b9283e307c40f68ba69aaf071c0e487f89313316c4c44d55826626fa6a9c1331c1d35461428f46984330846d9810e9a9f316c2a843898d560e226a5c243048e06c46634d37896a03bc69b8fb89a931ac47534521864e148233dc3250cf63d2231fc63f067e10c2662c3f708d61d4a290c34f0b9a3694662869309761b0429085f8959b13f443149938a062b3419489929a8f3b741744d4586ee18aa6a1c7fb1dee2122290c5750a4134f60ff824f1f8d34e617c86a68e170c9c1928a5e8987160460985f903221a9a09ec13d05bd06662b284b70da6130a067c5650c3e033c0cc819b0aca36b438540cf85ce008c2b28dad019d1c2e2c2893a8b27132c2c9870a819f0b9c17780cf00ee16144d040cf896e033c0574cbb8f9e25b2261c37b1975033e0b780cf1ae2130c6f247cf803e1f3a696c2ef05da24ec54285b70b0516162b285851fd118462c0896107862f2417d40dd983a160406e861107d9321e1bd80c70c2316f4308423b8aea08ea020c5bd0081311e6438d328a6f158462381b70a6d2aa6192852e93270c94554422593260892015c53d0055328e2818d2c97870ffc5e149ef895a27ba4f6c2bb13d90f7e2e48ca2835316f40d4431d87be0c723ccc2710f311bb62ed86ec849f072c1274c158ac23052247c2d91ced05460a8848e99170b2c4a14bf583fe3b7a5aec6590ce500a60148c8b17ea00240068e8b16ba16fc58b8e7a96bb031c5ae838289bb1dcc6ca80b909b934d61918d429a63167c30f4d2d864a01820ddc1bb0ab1349e3ad86aa9a37015c02d84a688cb1bec20284649a1f042480e4c87805e321a551caa3098e361a67fc5eb19561fac1464ce987ee3d7a232c2b308c933662e180418082155a666c6171739278e2de89e31f71332e2de8ea08f6b0ff419887b5051b0ce4198828c86ab3a4408140fb81f63a2a024c049004217041aa8464998f0b843844cc385da0862658c2ed1c8d32be0ff806e995b0b2c1824ca98bb62fca64fc5811ee532762768e5e991f15c412340fb98b603ea4b9c40912e5322e01480331a6125ce2ed897298c3158c2c0812918c1321e174900101260872638c3cb0b4531ae1ce8597093d318624f856318aa168c1e5873298ab165c6bd849e98a73cec7974c5180aa02347354c4f95fe2c1c588848d15b931362cb89329897394c0dc47d98a5617f2294c5290fb1312628885fc838307042e14c45895e11623d9c5870e1a31243d941c18382110a613c4b90e010d3617c834c9847234c7bf4be38b022f8c73f4bad8122327a22fc87b06de217a06acd6f01aa117a30bc617175914de2c085d90a6d307e2578e38980f2b74583836f162130066008ef2881b083c603840c968306d45a0413f8bb63de4263813e945b15b45164c138ac23b9a5f9cedd0e112f262b6809304d6097449c8243075e168a472c5d90ace16344728fb6965b159c7db904507ba0bbc26948e597c617c2471cb2d11c60fec4724b2d87f20fdc47749f393e628242e68a1093e7173c2e88b02800327cc00049b583ca))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac25785f10e02293c0a184a306ea081c11a810286eb2c6c2da8a4f0ad6090c03c84e50b460fbc301420b894615ac25784a106ea1b4c2f885b51636064416f860900f20fc410546d389460dd4250805b0ad60a240c882df0c12157c03c8247095e1c0418344a3895e346c3c684af0ad61b4c251478d990e003a105c56b0486091c3c6820b152925d682882de82733e4c6cc8138917f3c1445f490b815a3cd2400c0ad0582242a3fcc0e501c625920b8c0ad02e11bde05688008de702b440e82bb1061046608c8b548d6315d460041f38bce2e82067c6f70ff207cc2ee82f70986197c40e880d0a7e205c61284b3095e204406788148a8f165c291c2f70ad634e42d141f3903a201c37b856b0a7a20642e787f9101a07cc29f8e81102e07742748ba9058a256c2ba85970b02148c32f86bd0d62151c37984b31021256e2b585a302620fbc49d47f983e61fe4403881d0a7a206474081dd17520bf416247f985d6202a0f9c80b015a201c40e853d0a7e206440b895b04ce09c43fc8d571dee077435c863b03e5256e40e853f102e14f440c84e9015a201c2e781dd12b604c42ba85230d7a1ac477b87f91d6a01e45d88cf892b714f40568e81057214fc0f881d31cf236843b949078a7e1c62442c8f7069e23720ecc01700b2001c02d81d90ace1572260c9750981200664d880a8fc33d745ec479399ca40ba395c27d1c1a1c0e5fa864c8bc313ec7cf8db881b3115c06c45d79002071440b457b83ce1764395435f86be1d6c702450b8bc21caa26cc9911cad047e00a801b023d1306231845a88d315042d082d4889f143c74844478b42369a20cc487096a2b82069c0f501e2034c21642d58a32369a127c44f088e13020ccce730e39057e6b6860882071a9c1de40d183320a1a067c3f91949032e2df82d91391027e548809f05ce292a04fc0cb013e1504483857105d628444e380cf15e604a45858133049e383a067c2eb1422032c04f8541138e0aec2b885c70be2241c13f80e91f1e194c32686870cc2033c58584af15be3dbc16a8b03025e131c58c8ac706da0c8c3c940cf8196241c1758d931421032e4e3809f0a8215c41758a110c3e28bc5798b0b1c9a221204fc09f0196012c56f40cb938e0bac50880cf120e256c033888501c60af40ca815e813f271c57980cf120e256c1758a1104f6027c58184690195027e067870315e6027c0688b1312b60bac50887e10f3a2b1c09884750aea0b9c15d88c11496195426c871a81a3256c067870315e6241c56f8067158e0fac23a832313be106204fc09f161e171c0678703120e256c2b184f10a162b7c8298067165e040c06880d310a5142e3f0838c813f033c38182eb142209ec3f08c99013e0a5456f86530d6a3bcc589838d8f3a1604098409f871a2bcc381809f052a2cfc32a850b082f1a5420b424f910a199432882bc8197071406540cf819e175c58740cf85d628441278af312b615ec58989c704f6033c04f8fcb14c1175e1278af30af62c4c0678adf0b8e15a43ba8b0b1a262b1a2bdc24f12b6271c06782eb14220b9c0e288c10ca6195435a86950af62c3c2e386690bad093e2e484b50786256c0678adf138e12d4589828714960bac508827b03fe0b4c1278701161d033e4c782eb0fc2033a4c7c4b712b62c4c1438a4b03fe1dac5878c9908b2076c468c1d3164d069e05c81a6913302b45c7882890a3116c22e84091c6d1c460238c4c86ff1c4444c837f131d1c4638888d101c621426f0c32700c122ce45980e914011fa607487e8887710ec3de4bef934607144a44b8f85760afc4094b8b857626da0adc3d702b5089e1138bee8403002c100436597162e3c1b28b9095672acc5d946058c0a24626efc09502620e0a621c1c91885374e6218fb303922462621cfb312b11f0610582868dc71f0470842e385c60504713431b896a0c6a347c27b03ba1b8c46042918c9e1a3c1484ab581c606547aa4ab19ba62ac429f8ab485230a442d58c428e3707fc38d8e109ba7140c0304dcf8a7601825d0cba317420d945ce4dcd815a0b3c3df4dc3839e07340104dbf815a326a6dccd99094936be05c80129b5b14e474e49cb939626140e289309afb062c6be4da783e23ba2277c5d309dd1f5601c80331a650d2e25a8e8f0696306c20187d4997721940304c118ece074a495ce3d1975086614382188af73a9c04f850c84072c2c0ee8a0c811f06c46088561040636ac04785110e02160417385570962379c1e983830796304a047c1b11b563aa41018c110a4e023c0068035006224ac0b5857b07a620d22bdc5610b0215ec2d14d9d8796160a6c5c70103a5350e22a86d498230a1c79b40c79cf616fc0634b5f82821dd42da82de95732ae41ab462f839609f4275812f1e823f1c3178664969320140ff883a876300c446983b10ee9187625f861c89df0634608444189de110244fc53f00c1185e72981b48877350c44f81eb0c2e10ec5b1489f973a10ec5b041179e4e227c08b812516bd227e44f8b489a87350c21d8b649b133ec43de4d87841209126c2c1111b32002400e863e9afb404438e4bc19a860d8c5e04d7b8bf235d65d68cd08edf1dbc3f34b6f80122dba6b6c09301220bea6b1c53f059935760498e749aa324cc2f28ffe8887110c2184bc786ca2f1a6a1c6171a05343e4c4835a8087010c5e74ce59d5a) (q (ReplayFast.packedGroup 6 0xd2c0ee8967115e11ec0ca812d17221884181864f0ec21ef21a5cab108f62eca196c47b16b50c6e5538116825b0654096414f9562053c4d98ddb140e0c6c568414f9b060ae40428ddb140e2ac40a785c50966343c59f84b3136623cc43880e305720c841998afd163a065c4a7414f936621c447982bd0caa18040718ab115ca11e478a40859bb6021429e814f1366281c73c8ad115620c6e29f881515f9053e0428e790a7a0d2c2ea86371b060bf429e831b127e0b9c0a7431b8baa14f41a584611efa117420283db05ce14f41a588631b0614fc30a81d31bb63a0417e82ff06363cb46eb85ef0bee1ef46c48557065a20cc43e88830f8a200a30acd8305fa0bfc29f831b0baa14f41a583950e2a0b9c0a78f7d08ba2d940b48ebd13890f6e20283db1f061172058c0b10f79059623c8df4810b147473c80850baa0d2c31b81650a3a0d2c30a889e927f17141e1853f0baa376c49f810d0812035c6de41659b060b9c4fa816505fa053e6ed8d830bde175449f8df1021a102422d82ff1616053a0b2c9f51b060b9c29f831b0676175422e8f7d16860bfc5b28ebd02c92d962f78743161717dc7f985a282cb14746ed81651d0217dc6668d890f7a216c585851f15812d0e17e8d8293eb14741a585d50c6f3c7c02385f8872b011c05a87a48697175429f8ddb0b8a101c4a087cf0632190c3ad834b0bde0e5414382d914e90e5674e85c51fe10d2e2e283c30e2a0a1a042c51d0c6e0d2c31b800d1bb6147400f81e500322ac473c835d1da22e7c1ea809512ee1e941b38607010a07741ca89f48697360c6ed8e79156217145a183c30e021c5459f833b0696179414387ba9687376c00f81e5096a181c77c8a05926614fc2d087cf0f7918de28e8e7915620d6c30a84b10a7e360c28e8e7915620d6c30a84b50c0e376c2e28b6b126617946ae8f91083a2b040ee8be116e218dc50246158b8a0f0c3808715167e0cec30a834a967f08f44994b3d9b060bfc17e87bd060e3af46f6811696530c1c75e4b279bb63a0258dc3d506cd2c560ee82bb17512c4e6af8d610a3e34aa560cac117652c3e5fe8b0b97ca0d8c5f641e986b60d7400f81e88db7039c36d443f886e0d6c5b88bfb087e2faa55dc6b50a1126264c48356928b217c4d18ad9128a28da2bfc5410afe2aea0b1c56d04e21dcc6a58b2102c52c0e42780a904ae168a3cfc0c1022d02c6579879f023602c2579cba5169d2b865b181ef16c905de15f81dd0bce2ea2034c3fd204100b65f08b5b16e22d0c016817700d10a961528c7695bf07ac5cd4acd8b32095c0cc47ab8ada024c72d826b0b161eaa563c56d03a525d60a08974952b02b450444d9812a026c2c784d8907709ec5b94839802e001c0e8438599820e1241bc9bd069920ce41d8833106e14f441c4837952a20dc06781c91d4e1ae432b89ed05d6207a54ac53f10752a4627489ed0392319a525c5e71a1918762e28ba10c3a3542508c0e9082f072414b8d07082e195242dc061100f14fc42c444f83923d6a01bc03718b603c4227861488d711ac29045b38b66216a3d6c8070f59047e004811e871b30741c649fd8ace361a2efc4f7159916c62db85b0829b0ffc0a6418f8182334206cc18f01b101262ef804888cb178c23249e988f634d23d9c5d90f65277e2038bb68b6316c4665414d803a05321e7c561079d271e2cb8d7a935714fc07b42c38586378a4c8c2371ad629d24c7c4250675257e4de858112c22f242af84c29297171c278858119b124f617c855e90470bb476646678b8e160464f8701093e1f0c1d18c131d9e32aa2a5c1ff098e048c2ba82ef1e72152433384e70d921fcc2a58fef127916462788563001a0ce41db882319563b342c880a7070520760e5872a9033176c2e48c0b102f1d6c18544198832068240ac32503922c544f64813839235221b4c36911b910e616784389023326c15f895e891b26fc4db848d1345203e175803e901b13b4405c54310f6117c1fd8d690d463b4c42682eb1061202614b8295015a09ec4184807820627a23ddc25b0c29034e62f80d28d030bfc6c1434b850e0d2a069c5c90d02119c21a842d01a616f42b487268a1b221c0a1845f16923102067c50d019e205a286c53f103907f63dd8f48819f202c28180cf101e0b9c40b881d03fa070c103880d064a271429e805d10320d261f5839b06923d220fec81d102e14340fe88108a1b205c40683250a1a1abc35d8659103a20241758807102a1d5c4098de3057219ca0fec1fd102b14f440c41fd89d207f4357881505ce202240ac2eb0d7613a440385cf04fe17ec1fb83f910262054091857520591236246865e9217165c38e4729815a1ca432f4885802e001c61481d088bf117c443483d8a320c7c6e1478d89da342451147298576284a379c0111b191b4e4fe89ab1182252a2ebc8b312dd16d65198ac9128e266c2bcc4ed1a11128e5f78d14894313cc28d43d192161bca1bac3d10a3e15e21b4c8ed11ee2384442836886a72374519899b1c162af20a1c85f1f4a1fda039c093012201cc41e4103820612bc6c581428417171c3944143895e1c040a14155970e2de459e8bcf02aa2212103cd570bad050e257856b020630942f882e705e23b6c1638dd31651040e2b584af0946082c0a187010be2293c58d8103048e090403c820706a61a9c2d141038416) (ReplayFast.packedGroup 6 0xb4c0fc8f7f03a614644998806824b360c0868003086e12b45d685d31bb63e7c5a182e70dfa0572086c5c5033a000c21b810d07fe22ac2008ddb024a0cac0f08197040210d2092c10d0802100c0d387150249069e001843703be376c7cf843a832f000c21b8ddb1f3e04040ef843b1d0214ec17684bf03c104960e98e250a3210d2086c42f085a04042e285d3006d040609280030202033c0cb876b03a612dc6ed843702721a040868390832f000c6c18101019e11c409284371bb6065c7c980f504021afc78181a706062a9c0f087bc834f11c41c8803d123e065465341978006360c08080cf086e289408d41259b0604040018437032e12dc2598a2501ea033c08dc681022d043648f847300c104060808e79021a012c00184371bb6181c293853d023631f4034886706fe0d3c0ee8d1903d233d208dc1c50fca2d6a080c53f0236000c21b8bc30b8a012c6c185e50c2e1f3c60781d7006204043e78c0f1c7a3f8c0308c4d12b5046e2b98a55178639e4086804b000610dc6ed85c502363e7c2e98bad024a09c40aec00308763fdc49d4125989630ba08dc11b0a7604920a7c1b704aa0902092c003086e360c6ed8f910fbe3a0417e843a8237000c21b8d831bb6171408d85d31f220b9c596871d05fa3a042c7835f0875046e6c182b91bb61c7417e818b15e61c640348e1503923f02086c04b1cf203d2080cd8f1af20ee207ec53d03c9034e258857d098a0b8a05ac51f1ab102c61fe8cbd02021182001c53d0005021619d8341006633e2002c117060602c2001c0851bb6034c00180e1164e001407e81051d0a219c1bf806903ba0d9c05a8ac0820b146401c901903a503f600280e1006203f428c87cf049903f600284d5164e03846ed8e8510ce0dfc03481dd06ce02f400983af078d01a67f687f9115a039c44a4005800a09c408280e10baa376c03480fd1d623a145ba8091021a040606b815c81fb01a459381050f7a376c433837f01fa3fb423c87f9115903f607e85d51b061ef415c85c503ba173c0d38b85024a37b4067829d0812035c32d865d0b86204c36084e70e3214942878347158101a66c185d501c204044338ddb164e02c40678feb0b9e09ec0ee82b9053e196c4098906800b360c0828b2701c2376c00287bd04361f9408d80b100d1046e15c814f02362e1210dce850f8e05ea08dc86702361f920a7c3a7001238da08dc4fb01fa049406781c516ee054c3f385cf0d1d00166c1805d01c2376c2e28267060602ec2d48081000a1f1c433837f02360d2c0d68932823703843e387e5022e110410387830e3104166c182fd138a2c9c07085d51bb6041408080b10fca01a606780690ca623047f541058b8a376c6c185d5164e041417380e1029e37b400d801d0812057410a821b0fca0dfc05387bd06b2170c66684f106c61c641288aaa820b17546c18ddb020a13ec08d814f1bda03842ea815d166e1f920aec409003a00241968e84829f170406b875b063632f208dd05705bd041607085d51b060ae408087e51872222408d80cf029e20cc0ae8279020a30c20aec5d50b8a0b9416f89df10c6170c2028d6e829f3c64082c65300d31ad4034410187fa2dfc742406990ce3bdc48340039bb63a0406985d5010a376c2e2814f02ba000c08084d500d232f423080d7020901a62ea85c50b8210241fe83db1b060f1c6f68ddb0baa01a422e8ff30eca216c71a81168203000c6ed85d500d22bcc05d82710a7e16840028a2a8007360c17e8ddb0baa01a42e28af300061424080845d08b617041ca41018baa376c03486010c2a399c65e81010896124230ac5d50a22376c4a085c5185225cc6e1460189aa376c0e983070486040476a84908a1317546ed8d7f10a1135628b8ac68923045c3bf876e872b17142ea8ddb1b0604142048dec820b041465e400380d22bcc0488003021a102406b8105820a0c1a001c09115e62cbc23085c1080a0ff46b783db0006216c1ca876e80071e7c5a98b5516b6000c5ac43db8a323b121cac76501821dfa0aec0d30baa02146ed815d18b603d41ac8f1f07fa2dea0aec15d1b060f6c248801d072912466f68d8287b737b473382fd15e50d2e004800d06373bd4086415d9b06057417f8116816b02d429f87ce82bb360c6ed8085029e1dbc06989950baa0ae42e282e71d3a057402e9023016a2eac1dc885c82bb033c4198e110caa18b48118f1f1faa0574099887903ba20aa0a7c0d30baa02146ed814f169a01a603480f4829f053c05a83591e3e029418d80f51be23e6218dcc8118fe1354641414f98b62d32069cddb1562053c18d882903ba3a040698b9f1635034e6ed831b1052053c0ee8e8115622b046c182b90636033c0428ddb10520d2c5ff86530d6a053c0ee83210a1221bc7408d8307b62d3407a842b01a50f6e2e28c8101ea1794199803686970c6c04287ed019e0384074886106960d6c5cf873c8697360c042831b029e376c41481dd07b60bfc1a543db9bb62ac47408ab286972ac43f680e1019e03a44308ddb06961d8c1d68ac1185a35740f3434b8fda038406780e910c2062474781491ade002400e853f0c7d0cb6248850f0c7d0c6e0a780851bb60cb41a581dd01c2376c1ed81e503ce006c088831a87b72ecc092811b170606045b1434b92ce038c457432d9562053c0428d830572376c196820103ca))) (q (q (ReplayFast.packedGroup 6 0xa142b3801d0c3e03c2024c01500920a9c6f14049803a00d407780ad005e2714066401d8ace04a400e8567002a16fc1fe8049066a118c2ab800d008d007600a80490b7e0edc1fe8335001a159c0d581470076007411788350b060e0a00ec567002a16fc024800d07fa0cd40a381ab050204dc056801d00e200cc04c814d0aae0f6405682a70f7d05360568f8307a6138415487be807715645a2855c803b012400a8137028e06ac2b389fd048e007401d80070502178c05683fd084a02641a1846102160aa424b8864828f159c09441378ace187a024c5670c3e0122064c2850502032475f8de48093005414182850ace04dc52a802100920c340d585bf061e155c14080ad029a069c0d08099178a051a0d5c5e307fa11f46b98de2834f00541418285026e01241878cff058620d20a3c567028e166c48741478b9236d421283648093005414182850ace04dc52a80210aa233fc2df83fd0b923a2c2218fb908fa051c15980490a8105d64a288e0828f0a0417482850506295401085bf089235043d885e3164504de00a85bf026e17ac0ec4137802a04dc020814682bb1efc3d1885a828f0a0c0eb4137802a0a0c142828d03ad00762e48682802b005423e801c802b00542fe84fd09e213fc2b38e85026e04240858fe714aa00840198247073e157a09bc5df0bf900765b38f570bf900562fe8b67002a11f47ab4015803a178c2fe801509e2159c05683fd0b9224ac52a904d01de03346f186770bbd04960678195112d03360d082cf01872f145c3401d802a178c2fe84f10039026655e885b133628cc55a88dc803b159c1fe85c912562954826802f1389005617585fd09e20424142801d0012005400d83fd0b92178c04c847d1efa18fc77080cc8133002400a801d02120ff42e485e301860b3c04c8b970a56142a07ccf0518d1030e08482850036178c21c40c1898e16b47b1404381f226f42ee81a7008204dc63180430167131c7b182f10b59010e4de80f9008204dc6318125106e14e417c82f70bba171c05980c3017a03040a3815d0a1e26941788043051a309c24c8f5103c6189c1538da682bb00e46f38e67051a0cf20a3c519191d02ce02080f9024a14e417c82f7137a14640a3878f145a12e405987b4828f0bac0a385690b4603e402081370a7e14e404f8575015a0bc44c58a930f1a24da0a3c0f9024a01044de8137106e0be42e385a50176143c4d2828d184e35c48184137937a2f7c3998e9e808314fc0d382f70a72013c02082eb02b9013e0f18ed90fa10106178804080873cb47bc81468083049407c81a70082010c41b80c30bba013c0848ded0b2e171c2fc84570b8602ae2888da6809f049407c81a70082177402182eb026e0ada021cc9f106e030405e80c30ad217742e385c10b7e0a1428d853f0b2e048c79682a7056a3c6c18f883d12da05ac3d1850c808320dc06080c3015614e42b482f70bba171c0568ee50356150c27882f10fd62f7c4a5858100823cb415382b5175202b45df804304962de40ba8bcf17b2013c1ba41ab8dde31441788708834f049441b85390ad226f42ee85c7132a0d646d6801f001a13cc321851b03a2069c2cb81010aae22920d3c1250a7226f41ac801f001a15a44ca84f30a3607443c785dd0b8e190c14082f90abe0bdc00e80f91b5a20dc05685a31826097c7bf854f00ea051c77784b9034e0a9c26d41a786b23abc5ee40f9824a20dc29c856905f20bdc4de86a701f226541ac8e9d003e003427983b90a3601e40e840f985d60bdc09282f90d4e03e42e3853f0ebe05766e68a5c81f31dac07c82f10ccd03e609282f705f21a9c2b489bd02ba14fc09282f905e226f42e380ad06420cdc19985190a1e0cbc4d286fb01f205240b381a7035609b42d2877f119906ae0ed8f05044d069e4928893123225346648fbc833b0aac43241978b6a027a0b3c55f191d057680483b902ba157c008415d8ad20bdc2ee85c720120ee43558011050216ec12141258a7e0bac3ca410d80b601540b987bf0f2d04062d088d481fb136449d402d8e32071c3f2400582ce0c12001c53d0a7e004c080833b0026040400184371bb603f408686071aba0f540f38005024a074c38a8b3d03a6087c00983071d7a040400184370c0e10fc0c78ff3005a2e42092cddb000610dc08080fd021a0f546ae81e70b4210ea002c003086e360c00986070fb61f3c502800510b504366dd811281fb360c2f28003086e018467289328027360c17f853d002612d42e283c3021a004c07e873f183603bc36f89771bb63a043a587c1021a004c07e873f183603bc36f89771bb63a043a5861f080216e40018437096a04e40ed8233079210ea07ec01301fa145430f40fd9bb6049408084bf01f9049629e810d0026376c0018437096a04e45cf8d310875043608680130a2e187a086cc110027043408080130072114208dcb170365004e29f8ddb000610dc08680130da2361408d401397ba004c42d87110e3900f61038195007904360098003086e360c6ed85c50ba61c741738f9105fa062c21d8ff70a5a0d7a009c101000610dc6ed85c5021a12b44558013024a3a04299857b1b9e10846ba8932802704342568d83000610dc5d688ab05fa360c0808013038617146bf8003086e376c7cf82b905ce22140ad893b03560f8408b80cf106609f4706864d0cc2) (ReplayFast.packedGroup 6 0x202432986550d921a542a685a7199210520ddc1d30367033c419815f110e14e404f84ed0a9a06ae36681a78cd601ba0cfc15f110e08ac32286c30a9a13b40b84163925a0c9442c415f819e057c440816310be21341758831102a21620afc15f02e314e404f415f8a3a1584426858105d6057c4184163819e05c40b181c91101058e0b881c30ac2213406784f1195614e473e885b11e231ac24381c504a6201413886a502c505c6426817103030b9c419417182e220141e880cf1c1a194c35a8181095e0dec0c3809f1dee1c044404181909a033c1c682eb182a26d441882cb162a027a0b8cd251099057e06782cb162a3b940dd81e481f303d40d08bc501f103ae4028b491d1a03aa0a3c65f1346229c4df8979119e246209bcbd71a9903b607686dd20760082007c495001d047600887ac823312f46b483fb0b9a0d3c237837081fb2a6420640d78b0226f45ef896117ee10340af40d591da3c744d740c785de09c42b6854480d305c4160806907a20ae46c18467057e02b406a8481096a031c06b89630a7e25a4715832509d63b2432f90071001035e0348e7907a10356160806907a20ae46c18467057e02b423e896501aa258c3b58969018e2cd206ac9e90cf22f9c29f8968818f0fac73c896280d30afc16083d10572360c0568895018e03543d18f9108fa01a462c40d582e202b415f83d10572035c6c180c71b2a035423e8069154e14f40f380fd169a09c40f78b4e81ab0afc16083d101ae02b40c0896701aa14f41388e8112d60d74570834f023103f606380ad057e0f4415c8d831b2a035423e8069169a07b42938b4a81ab0afc16083d1015a259c29e853f12d6247c0e9834f06ba2e72063c3d10572360c056820101ea10a421380c71bc603545538d9502e21afc0f08989108207c206bc0ad1021035607a80d507a1031e06380d5884e1c52063c47d015a3e4c10086bf023a02b416082bf112a247c0ca853b03ca230a01dc0cf1c2220ca00fc01f026e051a00fc147002a00a42e486110027172400a81470052205c009856709b20b5c09483831f6e007c2c88540803f172400a81470052205c26c856702520b5c1c18e7f028e17242b385f1007603f416b8129003e136401485db002a0ff41c180211f6e031c1fe85c90bee154c06b8818818f09bc049849f03ae2ee405e8c128077001c01d4029828e0b5c0a385670c3e051c6908015005210345e586ec805317242ed83fd028e00a40da80c7095a3e3416487fc818f051c10785670bb60e7c5fb82f50bee035426080c682f31674120416397422acc0f587bd178e3332009c47d1b06004c00a82c4828f0054077847d00263252077c76701dd047e165808a81df005416580ef11ae176c1fe85c905ce2fcc045c56d011504362b689bd0abe091a085cd5512f103be00a8bc503420b3476d8b86811709c446c877280d7388412340498ef62c543ae40339db60b1c04f817313462c544fb401f803e00ca01dc0170bd60122019c56709fe083401d402f8bde0ba42f78d33043a024c5ba401d82e629aa00ac08b021600bc00e801507fa17f40868033007200d403580311d0a17bc07782cf1ec21134386403387fa172401985e30492042a086c01d0fb1042e2b68a550216091412080bb106d042e00a85e307fa1724084c2f117e5022e019802f0a8101c62f185c9180617f2019c01d0bfa01c401984f5005e00541678cc714e901c600e8c48806700bc00a80ad0f1e12d40198163019900ce00e85fd09ea0ff4105802f09e6172405685e3203a04243c784b3006631cc6e1828d096a042c2b8883f00e2067c0a340338ae2001c046809b14aa1cec1f98513021900be0198571005e11f400e83fd0bfa082c2898a550f6900ce38a802f08fa007400a85e307fa17242f784b3096a378c2fe8311006614045a0800b1a8d00ce2988529023e37b2017c47d003a00541fe8eb71d0a378c2fe8bdd005e337433b8528805f082c33b8862803b010c00e8033005e0a141418281002a0ff423e81790e823a1200ec0330ece0072019c02f050a0a0c1408015011600ca00ec283002a0ff400e81d71c7a01ac2f780c985060a0441b870904e609a200ec281002a00bc14183fd003a10cc2b68c46803b02b41408015003a0a0c2f78d33019208c405d81470f320b3a0a3cb870ee62f12064c5ef05060a0400a85e307fa172413483e304be3cc2045c4b30ae63d3c0d383cd004203c418a8e82806700bc00e828505060a042df801507fa12cc2b98f4f034e0f3401080f11a82022c1bc80c8805f17242b682390ada04a40178283050a00cc02a8021061a00741fe80c9028e12d40b641478ada00bc141828500660154010830d051a0ff42e483ad0e1e178c0568461055232ea019c01505020a0c4d685190506005414089ad03ae00be1418281002a00e401989ac803b00541408283003a069c0bc847d0b7e0edc2b687d5005e26b401a841904e2051a017c02f00e201ec20c8aa70b761e620d3c3fd0ae601f419a80351a6505e61fe81790bde12d43ea8e851b3e311a00ec56d003a187c0d0401d91ae0a0c1408015003a15b430f8aa70b76075c174414785060a0400a85e307fa172430f8269154e0f8a00ec5bf0ae20074142828d0a36235c8218daf002a03be1388d4a803b30ac00e40498bde075c52a401d99423bea00ac049002a)) (q (ReplayFast.packedGroup 6 0x7b435c86571c1a286a0fdc1df0ee507ae4d889bb0cf62672084c8ef11f619ec46f40c58202007c38a87ab0972140c527801f137a031404882f90f3a07aa062c56d0a06293c581855f145a01d460980c5048637dc0cd82f103d504060d98503021236ec0fd808b020107ee08481b30a0636ec1738101820207aa0f8c3e31ca60872084c01f1aea242a080c1010a7a0cec1ea8109029b0fcc668876c821302542698481189a1c72080c2f10ada26f436c871507e6208425c80bd048e0c1c5948742806f15b40d985d30a06171429e8d83006e16842cb871d1d5e06441eb8a6307e6378c2268445020202f419d81eb048e16c480e81090f9e05342ab40378366140c01b809100fe0be417a8acd03d6360c29e85d30ada171423e87670fbe1efc6f5825b1596091a051c0a3081a0be43a240379b0614f40d985c5006e160460e840d18261c74566855f1d5e02b44de8153078610943df40378366140c03f80370676054c4de81f103d5054e0d98503067614f43ef87be806f06cc29e85d300fe360c2e2847d0ece30843ef81a10f7e3e7401b814916a21e8c5c38b7902a61fba0f8cd830ada171452787bf0192093a045c56d0ba6171400182711bfe30ac3d58a85012a077c34f8773011612e4727841b18260f8a0f6cea703da0c9456b41ed9d8e3a9c58441eb94de07ac29e8a8283d7260c0d98845064e174c0f48467111907a60018ec083c301a414941df8bce000a0ecc36b089e19e20d9c1b300c1075e3b689a083a3064438641c788da00ea0ddc9bf013e23f457d8a4315d61cc42e680e91ebe1a3453e41b38a7e2af20d5ce811629067e0738290830b15541dc41818cbe0724588417b81d23dbc75289cf0cfe1a5a0b7c563093e12542f8416389961334136415f899606120a1c09f141e25bc4e781c900bd03ee7b5829681d7282458a89b681a72be45018b151361021e0568a0d057626fa03fc0690ded018e5c58a94808f0aec4fc403b808e2204002815f110e033c03f8cd30076018c2428e8f0776038419082a11011018e002803b095a1ff41b680628077057c4438047110213ac01d80cf08be202c031887480ff057c4438047110213ac01d8005019e4014077880b10e9018e0af8887008e2204275803b10be0014426871701de1e74669816301222014023888102be221c01d8005109a033c02e81430e8e12d40cd88330c5e05ba023c03b02be221c00280cf18be011c802853901de027c4068874808f21340af88870366033c426800500762014031804702be01fc0a183d1038a30fc0cf8f3301f6117a023c56902fa2eec0448be9001a011c42d81c5153d01fe2b482ed0ddd018e3fb803b0286033c402885f0642216c1f58c5d0d16192474d815f110e06cc426403b80960016067803b1e0a01fc40280050d2e195c0e28808800b018c01d80f51e0a00141b6886b109a1c5c75288750f3a0fc4529887b1e86375419084e309be296c636407f80763c1443580cf00fe070c40486550d2a3a9443a80630ae600141b6884d0e2e1e7403c83f1077a0ee443d83211e8501fe031803b1e0a21ac42680cf0e2e29d44e284dd05ce01e415c88330f3a3dbc43a406380fe21340318805007629d44e28b2b09b901fe03f85ed00c620140af888710be001422f80cf00761fdc782886b109a1c5c0e1874d1012220432a81cf039a1a5454b8ea510ea06ec1738ca880ff018c402815f110e217c067803b0fee21ac03f81c30e9a1e3c440407f80c62014426807f01a6021c02e89c481a721340af888707ce1e943808a750aea2d1c440408780c620140af888710be21ac1cd86850f1e19f42ff888080ff217c435832310b1018e42f803b01ea3c143fb800502be087c0338087117e024c05d817b02fa2eec044800b042e24441c78c7b191a0884644403b800a21ac0af8887019e00ec4028287106609f4031885f08be12c4380888119a60ca469e80eb14c204bc34e40638076057c4438287169212dc0ed84590e02334c468403b800a057c01d876b145e117a01dc881109a00141b6886b02be033c2b6827100761adc35c86890d2a195c03f81f903f63e5c121885f08be070c02e832920361dd44ba839b10660f9c80f80631c1901fe440803b0d6e1a543578661109a00141b6886b02be033c38b807f10be117c80d84b110ea034c7758e23106501fe138856d096e01fc8208bbd00d63f9a01dc84d04e200141b6886b02be221c2ff885f096e01fc8208f1717790016435815f110e21340d5800503f200ec0c082e711022afc70c885f0d8e19f42ff403b800a07e4435815f110e213406787f71e0a071c440853907a2027c276854d0d8e19447c7803b05c220c20e3c00503f206ac435815f110e213406787171c321b1c328867d0d2220242ff8ea50386217c43a89c500f21e720c0c15f110e28bc3b5887b10be344c42c4005909a06ac00281c314e900160d5886b019e06040028f051012195434a8ea510ea06ee42685710e2e09c4021879d04860b2c3114005909a15c4138870105d6090c165800483032204426815f110e033c1e880f304fa06020d5c15f110e21340d581b385ce2d220d5c805019e0714067815f110e06ec41981b3110206ac70c41b3836606ee0dd815f110e033c1438f0501ea31e440486530d92386408e88808377057c44380cf10d6070c0dd82871e0a) (ReplayFast.packedGroup 6 0x12c03980010ad214e46388023011e27944e385a300362972047c5690002008c29f851b0b7a32e476d82cf19a9008e000804b0ad214e4638853f1db6020419c8baf013e008c0508e95011e168c131819d14b9028629c856918e22ebc04f808f1dca24dc6b28c38811f297453f834f1999020603980010ad216641e58df30bf204a426940738096000400883a500e617d44e04073802200041d285d90bb617742e9856918e20b1c76d804d97a2027c3d48aa1069e2f3a000c00106660ce42b4861f0022171c29c853f0a1e2ebc02685b90b820ffc17382ed19861ba40e082eb03cd013629f80010a1e14e401d804d132a0cc419c85c70e02109403985dd05c2170c40787a080e70b2c05b8f910bb602c2026ca59000315a430f80110a72000455183bb004714fc242400180020b9c026808100460ff402180110b1215d429c85690b8e14fc2cb80350a3613cc023819706b20b2c3df4035806a1cb2011c2ed002200042c48f3f0ad20b9c040804300461e7404880730c3e3a1423e808f0326402c36c83d1059605cc0ba408f81023a1423e82e70086008c3ce827519590206000859705da004400085891e7e15a437782e7101e0bbc039826d009a14e42e382eb06be17dc30f853f195a402c17f811307a2295c24283c480e71a9c6d4404d8be6000200dc48518990006173856901022db42e382eb004614fc000804d00e616e430f8e6701e2006a039ce6705d60bb42fc872d05de04445d68a850be2108c0394081809a000417580230a7e0bb429c85690c3e171c2df85b71ffe17e43e482ef175a0204542830105fa027c0238154809b000417580230a7e0bb429c804f0ad2171c2ed89bd12c20ff4136872d011e146a000c2eb004614fc1768539009e0004177804d137a09b4047c2cb0155013600880010b6e17e437982ef001a0bac011853f05da14e402785690c3e0f245d68a8502b60bf46d4851117d2027c023817309462ea2000c2eb00160024145853f0ad2187c008872707be000408880730b4635d402685f880e70c0417e8156809b16e400dc485086100462788c9f00e60b9c008882316d900462c0807305ce0bac2b4808f0c3e14fc74f8011193e171c19c83331f0a36ac00d81bd02223b540508f2b009a17d45ab40a186020bf42f8842b02ad01ce047807306663182039c08f1d3e004464f84f10bd62db46ce8e1f006a02841c1866709660cd410880730b7209dc261408f8a7e327c278815d03622db476d808f01b204da0d8c15d1d3e00442c08c9f09e217ac2e381370bb6010c4b08f8504ba0bec19b82130ef1057674f8c9f0bd60b9c0d88cab02ba304c13a879d026d06c62f581eb026f1b3c64f84f1026e0b9c1058b6d036236aa105c53f0d9e3a7c09b82e7193e14e42b485c7175e05746098c530ed212620aec39d1aba335c10a4137893a160429f82c7193e14e46b58edb17523a7c7cd809f0c1e04da06cce9f002217ac29c8581193e13c42b485c70bb6010c4b08f850bf20974353838d1e3e1d1426182c705b2371c1ef88530be2075c06c83a302b908061788a1883f729dc2ed821f0f961e74049827503f60b9c2c08bdf098615846098acf0cd206bc556862b07ce171c04f836d09162bc20fdc9af15ea0b9c51c81fb0cca194417588c1140107ee65789ae83d71e7413a80930bb60b9c2c08bdf09863b341da41d78b8e0d520abc7a3007504262428015090d03ae075809e80c725442b889b70a72027c03181571482042409482f115ce28244f980e9029f077441d4109813e042417882c701d608dc0a7415792a214e404f8157021229fa0abc9b704fa018c2e39005144e2b9c558860f11b62b4a0a9c51d1d0203aa084cafb136e011c17582e71412290409986730cc6383a069cc5119561c22051c7570d8a1baa023c069019e011c29f82bb058202b44168dbf0392018415c85c505760b04056853d105e028c6f188290cf6303441240a3815a0b9c40f827d057214f4417803f1b06119c2e98827064e11ac814889912861f9a023c2bb058202b44184037808e260c08480371086028c0698ea70d72195c023823b1c762762084c0371086028c75386b90cae02b4706804705e2286a069c037008e24ba053c5d30b8a0a943ef40a38a7a2a0c023c2ef036614f401b884305d63a040fd89a1014e16244de8cc105ce077c06982010b3e18ac0f586b70d721a5432b86eb008e012c36989a7162a27e2023c03705d607ec4d085c50402077c2cf85f1137a14f474080d30366210c17380a70b12330431581eb0d6e1a5437581d707ae028c28181d30006042430f8153008e269a084c1b30f9216a425c8109084e055a100c1df01460c120fdc0030bce028c04a808d09f107ae7798b091dee2552051c53d006e140c0e982eb1d02077c1808da6806f174c2b6803703d609c46158d2512b616242c582ef01462a142a78eb500d632c20f5c037172607ac46241ed970e179c1b241eb806e34bc03f8a6f03660c9c5088982820324cc062c5e70f7d022e5c985d30116028c2af856d0b8a024c581825d035a090a051c55f0d4e244c054408b8abe15b46c0854f0d4e130c02582470f9e303c8044037814600dc173808a806f031408081b3006e0b14153853d03d606cc28187df0392179c30e40a3818a06cc2e9818303a207ec01b823b058a028c0f582f10392)))) (q (q (q (ReplayFast.packedGroup 6 0x1040318f67150e12bc33a8f4f0f42177454e40a18a7e01440178edb0a72020e11b82c7009301245d4407b83ba25ba03ac0271a9e12cc3d68e6e808709cc7ec402f8a7e00bc0218f0300a21dac0134043805e14fc2b885c7090a176c4de8a5500861d7c03c8b6d0b7a14d401881ad1605010e2b88a55137a323c0b3859912c100ce49e85a2805f14fc29c80510066010c0178c5f145e11fc2ee8ce5138e297405685c7126621942878da3054e014a017c07500660bc403d802f0bba17ac74f858112f63eac2fc402f80f600cc17885dd00ea0ce42b885c70e0200bc17484211db901ee01982f10ae201d429f8c5119562db42de8109188e10c203ac53f00a2009a021c0430065013600a86fb097100ce29f8051059a00ca024c09f03ba2782019c5710a722744019853f0a7201245d4809f03ba11a44f889f707d62f4a024c53f00a23b6a019c5390a7e027c0288c5103ca3b6c163807500663a743f040338a7231440f2853f00a23b6c16380330092111c03a8ba9013e15c402685a310ae04a40ee896f11662d4203ac5991b4d013629f853900a22db476d82c7009216dc2df8cab0ae2171c2f884b901de3ffc0264049806614e429f809f18a207940288b6d09e60b1c0248edb0b6e16fc65585710b8e342c03a870100f60e240b081690042037c42785f919a23c7c58184cf009900ce2b88c511956091c2d08b6d09e614e40f2853f00a200cc3d68d3280d724e412f800b010601aa04cc47515d5014604c8a2f0b8e289c80282eb05da0b9c0288bdf0161026661582eb0ae2171c1768099003e1e74050876b05ce33840558e9f0b02205c6ef40a1985602643ce801f0b8e37fc1388571097204c475a807900d6392204cc2e70a72028413885710c3e14fc17580b70b460f4416584851da2219404c40b78a72028413885c71bfe15c430f853f013e0bbc0a582eb132215bc176821f01860f5405b81c31bee234c2788e9f0b0631541b686d90ee60ae41a980cd0efe018c213811904062b02066c8fd023223da05bc9c5075a034a050c0b705da171c6ff82710ae212e469280a107560ebc62882e7166102862e38dff097234941768271185615c42d1858912760b9c2f980a0816f0bb461582710ae21dac17380b70b46304c2c4893b0156338205bc2ed05ce1dac1758271016e02ac27885830a7e1b6479240b78a720f5464f853f1122183c23f809f17e22a8481787a880a330ac29c82ed0b8e37fc1388571200a28bc51380b707ce030c05584f11d3e160c69686cf0a7e126c36c80bd0c1e03340288369013d03361768c2b0b8e289c05b8dff04e2401451780c3015613c42c186d90ee60ae42b88d2d017a271429c81050a7e1b3c0fc83d505d6264404f80cd12de266c0ee8ac0819b1b8c4e78a411eda28e2061c271184629d205bc5c7144e28bc80282ed05d609c460980b18a7e047c055c7091bee1262050c1f11d6901ce53d8073013d023e023863903e901ce0398ae5156214fc57e89b305d6281c04782e71479023e438878b111620544798b0115a212d47c04073800610442404035806a29c429f8a76806b25fc0e48047006a27540398a7309d2141c35c8e9312fd00d653b803500e714f453b40358ba600d43c38a510a7e25fc53881c900e6297c5d382f90116074c04785e71745022e4de808a811f25fc53881c9008e074c5cc407394a22e9c1f5897f00e614fc53840739462076201aca51174e29cc53684810f2500c62688ac48047011c6e84017858e03aa002c53f00e60bdc02185dd000200442b485c70c1e14e417881db05f200c400b8081012a008c28885191cce379c2e182eb081e023c01a85991c3a17e40d490090009023e04a801107e21c9400240358086177401185390a3215a400882f119ca02b401a85a280470bac2b482f900860bdc000860f0a7200c400b80810bba008c00882f103b6023c2e380a1083a1ef2050c5c7183d023e2b48081012a0bdc02185dd0022171c2cc85a104da38742fc802309a626641de90090352413a00bc0171072078c1758dc50f7900c62e380430a72177417b85c11c960be417880010c1e00442b4808f0102025405085191bce1cb401880ab0b32168413685f92012134c79e80048157177402185390b8e1704000860f05ee392c1538aae814315a417c80430002183c17885c10b7e171c29c85dd05ee392c047808116da0cbc01182750f79023e41c87bd101e3712040c2f70bba02a454282eb079501ce00080430905001629c801b000215a429f8ce51db611fc307800507e62c0c26682f9031a0b1c65b809f1e8a054a002c001003614fc23f80910046399c00240358aea31340cb4005800a3af408782cf016d009e76d82cf01f1008e04980010a7e14e4672849903c6027c307847f0f7a16842cc8b1314ba2e841f58bee803700042e385db0086101426481231dde162c0c48adb05f61fcc0a284f30a7e1b544f54001800214fc3ca85690046006c19884a0803701cc00d83fd008614e4011853f137a00041ac8027204214fc76d85690852146c4f180cc804f006c4de853906b2010c03980b10036010c00082c71db6004403983fd0b8e14e47bb8023004e405c6f481071cba0a1c066402782ae009c6e38da68047000400d804307fa01cc2e381b51cce00d44cb8e851f7211f420c8edb059a030a00dc0810a7e) (ReplayFast.packedGroup 6 0x1dd20bac09d061505ce04e82b482e302741f1416f813a390a0b3c09d2025059604e900c82c302741e1415d813a3efa0aac09d04b5054e04e8fa882a3027470b414b813a37fa0a2c09d0371050e04e8642825b0274370412b813a08f208fc09d0369035604e85c280d300dc03480d50ee21a8445340f7813a17c2078c09d08b103a6005800d0a0102662c085f8810f027465f4037810e14fc043812b008e04b40308087000600dc23e809901ee14fc0788ae9028605944dc403781320274043803701d203dc0018481096a04e429f8dff0286047c4dc895303a603fc0e28b60825b04b404380370a7e2b5207bc2eb01ed04fe5f5835b173e0c5a07bc087006e03da07dc475082503c601b80868133021c01b8144810f021c0788b07039226fa043c0f1160e06cc04389bf01d21d9c575809903c200ea043ca87010e0bac50640878366021c4df80f1160e255c0e58c170ca61a1c35a827b025a2b6419283eb1e9229a41cb809f172a2c32078c02f01d203c4082828681e305c44ab8a43025a2b643eb80e9150e06cc62f8005020a026457589bf141a2c34191827d0b9e07fc2768dcb15f6250c15c80f101f504de04e8e62825b027473180e881ef14fc54040e381c6072409687cd0c4103a607b853f01d204ae01b8a8081ef03a4543402980520efa02fc1cb00bd03a617580e9025603dc09b88fd141a2c1c575827b03660264193813e826f03a409580f7141a2c1c4458b0d05ae06cc40a8ad881d304ac0288001026e03dc47e8aeb01d201444ab87d7020a14e458682e7013e290c27681bb137a02c404385750e3504de07b8a0d04f623f456c813715d606cc1918099027f021c48e413780a20002095c9bf01ef04ac01b8145006e04fc001803708fa01842338137116223e407b853b11f504de0348151025a1884327819f17fe27e2095c137006e04ac0a2c53f10ed04ae01b812b028714fc505412b806e04ac09fc53f137104ae01b812b0a7e23e209bc0611362280c477886d057a065407180691f91047e29f8af6813b3f7404e8b24817f02fc0d140f78a3a3a040bb4061913e297417380f7128e01840288a5c81ef087c07b800500c103de4cd80f71466087c08f8abd13e2018429c81050002027c5648aad09da173c26b83f90df223743b58aa0823f266c0308d0b1a4604dc4f8827b11ba01844d585c7023e251c5198a5d020a00045648aad0a9605ec558413780c2001408fc02f00c1046601a811903be2bc208ccaf1023214f44fd89a903562bb208cc2eb006901fe023807f0a060184193865f0fea105a03fc07f11d63854434850300c201a432f82eb13fe27b4730812c80ff00d432f8503119601fc6f08a10822707244c5410f8aca163c6a2410b8abe04262b68d3b150903c632c866100de008c4e740eb8b6e03aa051c4e909da2c42020c5d3008226bc07880a3005e270a051c5d30bba176404f85db136e25bc051899a81e3176c2e989b707ee176404f80f113460e2c4cd40f18ba624642ee85d9013e01ec2ed89b70b9603c433e86ad1dee270c008865f13ce266a078c5d3123217744b785d9013e172c2dc86650d4603c432f84ed13160b9c4bc827f0df226342fd836d025e1abc3198ef70216270c3b588a681e315ac2ed85d3136e16dc2c083ed0aae34fc4df40eb8be638b2047c2e71db501060758041020a174c2ec809f0bba28040ee85db0b9600bc57a894d09da230432987811451010607585d30bb2027c2ee85db0b9603c4082802f008207740848a4112a20714047410984f60fdc0848925149a3274460410987ee0774084894712ba0d3c27686d70d7a1492084c0471e32041e3268659004501065048041139d041601780108083011c509802f09da248402080fb8c9a3c62078c0eb005e004414382e70ba6009a075c5d301d62bc407885d301f30b9c54640f18ba6011c2ed8aff038e2922075c0eb0ba61764548809e81d7174c2ec809f09d203ac2ee85db0b5e2804504804703921c144fb80f10eb2050a078ca010bae03ea075c5d30bb6183a06fcc4b03c903662e08fef0eb63642066c2e70a7e03340c7853d01b20bac7408ecb05fe369c3d281d281b317dc066c53d019a14fc17f82eb1cb6079c38e85971d9601843b680d91585033617f80030a7a396c17581e71d961c742e282d5067610946da40c38186163439b8301208a0bb406640d9814e2f6c1ac40d38a3e2ea2061c0d301861502069c2e70b020bac38e803f05da3b2c066c5051825030e0288010816f165c05840a5814a1612057c19b1b6201dc39180ae810b303c04240b1826224ea055c5db1ef23bbc0608fef0a6a1fca041c2eb027d018e60b8e0d139901062e68ce8805f014429c853f005e3b6c02082f1010501163f982db1ddd010602080630a7e01440228c5f145e29745358a9314ee344c54340458a7e01444c588cd14ba366c51140419a3a018c017851900a215c42e38c9f1d3e160411782090dfe304c6dd83f305f60114020816f175902862378ddc80c7018c01785190ae2171c050822f046a02ac24f87c30b4502ae2cb81848143018c01785110b8e1bd431e85991b6a0ea472840758b42151a031c76b005e146429f80510ae2171c03a80630a7e01444c5406380a214fc511853f01421dac028802f1db6146428881cd039e070c2b8821f1c1a19346e488cd0b8e)) (q (ReplayFast.packedGroup 6 0xbc43b380ef11ae29ac02c8241048a0ba442b8009058e04440ab40598ada04a401b836f0026008c0e18ca31d8e1abc6e48d6914fd00a601480398ada003c0328241048a295401c80510026052c17a82f100820b1c2af89bd206612e402c8169022a055a032c039001e004c0e1814b05ea0bcc1788065007600bc0118a4f01720104009856d14d629dc07f80d116be042c01b813b0c19034655288f68173293c020856d137a042c2af84b9080a05e2032c56d01ae0efa02cc289027900e60438058804300bc5278103060e1f3c08d87ad004201f401c83b880b3004c013400f8026083c01d800f020600dc46b802f004600d41fc8ca500c1003e0098a6b00c2083c01d802f004613ac007827305b207e42ca86af0d86180c78480371ed240ca007c00f041e097402c81f90ada0bd446b86a7008202e40688a84801f004c5358061041e00bc011832501f200ec16c82dd04ba01640fc80510ada01940a582f50252003c19d80411dde2a14819847f017a059c0de4065802615b412381c31d8e1abc3618e990aea019476386b70d2a262c094812314ee1bac45088f681f3083c01d802f004613ac03081f9002615b401b8a6b1e120c9409086c700ba19f407c412189d60dbc78483250689042617882c71b4d01e65e6835080a3004c320802f004615b4009818300a201e40848c1305ee168c01d85750b12153c09081c3145a0682090c56d1ffa3002084c26505f503fe4c58c09114229da05cc03b0ada03fa03cc2f3185201440c180130ada069439a80b900f2090c5be81c303f200ec07fc02f0b461ac401140518306380c009c013090e33240288f0501ea2d6a028c56d0026332424380f700a2021c5b5837d17c1004e13880510ada1f4c80280510026235c6ba870d0a8103e60908246807703e450980831526197c01d80510a72000404f87530b9e1ca40a740f985d62a4a041c1810e52008c549865f007624243f1807f1666293470686530c9a1ad43308ae3013e0bac2ec870d0b0e284c7d1812f026600dc25683ff0b2612a405881bb19e100ee549808300761d9c57a408381f22bd401dc1370e52197c5998a4d04fa00ec7838751006e020c58240f996662934394865f12ba1f8c62f802303963834326865900760bac5098f0f19162c12076c12f163200da073c4b901ed039651a8e0d133d02be17b85dd098501e60c185a5190901a60008f0480472a3403c82eb141e01a44ac89c300462bfc051c5db17be0e34173817a804709ec0238c310c9a196421b85d10a6e008c04f407980d225644e18b1105ce292413e80470e0630c2034c2e700d234942a08185035d01a658882eb141e052c4e18a4904fa01a457f854300c2028c03c8a7503f2186c384818d114a06fc1fa818f013e13b4769866505a5028e02085d9095a027c01b84ed055d01e617682eb04e215b46fb824300f240cc0da9005033e0674049c47f156d01e63ee8df700f2240c138856d048601741758a0f1492270c01b8133163d01e613882ef021101a62a187dd0bb626f43ce8093012201a41738a4900f202bc073810b1bee28b203cc9030a8601a401b8133014612ec03c40d18386010a051c9c304fa150c03480370bb60bac2fc870d141e15d404f85cf09da383c77e866512b21acc00f83f915e101a63ee879d012226f42ed8069080a131c17382eb0e1a05bc58c81bb17f101e654682e713862a341768b110fba292413e80d10ad604dc481813301ca027c05180ed15fe1e7413a81310aea3bf44ac8eb500f219ba076c3fb01f236da072c9c304fa1f742c380b11fca26f457f40d1949212245468b1115ba03b404f870d0bb235dc07280611a262bc400f8cc301a103964e1827d151a12243ee8aff175a3f9406380e5120503b64e18a4904fa122405180ed15fe313c1fd80f98b9a3702076c0a30912301c4e18a4904fa2a3417685db137a0e1c1758a0f0b9e18c41fa83f902e22bc400f80d181ca1f246674069839e12c401d87dd00d20ffc07c8a4901a205041438d3719b60e0407640f9826e039c1688161096a12c4020817a81cf2a34072c0f914921cbc0728aff01ce17bc44083d1024e0bac507813901fe076c17f8cb4824f17bc4e18127025e05b407086e2824f270c6e9870681cf270c0bb8037180e12f46b381a70d51039607c872f1492270c3ee894305720bac0378a0f0cca19446e98c1680d32bc40ec890301ca06540738477151a0b9c4e183d1149211b43148069024e2bfa0ecc13701cf11dc57889c307a2039c0ec80f914921dc42368037151a2bfc09185810105076657889c312b2039c56e890301ea019c0ca8b2f20162eec6e98c64839f15b40bb41cda0721d3a016c1d3008e03d45cc802d16a1071e5ce8363174506f64998060801b011c062400b8016002400680e90516103c06a409d95821ef46668bc106c62b7a039c04714fe14f40398981013a29e40e48a9115c606f44eb41c1864a227a0dec6b90cae3834100409d8a7e29fa026c09d009902ae04e80aa81bf027406f4045813a01120ddc09d1a4d06e604e8c44836b02745134179813a05e20d9c09d204506c604e87ba835b02746da41ab813a350a0cfc09d0761067604e8ab8833702747254197813a24aa0c9c09d08c9063e04e87b2831b02745f94189813a2d020c2c09d11c9014e04e805282f702745ea4177813a) (ReplayFast.packedGroup 6 0x32cc3d18207173101ae00185e70ba6011c003847d0fbe018429f80950c1a0f5c06387bf03a610946598b99040e1e8c07880cc80d300440018069137a1202034c03f00d201ac058407982aa0d02035c0070022174c03c803f00d201ac03080030bce04dc2b5853f008e1204032879d005a0554607804280d70fbc05b406980d2004400185e7012101a60088003007e09d43ce848080c736cc06a40558022174c0f480110ba6018c8198083176a01541368eba80ab004400385d300aa06e4034806b0902001c0088e810bce018c04185d300aa06e4034806b0fbe018429f83ff095a12a42f0816f124e02446b6814d0dce0a6c0d88ee30e8502460668304811b05140f24083800e00442e98055037201a403587df00c2018c819853f012e02442bb8dbb12760cec3058d7d00f70d8406281ef153501ae0918079018101a62e981bb0709018e0dc80690ada018c00885d32066053441088d480d301ec00885d3000e01ac03c806880f7015400885d30a7e001c3b383ff095a15dc0b78f89094a03641c9407983661ce2035c56d00221e942d1826b033101a6008853f06760184006c00d037901960628c4c80c706e402a80110ba606340ed8709040a018c0cc85f71d5635b42b6840b070a129c258859900d5018e0018bc3019a40aa02ac0110ba615842c0809900aa155c24a80f680ab00442e98099099a40cc2de80550c12054c6b68273018601660bf800280ab00442e98be302c1006604380dc8027001c4da4011800e3a04003801100260b1c76d8048802300640088027800e150200cc019000e027c01d84ed004e1d7403d896f12f23c4c023827f17520b1c025804100b217dc0314027800e027c01d84ed004e00040118c4318ce0152031c5f90aea1522013c0410032001c04f8047004e24840ee85cf026e181441d40598ad617e4098819105fa1512013c047000e027c00c856b038a009c3bd89cf0af22ce44f0857504ce17e430980b0804f001c04f85cf020e230200cc007013e00644d18b81146e27dc0138b15058e004c4a488c116ba1932013c0071d01006600380190ad227440138019020a00bc030800103b6001c04f80630646016403d8f131a3e14646764059800e0064082802f0002018c030803b1a26016401b40638082027c4a68a0103f60774672878108fe183c694405980c211d400c802f00c20c8c013856902ee011c034864a804f001c04f8019005e00040e1849903ca0b2c023802680af00bc003809f058e3b6c013cba900f6071458a89208033008c00c8dd30026044a00cc023000e027c61e8023000e027c27480190076009c03d896f12f2011c2e7827f0a0e3a8c4c586af0026028c32c86bb136e0a8c21e888e804f008c02389ed004d006600c8055808e222c013ce0d139d0066003809f00f6011c18440078b0e1c3401380070a72006417382eb00c2015429e802303a6374c02b80a30246020c01b8d7709d63bcc35786b70d721b0c344865700b20c941b78f091a0a0e647898223102a248202cc9a31702018a02bc53900320bac29e805503a6374c1e882cb090a295c6884055803214f400940198b0e14e401385d90e1a006429e800900aa061c27b81af17be40946c7815c80ab009c2c380070a7200642b6853d0b461c3466880bd011a01840048edb00460f5c2ec81d100aa070c11f810d031a186c2d9405594d6262c5548a22807333ec61b82231a050066372853d1ba6074c76d8b98800f095c13381d10e1a161c03080070a720064091815f02c6132c2af853d00720fa417885368073009c0118edb1ba6020c53583251d8e1ae43248657131624dc3658e0d045a0384511877d119900662cf80370e1a14e40308027097614f40118019137a0f9401d80550de21abc35b8dc90d12123462b8027007101560118061004e0c944d180399702376468b8a368033001c29c853d00461c340e8826d0052134a003c061004e001c00c805b011a026c60e83f3007200dc29e853900761ee4011833f07d6356a01cc027013602341f980191de20d5c29c8057183a27bc29e8092804f15ac29e80390026021c01340398a7a00e412b856b0e1a161c590805502620b9c4d0810f03b626f41ee8539007611fc30781d31ba6325a02ac53d01e212dc2b580279642009a01cc0390ad6074438685870b460fbc1f8853d0a72182401181b90486134c4d08028807315ac0e8858700aa14f401c85230b461a9c1d082ed04c209740c382c702b200ea01cc56b00aa14f40e8870d0956095c05d881b01520f8459080f108fe0ecc0de402980c2176c4c587950052070c0e58937003e29dc19380590076019438685f90012027c2ba8a230eee0a64357836d0cc200e40768e0e80cb15b407b89bd09a2157c08682411fe607e403c40598ada03dc2ed89bd0b0202644b0855f021a3fcc60940298bb626f4281802900b2158404c848f05e205d40d5857f0a8206dc81e4059807600a44c5888b05e22782028c98b052a09ec4f040299316140c511802900760144332806f03f215fa028c6511db63832014c029144500e64c58a2304fa354c79c88cd126e003e043800e8053262c13e8edb01e5003e5118a6b13161d9c0e7804114ee003c0d781050132027c0118fd103f21d54189400f8ece29dc0e7803714d600ec689806080130144009856d001e00e4014803b005e))) (q (q (ReplayFast.packedGroup 6 0xc00380050a8200446728061015a165c24084250189000e2ee8007002233940048005002a165c0308541000606840e9801f06c9005600885ef001a002400282f70bba0bac2fc8015096612b46ba8bad04ee168a00ac0610c0e006400a807e803303d40d0866d0e3231ba00ac035198a01ca008c5dd000e26f40088359028600541538d830049005600385dd0012001400889bd06b2050c0ea8eaf0bf2166415382b11b4d00460088015006e0bc400c801d0096008422685f7001200340ed8005015a001c17580250bce074c03581a10f36081c60c4021803a006400485dd000a018401285e90042074c15682ab0b420eac0488460804b0bac0048005005100860048005015a0bac0e981a103da007e01e8ba0803b004400a84b900320024003800d000a0bc42f782eb0bee2fa400e85bf19ba01c4742847d00510076175800d001200140ed80ad0bfa09e41538de30076008c0a38e71126d0066008801500c2177400c801d09720ff40b98646803b0bac0048005009600a42ee85f90b2e0bac0048005015a074c0d081ed005a00f40f940198bba17e42cb82eb00220054030800d0012001405680070b7a16fc07487af1d0e0ab400c804b04b205440624019897202244c7847d003900562ee80b28023001c74e8011098e048c24d831d032500460038e9d00b6003400480050bba2da403a83a300c202b40808540801b002400282f70bba02b400385610b02307417882eb013218ac0c883dd02c202a47f08495175a05ec03a802900c20f3c08040098ada03dc004801f05d60bc417b80110132064460e8581005e15b40038ff5001a0064261895f009601d45d684d3017e0ddc052855b09ce16fc0fc8231077201840b2877f11c6232401080150c4a22744c285211135008645c88bb08d622da00ac27d00de199435985cd00e50036004801f05e2004404c8ff505ee02b460e8581005e15b40038015001a40cc094805900aa124c01986d9017a0f5464981c31db2150418381970efe008445e88a311fe264c29740218676018405687e10bce0ab45608117161e181c3f882250169003600a8009003e0bac17b80ad002202640c88581183a15b40038bad09a62a140d183e1004a003404f8bc5059e339c0698ce2801b002400880991fa2007c17882f70ada30740c88015175a2a1476784d307c20bac0d1815b015a00bc030800d03da263c336812503922e8200ac01f001215b45ef8014803f00240088c1d0ada002c0a583bf05ce257c06b40118bba03ac0054009802217742e9800900150046026800b05e600440a5802f0ada001c00f8103009600fc2fc82f500121a9c01885a30042010c173808a80870bd467284d31982010c16f823107722dbc0a880e900a5010e16c808d048a01f43db403f809a002c00f80110ada165c01080430089007e026800b0296007c25c9033002200bc2b6800705ea00242af8061007e0cec04980650b45024e819801105ea157c17980a9029600bc2b680070b2e02f42fc8eff048e124c16c87cf0311007e026800b05ce15b40268129003e02144e38061000e1f7c0a5802f01260032032c04700c9024e4c78ec0810b00bc013404d805e01340134015802a039a026c09305e20134042408d87663f6c122404d85e20bac017856d000e005417c8715149e032404580a70972013409a81230e4202aa042c2eb03420184056802f000e33940428833019e09f46ec809510fa02344374085800e339417581a100c202b423d8097024a02140518986812f0184003802f015a0bac672847b0342027405880b70cda025c52240b780c20bac05680e3116902c645c80e31475027623d81a104fa025404e808481470d3c039409d84fa34043c58854812b3404336409385e20bac056802f000e197c030808300fe007c67281a1122e02540494097869e021204ac03b08f60254042834f147e1e2c47a409581c62412049c03b110621cc046c34f08de021667185e719d5020e52389010f1621fa03cc935151e017c510406b8cbe01ac03c8aee80f73c1c13e8a1c80f3291c7e6887e80d701e44258a211c1a194c35a89351dee01ac4414079839201ac419881d0ff501ae01a86db0e3d01a65118937103a262a014c0290045018e08c8da50f1221ba02cc27300ab1774819834c808b13942fc82f5109d00fe3ef83591d3a0c640224031829235bc06d8062802300bc527400b8022174c018803f00aa1c4c003853f00b201a400580df00d601843ef859700f201ec6264031807e00442e98007137a07a4277808d006211142fc863503060214030853f0bce165c02380830f7d021600885d3007e07a400389bd011a00c422285f9080e018402c853f058a011c0358597010a1efa046c1b306b100c64de8011007e174c29f8031011a15b4527855f0116035c0c68178811b00442e981e9000e023429f85e700d6074c6d3409188aa027202cc03f0022174c02c847d1d81016601f80550022174c02c8183171218d202cc011007e01a400385d30a7e01646c18e8109de01ac04987a3083e02446d340938022174c03580071d02011c5d48d8300aa14fc6d381d301221d9c20f841b0f921dbc0968c0481231f3c1838189023e0a2a035c03f159a0042034c03f00aa1e9c0084059858a00fe0088069000611f47c8803f00d60bbc13680591a5e0332041c1d3008e) (ReplayFast.packedGroup 5 0x2614498872b1515002600182f1015a14fc00080071396261c3c88a89143e002429785610642070417c8a67010201d41b94009930e2a2450f8dd9151d000e29f81d300c20004003800b026e0b9c14387470196272c19d80a7008e004a000c0070012000c005800d0022040c0308015003a000429f8e8103a62a244e588c713b624c41f5806703ba33cc0be8c32800301840238003001600440068009000e027c2a082c7020a000408e804105e640cc0f3801b002e339423f860f1eb1007600a800300160044081800d003329ac29f8a64802b000c005801102060034003801512fa299c54889d2802b01840018009001a001c00a8897121a00644c34015902a277448d80191151004600a800d000e261c003800d002214fc00a8a8900c2011c46480e31091005600880090a7e074c00380031d02174c00680150b323b042f38da6802b011c008853f001200344e580110ba617e40038003001a00547578ec0802b0044004853f03a6001c0018e81001a0b1467740139732179c0e38b9a8023000c00582f3001a001c00980270022013c00f4013802617dc0138007013e0034001800b00221464740808f132a015c6774013801a000c0058009000e007400985690002004428785191d02023c02081d700ae1ffc63a4013803a0c8401b8009001a008c009803b1316233449b81cb0fd229dc5c680148027001c04f800d0006002c00485610b0202640098c910bb6009200ec007013e0034001800b001200742fc85b90bb6010400080210ac2004c64880259f36374c04782c703a633ba010c007013e00240008023006e0034001803b0042374c77986b90cae0144070806d194629aa010c7771316233449b86b70d72072c344865700a203840368a1514d500762cc80070006002c006801d0046062c008801f811e012200ec0070006002c00680090a063a040e98108802b012c5354011801a000c6b1400d80060b9c0054003800606b4030800d00120014056800705d60bc4008865f00f2020a008c009000a003417882eb015a00440e9801513960684423866d19be179c1568390802b001c00480ad000a003403082eb05e2000c07884eb1396141c35c865703a604ac0ed801501ca0fac48a8cfc802b002403082eb000603c400a897d121a225c00cc32500ce0d2200ac2f1015a17741758009000a00340308003002217e425d8ae31a021abc2d58699194a028401a802b00e5004601d80690045000e2f78009000a0bdc2ee80ad000e01840088ce50006074c2a085e7002a17e417c8019003a06e4249833b0336111c062401d89a62eb404d8080803317bc2568b3b175a020200ac0090bba)) (q (ReplayFast.packedGroup 4 0x2b4006401187f200441fc8c3b194a1a4c55d8a8e8023329432f400d8002000c3b3808700c20024385856d02ee00dc01a83f9000e00344c3897d03fa03ea006cc350d261a5c35a86570f0a287c1898a16801300040018767006a15b40bb80370a7e021c03089850032344c0238a8b01fa01ec423400380c2174c29f8001000e074c00180ad05ee0bc417589cb00120be400685610b02307404c862b079e02040088a1d130a383432686550cc21a5403781f9139206a427e819b002633bc19082ad0bce365c4318e590ce2186403140118022174c00380010a7e000c17b82f105d6002400680990ac21604315836d09760be460e8081079e272c05681d300c2239c00a89231252381c05784b700ee01d40978dc7078205ac5cc8453174100567ef8ef70d361adc35c86950cae30c470682970b56285c0708c35014212dc01a8eb11431004600380010a7e000c17b82f105d6002400685610b0218ac1b68c1d139602b4030890d11ce3bdc4be86b9015e18ec13381f6801b272c05681d30432003475386af0d721b0c324801112e2243432f81ff039a1d241148cf7045609e413382ab00ba23a4053851f007100464e58ea70d72195c35b8695015a074c03080791c1a0a3c2d58279186a029c01a84b51d6620cc50c847b069e292c09f400d943a) (ReplayFast.packedGroup 2 0x40038003013e00244c5800500160a1c178810513c22a44011400b80060212002c00300120004007800b015a000c0048a231316001c04f8937000a017c01140038006002617382eb0015000e001856d000205dc01b8767010e0184003803500121c2c00880fd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27616 : (runProg 6 (evenMask 217) (s27616,get4 s27616 0) p27616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h20 h48 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4778 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,(R Z5471 u60 60),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6887,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337⟩,⟨⟨Z294,(R (R Z4892 u60 60) u76 76),Z294,Z294⟩,⟨(R u121 Z1274 121),(R Z5626 u32 32),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7103,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3665⟩,⟨⟨Z514,Z5043,Z514,Z514⟩,⟨(R u95 Z1640 95),Z5807,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2556,Z7514,Z2556,Z2556⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5343 u32 32) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1914,(R (R Z6779 u4 4) u68 68),Z1914,Z1914⟩,(R u127 (R u120 Z2853 120) 127),Z4408⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4800 u32 32) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5517 u32 32),Z1077,Z1077⟩,⟨Z2167,Z6922,Z2167,Z2167⟩,Z3433⟩,⟨⟨(R u71 Z329 71),(R Z4946 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u31 31),(R (R Z5661 u60 60) u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2336,Z7190,Z2336,Z2336⟩,Z3733⟩,⟨⟨Z556,(R Z5220 u60 60),Z556,Z556⟩,⟨Z1712,(R (R Z6006 u4 4) u68 68),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z7582,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4076 u100 100)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5369 u90 90),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1954,(R (R Z6801 u4 4) u68 68),Z1954,Z1954⟩,(R u120 (R u116 Z2923 116) 120),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4828 u32 32) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5557 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z6976,Z2210,Z2210⟩,Z3522⟩,⟨⟨(R u71 Z369 71),(R Z4980 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1408 20),(R Z5694 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 Z2405 48),Z7294,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3789⟩,⟨⟨Z635,(R Z5252 u100 100),Z635,Z635⟩,⟨(R Z1762 u100 100),(R (R Z6725 u4 4) u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7693,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z4236⟩,⟨⟨Z859,(R Z5404 u90 90),Z859,Z859⟩,⟨Z1976,(R (R Z6831 u4 4) u68 68),Z1976,Z1976⟩,(R u121 Z2963 121),Z4568⟩⟩,⟨⟨⟨Z263,(R Z4859 u76 76),Z263,Z263⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5599 u32 32),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2239,Z7056,Z2239,Z2239⟩,Z3589⟩,⟨⟨Z440,(R Z5010 u60 60),Z440,Z440⟩,⟨(R u95 Z1580 95),(R Z5748 u60 60),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u48 Z2472 48),Z7429,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3866⟩,⟨⟨Z687,(R (R Z5315 u90 90) u100 100),Z687,Z687⟩,⟨Z1819,(R (R Z6750 u4 4) u68 68),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7845,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z964 u84 84),(R (R Z5441 u32 32) u60 60),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z6859 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3059 121),(R Z4704 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z5479 u60 60),Z1053,Z1053⟩,⟨(R u121 Z2125 121),Z6895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨Z298,(R Z4921 u90 90),Z298,Z298⟩,⟨(R u121 Z1280 121),(R Z5638 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z7113,Z2295,Z2295⟩,Z3677⟩,⟨⟨Z535,(R Z5052 u60 60),Z535,Z535⟩,⟨(R u1 Z1666 1),Z5828,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7518,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5348 u32 32) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1922,(R (R Z6785 u4 4) u68 68),Z1922,Z1922⟩,(R u127 (R u120 Z2859 120) 127),(R Z4434 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4804 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5523 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2177,Z6932,Z2177,Z2177⟩,Z3451⟩,⟨⟨(R u71 Z333 71),(R Z4953 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R Z5667 u100 100),Z1370,Z1370⟩,⟨(R Z2346 u125 125),Z7203,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3741⟩,⟨⟨Z565,(R Z5236 u32 32),Z565,Z565⟩,⟨Z1729,Z6362,Z1729,Z1729⟩,⟨(R u116 Z2642 116),Z7614,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4092⟩,⟨⟨(R u1 Z814 1),(R Z5376 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,(R (R Z6808 u4 4) u68 68),Z1959,Z1959⟩,(R u57 Z2946 57),(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4833 u32 32) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5575 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,Z6993,Z2220,Z2220⟩,Z3534⟩,⟨⟨(R u1 Z392 1),(R Z4986 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5703 u60 60) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2440,Z7303,Z2440,Z2440⟩,Z3806⟩,⟨⟨Z647,(R Z5266 u60 60),Z647,Z647⟩,⟨Z1767,(R (R Z6733 u4 4) u68 68),Z1767,Z1767⟩,⟨(R (R Z2741 u54 54) u61 61),Z7743,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u20 Z879 20),(R (R Z5413 u60 60) u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1987 7),(R (R Z6835 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4582 u60 60)⟩⟩,⟨⟨⟨Z268,(R Z4864 u76 76),Z268,Z268⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5604 u32 32),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u48 Z2243 48),Z7072,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3595⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R u95 Z1585 95),Z5762,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u57 Z2509 57),Z7464,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3895 u76 76)⟩,⟨⟨Z696,(R Z5321 u90 90),Z696,Z696⟩,⟨(R Z1839 u52 52),(R (R Z6756 u4 4) u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u126 (R u120 Z2809 120) 126),Z4330⟩,⟨⟨Z969,(R Z5446 u100 100),Z969,Z969⟩,⟨(R u48 Z2035 48),(R (R Z6864 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3120 u128 128),(R (R Z4738 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4789 u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,(R Z5501 u60 60),Z1064,Z1064⟩,⟨Z2136,Z6903,Z2136,Z2136⟩,Z3385⟩,⟨⟨(R u71 Z320 71),Z4931,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5645 u32 32) u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7147,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R Z543 u76 76),(R Z5198 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5858 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z7527,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5354 u90 90) u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1928,(R (R Z6789 u4 4) u68 68),Z1928,Z1928⟩,(R u127 Z2866 127),(R Z4452 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4811 u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5528 u100 100),Z1105,Z1105⟩,⟨Z2186,Z6942,Z2186,Z2186⟩,Z3469⟩,⟨⟨(R u7 Z338 7),Z4958,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1378 95),(R Z5674 u100 100),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2384 126),Z7221,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3776⟩,⟨⟨Z605,(R Z5241 u32 32),Z605,Z605⟩,⟨Z1746,(R (R Z6714 u4 4) u68 68),Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z7638,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4196⟩,⟨⟨(R u65 Z843 65),(R Z5382 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z6813 u4 4) u68 68),Z1966,Z1966⟩,(R u121 Z2951 121),Z4520⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5588 u32 32) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z6998,Z2224,Z2224⟩,Z3566⟩,⟨⟨(R u65 Z421 65),(R Z4992 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5720,Z1447,Z1447⟩,⟨(R u127 Z2446 127),Z7329,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3824⟩,⟨⟨Z652,(R Z5283 u60 60),Z652,Z652⟩,⟨Z1787,(R (R Z6738 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2757,Z7759,Z2757,Z2757⟩,(R Z4280 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5431 u32 32) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z6842 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57),Z4628⟩⟩,⟨⟨⟨Z285,(R Z4871 u76 76),Z285,Z285⟩,⟨(R u120 Z1223 120),(R Z5611 u32 32),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2249 48),Z7083,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3633⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5023,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5777 u60 60),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2538 121),Z7493,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z703 u94 94),(R (R Z5327 u32 32) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1893,(R (R Z6760 u4 4) u68 68),Z1893,Z1893⟩,(R u126 Z2816 126),Z4340⟩,⟨⟨(R u20 Z981 20),(R (R Z5452 u60 60) u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u120 Z2072 120),(R (R Z6870 u4 4) u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4794 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R Z5512 u32 32),Z1073,Z1073⟩,⟨(R (R Z2162 u46 46) u58 58),Z6914,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z4940 u90 90) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5655 u100 100),Z1341,Z1341⟩,⟨Z2326,Z7173,Z2326,Z2326⟩,Z3716⟩,⟨⟨Z549,(R (R Z5206 u60 60) u90 90),Z549,Z549⟩,⟨(R u65 Z1701 65),(R (R Z5970 u4 4) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7548,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4056⟩,⟨⟨Z787,(R (R Z5359 u90 90) u100 100),Z787,Z787⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6796 u4 4) u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4821 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5549 u60 60),Z1115,Z1115⟩,⟨Z2194,Z6955,Z2194,Z2194⟩,Z3512⟩,⟨⟨(R u71 Z362 71),Z4970,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1394,(R Z5682 u100 100),Z1394,Z1394⟩,⟨(R Z2396 u112 112),Z7267,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3783⟩,⟨⟨Z626,(R Z5247 u100 100),Z626,Z626⟩,⟨Z1758,(R (R Z6719 u4 4) u68 68),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7661,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4216⟩,⟨⟨(R u65 Z851 65),(R Z5391 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R (R Z6819 u4 4) u68 68),Z1972,Z1972⟩,(R u121 Z2956 121),(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4847 u60 60) u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5593 u32 32) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z7038,Z2233,Z2233⟩,Z3572⟩,⟨⟨(R u65 Z428 65),(R Z4997 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1484 95),(R Z5730 u60 60),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7347,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3837⟩,⟨⟨Z663,(R Z5301 u60 60),Z663,Z663⟩,⟨(R Z1814 u100 100),(R (R Z6743 u4 4) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2767 u125 125),Z7799,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4300 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5435 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z6847 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3055 121) 127),Z4674⟩⟩,⟨⟨⟨Z289,(R Z4878 u76 76),Z289,Z289⟩,⟨Z1235,(R Z5619 u32 32),Z1235,Z1235⟩,⟨Z2257,Z7089,Z2257,Z2257⟩,Z3653⟩,⟨⟨(R Z491 u90 90),Z5030,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5791,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2547 121),Z7504,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5338 u60 60) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,(R (R Z6769 u4 4) u68 68),Z1902,Z1902⟩,(R Z2848 u56 56),Z4356⟩,⟨⟨Z1023,Z5465,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R Z6875 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4768 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4779 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,Z5473,Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341⟩,⟨⟨Z295,(R Z4894 u76 76),Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5627 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7104,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3671⟩,⟨⟨Z515,(R Z5045 u60 60),Z515,Z515⟩,⟨Z1649,(R Z5809 u60 60),Z1649,Z1649⟩,⟨Z2560,Z7515,Z2560,Z2560⟩,(R Z4006 u76 76)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5344 u32 32) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1919,(R (R Z6780 u4 4) u68 68),Z1919,Z1919⟩,(R u120 Z2854 120),(R Z4416 u60 60)⟩⟩,⟨⟨⟨Z35,(R (R Z4801 u76 76) u100 100),Z35,Z35⟩,⟨Z1079,(R (R Z5519 u32 32) u60 60),Z1079,Z1079⟩,⟨Z2169,Z6924,Z2169,Z2169⟩,Z3437⟩,⟨⟨(R u71 Z330 71),(R Z4947 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1365,(R Z5663 u100 100),Z1365,Z1365⟩,⟨(R Z2342 u125 125),Z7195,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3737⟩,⟨⟨Z558,(R Z5222 u32 32),Z558,Z558⟩,⟨Z1723,(R (R Z6010 u4 4) u68 68),Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z7605,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4080⟩,⟨⟨(R Z808 u112 112),(R (R Z5371 u60 60) u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1955,(R (R Z6802 u4 4) u68 68),Z1955,Z1955⟩,(R (R u120 Z2928 120) u128 128),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4829 u32 32) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5564 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z6977,Z2212,Z2212⟩,Z3524⟩,⟨⟨(R u71 Z370 71),(R Z4981 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,(R (R Z5696 u60 60) u100 100),Z1427,Z1427⟩,⟨(R u48 Z2406 48),Z7295,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3801⟩,⟨⟨Z641,(R Z5253 u100 100),Z641,Z641⟩,⟨Z1763,(R (R Z6727 u4 4) u68 68),Z1763,Z1763⟩,⟨Z2719,Z7694,Z2719,Z2719⟩,Z4240⟩,⟨⟨Z864,(R (R Z5406 u60 60) u90 90),Z864,Z864⟩,⟨Z1977,(R (R Z6832 u4 4) u68 68),Z1977,Z1977⟩,(R (R u121 Z2964 121) u125 125),Z4570⟩⟩,⟨⟨⟨Z264,(R Z4860 u76 76),Z264,Z264⟩,⟨(R u71 Z1174 71),(R Z5600 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2240,Z7058,Z2240,Z2240⟩,Z3591⟩,⟨⟨Z452,Z5012,Z452,Z452⟩,⟨(R u95 Z1581 95),Z5755,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7446,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3868⟩,⟨⟨Z689,(R Z5316 u90 90),Z689,Z689⟩,⟨Z1820,(R (R Z6751 u4 4) u68 68),Z1820,Z1820⟩,(R u126 Z2803 126),(R Z4324 u100 100)⟩,⟨⟨(R Z966 u84 84),(R Z5443 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z6860 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3060 121),(R Z4716 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4786 u32 32) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,Z5482,Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u7 Z317 7),(R Z4924 u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R Z5639 u32 32),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2310,Z7120,Z2310,Z2310⟩,Z3679⟩,⟨⟨Z538,(R Z5193 u90 90),Z538,Z538⟩,⟨(R u1 Z1672 1),(R Z5830 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7523,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4016 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5350 u32 32) u60 60) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1923,(R (R Z6786 u4 4) u68 68),Z1923,Z1923⟩,(R u127 (R u120 Z2860 120) 127),(R Z4446 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4805 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5524 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2180,Z6934,Z2180,Z2180⟩,Z3454⟩,⟨⟨Z334,(R Z4954 u100 100),Z334,Z334⟩,⟨(R u95 Z1372 95),(R Z5668 u100 100),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2347 u125 125),Z7204,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3756⟩,⟨⟨Z569,(R Z5237 u32 32),Z569,Z569⟩,⟨Z1734,Z6386,Z1734,Z1734⟩,⟨(R u116 Z2643 116),Z7623,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4100⟩,⟨⟨(R u1 Z817 1),(R Z5377 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,(R (R Z6810 u4 4) u68 68),Z1961,Z1961⟩,(R u57 Z2947 57),(R (R Z4507 u60 60) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4834 u32 32) u76 76),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5579 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2221,Z6995,Z2221,Z2221⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R Z4987 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5708,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2441 127),Z7307,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3808⟩,⟨⟨Z649,Z5272,Z649,Z649⟩,⟨Z1770,(R (R Z6734 u4 4) u68 68),Z1770,Z1770⟩,⟨(R (R Z2743 u54 54) u61 61),Z7744,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4260 u90 90)⟩,⟨⟨Z882,(R Z5419 u100 100),Z882,Z882⟩,⟨(R u7 Z1990 7),(R (R Z6838 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018,(R Z4584 u60 60)⟩⟩,⟨⟨⟨Z269,(R (R Z4866 u60 60) u76 76),Z269,Z269⟩,⟨(R u120 Z1212 120),(R (R Z5606 u32 32) u60 60),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,Z7074,Z2244,Z2244⟩,Z3596⟩,⟨⟨Z462,Z5017,Z462,Z462⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5766 u60 60),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u57 Z2512 57),Z7470,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3931⟩,⟨⟨(R Z699 u94 94),(R Z5322 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z6757 u4 4) u68 68),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u126 (R u120 Z2812 120) 126),Z4332⟩,⟨⟨(R u20 Z971 20),(R Z5448 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u48 Z2041 48),(R (R Z6865 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u126 Z3204 126),(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4790 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,(R Z5504 u60 60),Z1067,Z1067⟩,⟨(R (R Z2157 u46 46) u58 58),Z6905,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u71 Z321 71),(R Z4935 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u58 58),(R (R Z5648 u32 32) u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2322,Z7158,Z2322,Z2322⟩,Z3712⟩,⟨⟨(R Z544 u76 76),(R Z5200 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5864 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z7528,Z2596,Z2596⟩,(R Z4036 u76 76)⟩,⟨⟨Z758,(R (R Z5355 u90 90) u100 100),Z758,Z758⟩,⟨Z1931,(R (R Z6793 u4 4) u68 68),Z1931,Z1931⟩,(R u127 Z2868 127),(R (R Z4462 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4813 u32 32) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z5530 u60 60) u100 100),Z1106,Z1106⟩,⟨Z2187,Z6946,Z2187,Z2187⟩,Z3470⟩,⟨⟨(R u7 Z342 7),(R Z4964 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1379 95),(R Z5676 u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2391 126),Z7227,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3778⟩,⟨⟨Z609,(R Z5242 u32 32),Z609,Z609⟩,⟨Z1755,(R (R Z6715 u4 4) u68 68),Z1755,Z1755⟩,⟨(R u116 Z2649 116),Z7639,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4200⟩,⟨⟨(R u65 Z845 65),(R Z5385 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R (R Z6814 u4 4) u68 68),Z1968,Z1968⟩,(R u121 Z2952 121),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4840 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5589 u32 32) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,Z7011,Z2225,Z2225⟩,Z3568⟩,⟨⟨(R u65 Z422 65),(R Z4993 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5723 u60 60),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2449 u112 112),Z7337,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3830⟩,⟨⟨Z653,Z5286,Z653,Z653⟩,⟨Z1791,(R (R Z6740 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2758,Z7763,Z2758,Z2758⟩,(R Z4284 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5432 u32 32),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z6843 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3045 121) 127),Z4632⟩⟩,⟨⟨⟨Z286,(R Z4872 u76 76),Z286,Z286⟩,⟨(R u120 Z1224 120),(R Z5612 u32 32),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2251,Z7084,Z2251,Z2251⟩,Z3644⟩,⟨⟨(R Z488 u76 76),Z5024,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5781 u60 60),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2541 121),Z7496,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z704 u94 94),(R (R Z5328 u90 90) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1894,(R (R Z6761 u4 4) u68 68),Z1894,Z1894⟩,(R u126 Z2818 126),Z4346⟩,⟨⟨(R (R u20 (R Z993 u4 4) 20) u52 52),Z5454,(R (R u20 (R Z993 u4 4) 20) u52 52),(R (R u20 (R Z993 u4 4) 20) u52 52)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z6871 u4 4) u68 68),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u127 (R u95 Z3255 95) 127),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4795 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R Z5513 u32 32),Z1074,Z1074⟩,⟨Z2163,Z6918,Z2163,Z2163⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z4942 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1349,(R Z5657 u100 100),Z1349,Z1349⟩,⟨Z2330,Z7174,Z2330,Z2330⟩,Z3718⟩,⟨⟨Z550,(R Z5209 u32 32),Z550,Z550⟩,⟨(R u65 Z1703 65),(R (R Z5990 u4 4) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z7553,Z2611,Z2611⟩,(R Z4060 u90 90)⟩,⟨⟨Z798,(R (R (R Z5361 u60 60) u90 90) u100 100),Z798,Z798⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6798 u4 4) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u120 Z2914 120),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4824 u60 60) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1118,Z5553,Z1118,Z1118⟩,⟨Z2198,Z6963,Z2198,Z2198⟩,Z3515⟩,⟨⟨(R u71 Z363 71),Z4973,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1396 20),(R Z5683 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3784⟩,⟨⟨Z629,(R Z5248 u100 100),Z629,Z629⟩,⟨(R Z1759 u100 100),(R (R Z6720 u4 4) u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2694 116),Z7662,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4220⟩,⟨⟨(R u65 Z853 65),(R Z5392 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,(R (R Z6822 u4 4) u68 68),Z1973,Z1973⟩,(R u121 Z2957 121),Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5594 u32 32) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,Z7053,Z2236,Z2236⟩,Z3574⟩,⟨⟨(R u65 Z430 65),(R Z4998 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1485 95),Z5738,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u48 Z2463 48),Z7359,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3840⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5305 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),(R (R Z6744 u4 4) u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2769 u125 125),Z7803,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5437 u32 32),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z6856 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3056 121) 127),Z4676⟩⟩,⟨⟨⟨Z290,(R (R Z4881 u60 60) u76 76),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z5620 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2260 48),Z7090,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3658⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5031,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1600 95),(R Z5794 u60 60),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2548 121),Z7505,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5340 u32 32) u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,(R (R Z6771 u4 4) u68 68),Z1905,Z1905⟩,(R (R Z2849 u56 56) u63 63),(R Z4364 u60 60)⟩,⟨⟨Z1025,Z5467,Z1025,Z1025⟩,⟨(R u57 Z2095 57),(R (R Z6878 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,(R (R Z4771 u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4782 u60 60) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1050,Z5475,Z1050,Z1050⟩,⟨(R u121 Z2121 121),Z6891,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨Z296,(R (R Z4896 u60 60) u76 76),Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5628 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7107,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3674⟩,⟨⟨Z519,Z5047,Z519,Z519⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5812 u60 60),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7516,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5346 u32 32) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1920,(R (R Z6782 u4 4) u68 68),Z1920,Z1920⟩,(R u120 Z2855 120),(R (R Z4422 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4802 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5521 u100 100),Z1082,Z1082⟩,⟨Z2173,Z6928,Z2173,Z2173⟩,Z3441⟩,⟨⟨(R u71 Z331 71),(R Z4948 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u31 31),(R Z5664 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2344 u125 125),Z7196,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3738⟩,⟨⟨Z559,(R Z5233 u60 60),Z559,Z559⟩,⟨Z1724,(R (R Z6014 u4 4) u68 68),Z1724,Z1724⟩,⟨(R Z2637 u52 52),Z7606,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4084⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5373 u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1956,(R (R Z6806 u4 4) u68 68),Z1956,Z1956⟩,(R u57 Z2941 57),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4830 u32 32) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),Z5572,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2216,Z6978,Z2216,Z2216⟩,Z3527⟩,⟨⟨(R Z386 u68 68),(R Z4983 u32 32),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5698 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2438,Z7297,Z2438,Z2438⟩,Z3803⟩,⟨⟨Z644,(R Z5254 u100 100),Z644,Z644⟩,⟨(R Z1764 u100 100),(R (R Z6731 u4 4) u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z7696,Z2735,Z2735⟩,(R Z4248 u60 60)⟩,⟨⟨(R u20 Z875 20),(R Z5408 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1984 7),(R (R Z6833 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126),Z4572⟩⟩,⟨⟨⟨Z266,(R Z4862 u76 76),Z266,Z266⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5602 u32 32),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2241,Z7068,Z2241,Z2241⟩,Z3593⟩,⟨⟨Z453,Z5013,Z453,Z453⟩,⟨(R u95 Z1582 95),Z5756,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7449,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3875⟩,⟨⟨Z691,(R Z5317 u90 90),Z691,Z691⟩,⟨Z1823,(R (R Z6753 u4 4) u68 68),Z1823,Z1823⟩,(R u126 Z2806 126),Z4326⟩,⟨⟨(R Z967 u84 84),(R Z5444 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z6862 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z3106 116),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R Z5486 u60 60),Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R Z4925 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1302,(R (R Z5641 u32 32) u60 60),Z1302,Z1302⟩,⟨(R (R Z2316 u46 46) u61 61),Z7123,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R Z540 u76 76),(R (R Z5195 u32 32) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5833 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7524,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5352 u90 90) u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1924,(R (R Z6787 u4 4) u68 68),Z1924,Z1924⟩,(R u127 Z2862 127),(R Z4448 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4807 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5526 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2183,Z6936,Z2183,Z2183⟩,Z3456⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1373 95),(R (R Z5670 u60 60) u100 100),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2380 126),Z7207,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3763⟩,⟨⟨(R Z572 u4 4),(R Z5238 u32 32),(R Z572 u4 4),(R Z572 u4 4)⟩,⟨Z1743,Z6478,Z1743,Z1743⟩,⟨(R u116 Z2645 116),Z7633,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4108⟩,⟨⟨(R u1 Z823 1),(R Z5378 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R (R Z6811 u4 4) u68 68),Z1963,Z1963⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4508 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4836 u32 32) u60 60) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5582 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z6996,Z2222,Z2222⟩,Z3563⟩,⟨⟨(R u65 Z415 65),(R (R Z4989 u32 32) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5712,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2443 127),Z7308,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3809⟩,⟨⟨Z650,(R Z5275 u60 60),Z650,Z650⟩,⟨Z1771,(R (R Z6735 u4 4) u68 68),Z1771,Z1771⟩,⟨(R (R Z2744 u54 54) u61 61),Z7750,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4262 u32 32) u90 90)⟩,⟨⟨Z897,Z5420,Z897,Z897⟩,⟨(R u7 Z1993 7),(R (R Z6840 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57),Z4592⟩⟩,⟨⟨⟨Z270,(R Z4868 u76 76),Z270,Z270⟩,⟨(R u120 Z1217 120),(R Z5608 u32 32),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2246,Z7077,Z2246,Z2246⟩,Z3613⟩,⟨⟨Z473,(R Z5019 u60 60),Z473,Z473⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5774,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 Z2518 57),Z7489,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3942⟩,⟨⟨(R Z701 u94 94),(R Z5323 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1871,(R (R Z6758 u4 4) u68 68),Z1871,Z1871⟩,(R u126 (R u120 Z2813 120) 126),Z4334⟩,⟨⟨(R u20 Z972 20),(R Z5449 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u48 Z2048 48),(R (R Z6868 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u126 Z3205 126),(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4791 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5509 u32 32) u100 100),Z1070,Z1070⟩,⟨(R (R Z2159 u46 46) u58 58),Z6906,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z4937 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5653 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2323,Z7163,Z2323,Z2323⟩,Z3713⟩,⟨⟨Z545,(R Z5203 u90 90),Z545,Z545⟩,⟨(R u65 Z1698 65),(R (R Z5958 u4 4) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),Z7530,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R u48 Z771 48),(R (R Z5357 u90 90) u100 100),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1937,(R (R Z6794 u4 4) u68 68),Z1937,Z1937⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4464 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4814 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5537,Z1108,Z1108⟩,⟨Z2188,Z6951,Z2188,Z2188⟩,Z3501⟩,⟨⟨(R u7 Z343 7),(R Z4966 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1386 95),(R (R Z5678 u60 60) u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u126 Z2393 126),Z7228,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3780⟩,⟨⟨Z620,(R Z5243 u32 32),Z620,Z620⟩,⟨Z1756,(R (R Z6716 u4 4) u68 68),Z1756,Z1756⟩,⟨Z2651,Z7648,Z2651,Z2651⟩,(R Z4208 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z5386 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,(R (R Z6817 u4 4) u68 68),Z1969,Z1969⟩,(R u121 Z2953 121),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4843 u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5590 u32 32) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,Z7012,Z2226,Z2226⟩,Z3569⟩,⟨⟨(R u65 Z424 65),(R Z4994 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5726,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2459 48),Z7338,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3833⟩,⟨⟨Z654,Z5288,Z654,Z654⟩,⟨Z1805,(R (R Z6741 u4 4) u68 68),Z1805,Z1805⟩,⟨Z2761,Z7765,Z2761,Z2761⟩,(R Z4292 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5433 u32 32),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z6844 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3047 121),Z4636⟩⟩,⟨⟨⟨Z287,(R (R Z4874 u60 60) u76 76),Z287,Z287⟩,⟨(R u120 Z1228 120),(R Z5613 u32 32),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2253 48),Z7085,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3645⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5025,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5784 u60 60),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2542 121),Z7497,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5335 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,(R (R Z6764 u4 4) u68 68),Z1899,Z1899⟩,Z2825,Z4348⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u52 52),Z5455,(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨Z2083,(R (R Z6873 u4 4) u68 68),Z2083,Z2083⟩,(R u127 (R u95 Z3256 95) 127),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4797 u60 60) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5515 u32 32),Z1075,Z1075⟩,⟨Z2164,Z6919,Z2164,Z2164⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R Z4943 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u31 31),(R Z5658 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2332,Z7176,Z2332,Z2332⟩,Z3719⟩,⟨⟨Z552,(R Z5210 u100 100),Z552,Z552⟩,⟨(R u65 Z1704 65),(R (R Z5998 u4 4) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7563,Z2613,Z2613⟩,Z4064⟩,⟨⟨(R Z805 u76 76),(R Z5365 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1951,(R (R Z6799 u4 4) u68 68),Z1951,Z1951⟩,(R u120 (R u116 Z2916 116) 120),(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4826 u32 32) u76 76) u100 100),Z88,Z88⟩,⟨Z1121,Z5554,Z1121,Z1121⟩,⟨Z2204,Z6968,Z2204,Z2204⟩,Z3519⟩,⟨⟨(R u71 Z364 71),Z4974,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1397,(R (R Z5685 u60 60) u100 100),Z1397,Z1397⟩,⟨(R u48 Z2402 48),Z7278,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3786⟩,⟨⟨Z631,(R Z5249 u100 100),Z631,Z631⟩,⟨(R Z1760 u100 100),(R (R Z6721 u4 4) u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7663,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4224⟩,⟨⟨(R u65 Z854 65),(R Z5393 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R (R Z6823 u4 4) u68 68),Z1974,Z1974⟩,(R u121 Z2961 121),Z4556⟩⟩,⟨⟨⟨Z247,(R Z4854 u76 76),Z247,Z247⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5596 u32 32) u60 60) u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2237,Z7054,Z2237,Z2237⟩,Z3577⟩,⟨⟨(R u65 Z431 65),(R (R Z5000 u60 60) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1487 95),(R Z5741 u60 60),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7372,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5308 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1816 u100 100),(R (R Z6748 u4 4) u68 68),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2770 u125 125),Z7808,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z5438 u32 32),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2018 71),(R (R Z6857 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4688 u60 60)⟩⟩,⟨⟨⟨Z292,(R Z4889 u76 76),Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z5621 u32 32),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,Z7091,Z2271,Z2271⟩,Z3661⟩,⟨⟨Z493,(R Z5034 u60 60),Z493,Z493⟩,⟨(R u95 Z1637 95),Z5802,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2550 121),Z7507,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5341 u32 32) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1908,(R (R Z6773 u4 4) u68 68),Z1908,Z1908⟩,(R (R Z2850 u56 56) u63 63),Z4400⟩,⟨⟨Z1028,Z5468,Z1028,Z1028⟩,⟨(R u121 Z2112 121),(R (R Z6880 u4 4) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321,(R (R Z4772 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4784 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z5476,Z1051,Z1051⟩,⟨(R u121 Z2123 121),Z6893,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨Z297,(R (R Z4899 u60 60) u76 76),Z297,Z297⟩,⟨(R u121 Z1279 121),(R (R Z5630 u32 32) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7110,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3675⟩,⟨⟨Z532,(R Z5049 u60 60),Z532,Z532⟩,⟨(R u1 Z1663 1),(R Z5826 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7517,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5347 u32 32) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1921,(R (R Z6783 u4 4) u68 68),Z1921,Z1921⟩,(R u127 (R u120 Z2856 120) 127),(R Z4432 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4803 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5522 u100 100),Z1088,Z1088⟩,⟨Z2175,Z6929,Z2175,Z2175⟩,Z3446⟩,⟨⟨(R u71 Z332 71),(R (R Z4950 u60 60) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1368 95),(R Z5666 u100 100),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2345 u125 125),Z7198,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3739⟩,⟨⟨Z562,(R (R Z5235 u32 32) u100 100),Z562,Z562⟩,⟨Z1726,Z6354,Z1726,Z1726⟩,⟨(R u116 Z2640 116),Z7607,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4088⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5374 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1957,(R (R Z6807 u4 4) u68 68),Z1957,Z1957⟩,(R u57 Z2945 57),(R (R Z4505 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4832 u32 32) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),Z5573,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2217,Z6988,Z2217,Z2217⟩,Z3531⟩,⟨⟨(R u1 Z389 1),(R Z4985 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5700 u60 60) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2439 127),Z7299,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3805⟩,⟨⟨Z646,(R (R Z5256 u60 60) u100 100),Z646,Z646⟩,⟨Z1765,(R (R Z6732 u4 4) u68 68),Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z7742,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u20 Z877 20),(R (R Z5410 u60 60) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1986 7),(R (R Z6834 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4576⟩⟩,⟨⟨⟨Z267,(R Z4863 u76 76),Z267,Z267⟩,⟨Z1182,(R Z5603 u32 32),Z1182,Z1182⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,Z3594⟩,⟨⟨Z456,Z5015,Z456,Z456⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5759 u60 60),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2507,Z7452,Z2507,Z2507⟩,Z3881⟩,⟨⟨Z693,(R Z5318 u90 90),Z693,Z693⟩,⟨Z1829,(R (R Z6754 u4 4) u68 68),Z1829,Z1829⟩,(R u126 Z2807 126),Z4328⟩,⟨⟨(R Z968 u84 84),(R Z5445 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,(R (R Z6863 u4 4) u68 68),Z2030,Z2030⟩,(R u116 Z3117 116),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4788 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,(R Z5497 u60 60),Z1058,Z1058⟩,⟨Z2131,Z6902,Z2131,Z2131⟩,Z3384⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5643 u32 32),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7146,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R Z541 u76 76),(R (R Z5196 u90 90) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5855 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),Z7525,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5353 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1925,(R (R Z6788 u4 4) u68 68),Z1925,Z1925⟩,(R u127 Z2865 127),(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4808 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5527 u100 100),Z1103,Z1103⟩,⟨Z2185,Z6938,Z2185,Z2185⟩,Z3458⟩,⟨⟨(R u7 Z337 7),Z4957,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1374 95),(R Z5672 u100 100),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u126 Z2382 126),Z7209,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3775⟩,⟨⟨Z599,(R Z5239 u32 32),Z599,Z599⟩,⟨Z1744,(R (R Z6713 u4 4) u68 68),Z1744,Z1744⟩,⟨(R u116 Z2646 116),Z7635,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u65 Z840 65),(R (R Z5380 u60 60) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R (R Z6812 u4 4) u68 68),Z1965,Z1965⟩,(R u121 Z2949 121),Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4838 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5587 u32 32) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2223,Z6997,Z2223,Z2223⟩,Z3564⟩,⟨⟨(R u65 Z418 65),(R Z4991 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5715 u60 60),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2444 127),Z7317,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3823⟩,⟨⟨Z651,Z5280,Z651,Z651⟩,⟨Z1773,(R (R Z6737 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2748,Z7754,Z2748,Z2748⟩,(R Z4276 u90 90)⟩,⟨⟨Z909,(R Z5429 u60 60),Z909,Z909⟩,⟨(R u7 Z1995 7),(R (R Z6841 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57),Z4602⟩⟩,⟨⟨⟨Z271,(R Z4870 u76 76),Z271,Z271⟩,⟨Z1222,(R Z5609 u32 32),Z1222,Z1222⟩,⟨(R u48 Z2247 48),Z7078,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3620⟩,⟨⟨Z484,Z5021,Z484,Z484⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5775,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u121 Z2535 121),Z7491,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z702 u94 94),(R (R Z5325 u60 60) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1879,(R (R Z6759 u4 4) u68 68),Z1879,Z1879⟩,(R u126 Z2815 126),Z4336⟩,⟨⟨(R u20 Z975 20),(R Z5450 u100 100),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u120 Z2059 120),(R (R Z6869 u4 4) u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3207 126),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4793 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5510 u32 32),Z1072,Z1072⟩,⟨(R (R Z2161 u46 46) u58 58),Z6909,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z4939 u32 32) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5654 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2325,Z7167,Z2325,Z2325⟩,Z3715⟩,⟨⟨Z547,(R Z5204 u90 90),Z547,Z547⟩,⟨(R u65 Z1700 65),(R (R Z5962 u4 4) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),Z7541,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨(R Z779 u32 32),(R (R Z5358 u90 90) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6795 u4 4) u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4820 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5540 u60 60),Z1114,Z1114⟩,⟨Z2189,Z6952,Z2189,Z2189⟩,Z3509⟩,⟨⟨(R u7 Z344 7),Z4969,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5681 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z7253,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782⟩,⟨⟨Z621,(R (R Z5245 u32 32) u60 60),Z621,Z621⟩,⟨Z1757,(R (R Z6717 u4 4) u68 68),Z1757,Z1757⟩,⟨Z2665,Z7649,Z2665,Z2665⟩,Z4212⟩,⟨⟨(R u65 Z849 65),(R (R Z5388 u60 60) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R (R Z6818 u4 4) u68 68),Z1971,Z1971⟩,(R u121 Z2955 121),Z4540⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4845 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5592 u32 32) u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2228,Z7037,Z2228,Z2228⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R Z4996 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5727,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2461 48),Z7340,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3835⟩,⟨⟨Z657,(R Z5290 u60 60),Z657,Z657⟩,⟨(R Z1813 u100 100),(R (R Z6742 u4 4) u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2766 u125 125),Z7798,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4298 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5434 u32 32),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R (R Z6845 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121),(R Z4644 u60 60)⟩⟩,⟨⟨⟨Z288,(R Z4877 u76 76),Z288,Z288⟩,⟨(R Z1229 u84 84),(R (R Z5615 u32 32) u60 60),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2255 48),Z7087,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3651⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5027 u60 60),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5790,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2544 121),Z7502,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5336 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1900,(R (R Z6765 u4 4) u68 68),Z1900,Z1900⟩,Z2837,Z4350⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R Z5462 u60 60),(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,⟨(R u57 Z2086 57),(R (R Z6874 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u95 Z3257 95) 127),(R (R Z4749 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4799 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5516 u32 32),Z1076,Z1076⟩,⟨Z2166,Z6920,Z2166,Z2166⟩,Z3427⟩,⟨⟨(R u71 Z328 71),(R Z4944 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u31 31),(R Z5659 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2334,Z7185,Z2334,Z2334⟩,Z3722⟩,⟨⟨Z553,Z5216,Z553,Z553⟩,⟨Z1706,(R (R Z6002 u4 4) u68 68),Z1706,Z1706⟩,⟨Z2632,Z7570,Z2632,Z2632⟩,Z4068⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5368 u90 90),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1952,(R (R Z6800 u4 4) u68 68),Z1952,Z1952⟩,(R u120 (R u116 Z2917 116) 120),(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4827 u32 32) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5555,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z6972,Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u71 Z368 71),(R (R Z4979 u32 32) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1402 20),(R Z5693 u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2403 48),Z7293,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3787⟩,⟨⟨Z632,(R Z5250 u100 100),Z632,Z632⟩,⟨(R Z1761 u100 100),(R (R Z6724 u4 4) u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7691,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4232⟩,⟨⟨(R u65 Z856 65),(R (R Z5395 u60 60) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R (R Z6829 u4 4) u68 68),Z1975,Z1975⟩,(R u121 Z2962 121),Z4560⟩⟩,⟨⟨⟨Z261,(R (R Z4857 u60 60) u76 76),Z261,Z261⟩,⟨(R u71 Z1171 71),(R Z5598 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,Z7055,Z2238,Z2238⟩,Z3578⟩,⟨⟨Z436,Z5004,Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5745 u60 60),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7401,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3861⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5314 u32 32) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1817,(R (R Z6749 u4 4) u68 68),Z1817,Z1817⟩,⟨(R Z2771 u125 125),Z7823,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4316⟩,⟨⟨Z943,(R Z5439 u32 32),Z943,Z943⟩,⟨(R u71 Z2019 71),(R (R Z6858 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121),(R Z4702 u60 60)⟩⟩,⟨⟨⟨Z293,(R Z4890 u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),(R (R Z5623 u32 32) u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7102,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3663⟩,⟨⟨Z503,Z5042,Z503,Z503⟩,⟨(R u95 Z1638 95),(R Z5805 u60 60),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2551 121),Z7508,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5342 u32 32) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1911,(R (R Z6775 u4 4) u68 68),Z1911,Z1911⟩,(R u120 Z2852 120),Z4404⟩,⟨⟨Z1032,Z5469,Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6884,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,(R Z4774 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27616 ok27616)
