import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s29102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963853892201398296) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 1053947876390813760) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778560579) (lf 1117012567778066504) (lf 6778560579) (lf 6778560579)) (node (lf 62129856929839) (lf 999887084515262496) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293082253) (lf 123157516566539) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 8486403088396713525292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 675614715459846152) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 999900284157935664) (lf 25233924214) (lf 25233924214))) (node (node (lf 1482905) (lf 125359359090788) (lf 1482905) (lf 1482905)) (node (lf 3691421747) (lf 1035951071677956148) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 8191291192222633558024) (lf 2040009) (lf 2040009)) (lf 3408153)) (node (node (lf 4228128799) (lf 981894680130682904) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 123158187737146) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 7453277321781414592534) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 1204363) (lf 117658214293590) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 15034171548) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1035951073959657558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 936849888569327652) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 15032860683) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 9150620983040286703660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 8191075019440519381000) (lf 14966972619) (lf 14966972619)) (node (lf 16577716415) (lf 122058139484228) (lf 16577716415) (lf 16577716415))) (node (node (lf 118209782145171) (lf 1080992560946429963) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622771) (lf 123157516599350) (lf 12416622771) (lf 12416622771)) (node (lf 123710025195679) (lf 828752500785184780) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 14966579351) (lf 8486529178191163850776) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211743) (lf 136354072559674) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805726941351) (lf 8191246163922941165590) (lf 135805726941351) (lf 135805726941351)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 123156846141484) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1117021360918298730) (lf 11879620745) (lf 11879620745)) (node (lf 1477224663142137864) (lf 1080989269525135460) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177937) (lf 936849888703545382) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288604689) (lf 963880280480464968) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1026919677798334516) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670280) (lf 765686708007419912) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3162371) (lf 936857579513495620) (lf 3162371) (lf 3162371))) (node (node (lf 88520954929289) (lf 981879286967664664) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 1008916279908171830) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206689) (lf 891789696731480076) (lf 15101206689) (lf 15101206689)) (lf 3309873)) (node (node (lf 123705863938193) (lf 98966515957812) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028272) (lf 8633977051981774651456) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974473) (lf 7305676349792728727578) (lf 1974473) (lf 1974473)) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 119858848129076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 8486322023603420708908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 5534653800828964536328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 936849888971980842) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1035945571368353878) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 8633977045384704884788) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 1071957875511640072) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449)) (node (node (lf 120407060603027) (lf 7896026202248525037592) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 1026943872557416502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 6272631657866327261206) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 6644097059) (lf 1053942378832674870) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595545760) (lf 1053965470992777280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129207851638955) (lf 747685503637438496) (lf 129207851638955) (lf 129207851638955)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 123155503054859) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 119860190478408) (lf 12148056227) (lf 12148056227)) (node (lf 43435608825923) (lf 1080987069293920328) (lf 43435608825923) (lf 43435608825923)) (node (lf 61030076833839) (lf 8191246169420499304480) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774698310208405636) (lf 1035927976698888203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 8412679162496524402732) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8191029983444245594120) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 936845484885573680) (lf 2040055) (lf 2040055))) (node (node (lf 810733705035399300) (lf 128657893703691) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3959840787) (lf 8486529193584326639668) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867253129368) (lf 6272568601973985820684) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3244315)) (node (node (lf 6375596059) (lf 9150485864056349065240) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 1026930672914726970) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65427854647335) (lf 909828289865531414) (lf 65427854647335) (lf 65427854647335)) (lf 3244369))) (node (node (node (lf 1597587) (lf 15033663499) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 131956026343536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 8855464093750886432854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723713616) (lf 936838887815807012) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433759) (lf 126450682773515) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 7379517383576880857140) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 7305649318299359805448) (lf 16040845519) (lf 16040845519)) (node (lf 140753998954686) (lf 999907981276201030) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 7896026202252887867526) (lf 819740904289386520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622757) (lf 1080963973643714614) (lf 12416622757) (lf 12416622757)) (node (lf 14967070935) (lf 7453232280287582666764) (lf 14967070935) (lf 14967070935)) (lf 3162411)) (node (node (lf 35736342749209) (lf 9150638986443679940632) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732417495893667069982) (lf 131956428636218) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023753) (lf 8781587010278994346006) (lf 15504023753) (lf 15504023753)) (lf 3539301))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 188423) (lf 188423)) (node (lf 1351817) (lf 7896017206044386557996) (lf 1351817) (lf 1351817)) (node (lf 1646791) (lf 1080992568060018794) (lf 1646791) (lf 1646791)) (node (lf 16174948529) (lf 891803990382641190) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805715085) (lf 123158725189704) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 7379562419573154644020) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 828759097586614280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293443) (lf 1071971067906097220) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 9150359763266782461976) (lf 1319065) (lf 1319065)) (node (lf 135802102669463) (lf 8855337975369133785142) (lf 135802102669463) (lf 135802102669463)) (node (lf 1859683) (lf 7453376395475658784780) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 123708011454609) (lf 119858848301108) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 1008923977160769600) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 7305703371390492999706) (lf 61030076604459) (lf 61030076604459)) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 123157383045172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 963864884029112364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058124478159274122) (lf 828739306377019400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 891806189405896746) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269907) (lf 15034171531) (lf 1269907) (lf 1269907)) (node (lf 132504104607919) (lf 1008923976355463220) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430036119) (lf 891787497708224520) (lf 14430036119) (lf 14430036119)) (lf 3244301)) (node (node (lf 981871590588432522) (lf 9150404799263056248856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288719513) (lf 1117015865104990262) (lf 106115288719513) (lf 106115288719513)) (node (lf 8634112179769926238370) (lf 7674584207470803320854) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375425)) (node (node (lf 11476983971) (lf 117658213859386) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8634112159970596012096) (lf 1597507) (lf 1597507)) (node (lf 1062978719843958954) (lf 7305676353091263610912) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1053925884748972056) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 1053952274437324872) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 9150639012831959007304) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090831) (lf 828753601907441700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044590002182) (lf 109960223064122) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 1035947772606201900) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 7453178234893030866952) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 7674755358550294872112) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 136354475335800) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 7305586270103599759372) (lf 122060489179290) (lf 122060489179290)) (lf 3211553)) (node (node (lf 10805829787) (lf 8855401009271242670104) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 123159664312378) (lf 12953559197) (lf 12953559197)) (node (lf 16040911075) (lf 7453340372176197894166) (lf 16040911075) (lf 16040911075)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 136349911933048) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 128657894113386) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 9150639020528540401750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792661942320) (lf 7453250308979743342630) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187857) (lf 900825483422728203) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 8412535051706494795828) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 6494001586253917896712) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105585) (lf 1071967774337515594) (lf 2105585) (lf 2105585))) (node (node (lf 18143619768329) (lf 123155772538904) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 981890284097372214) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038159) (lf 828759097855049740) (lf 14967038159) (lf 14967038159)) (lf 3309867)) (node (node (lf 1297071879269629968) (lf 900814493943660588) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953575607) (lf 1080989262411497530) (lf 12953575607) (lf 12953575607)) (node (lf 16711999689) (lf 7453223280784909303834) (lf 16711999689) (lf 16711999689)) (lf 3359083))) (node (node (node (lf 1237127) (lf 98959939239947) (lf 1237127) (lf 1237127)) (node (lf 1515657) (lf 8855247897879028072492) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 1080990369439416422) (lf 14027399305) (lf 14027399305)) (node (lf 811091) (lf 7453376409769309945894) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1080973871060746312) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 8412580087702768582708) (lf 62126769446959) (lf 62126769446959)) (node (lf 1522263958621798418) (lf 7674638242969750470664) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3482023) (lf 8191291226307494019142) (lf 3482023) (lf 3482023))) (node (node (lf 12416458905) (lf 7896017195049270280216) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 8486466144289054965814) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806307) (lf 8781559983183671934988) (lf 6778806307) (lf 6778806307)) (lf 3424567)) (node (node (lf 8265006124671624773776) (lf 1080962877085319220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744801) (lf 123159933616192) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630361895557480490) (lf 7453340374375221149722) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091))) (node (node (node (lf 352267) (lf 1080962874132037643) (lf 352267) (lf 352267)) (node (lf 1053937981793255562) (lf 1116987273641410604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 614469) (lf 7674476113383164837896) (lf 614469) (lf 614469)) (node (lf 16712130791) (lf 7674737340853250474026) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 128657491288170) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8855401024664405458996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843415) (lf 1071931485487398920) (lf 1843415) (lf 1843415)) (lf 3244303)) (node (node (lf 10805813389) (lf 1026904284635545624) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 8634112154473037873206) (lf 12953526453) (lf 12953526453)) (node (lf 1603336999258325028) (lf 7453232285785140805654) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522881)) (node (node (lf 15235113123) (lf 126454307012666) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 8412679177889687191624) (lf 5570617411) (lf 5570617411)) (node (lf 15906726061) (lf 101165807730720) (lf 15906726061) (lf 15906726061)) (lf 15033491467)))) (node (node (node (node (lf 1597573) (lf 100066028249142) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 123159664885846) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1035947775424774230) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 7453250307880231714852) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433745) (lf 14630838330) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 1080987067414872108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 720650711733633032) (lf 14027448519) (lf 14027448519)) (node (lf 17248936127) (lf 999903583229689918) (lf 17248936127) (lf 17248936127))) (node (node (lf 84023517438318590189256710) (lf 1053967664244621323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 9150666023434607001652) (lf 169328347856932) (lf 169328347856932)) (node (lf 192420910841886) (lf 828747003226963980) (lf 192420910841886) (lf 192420910841886)) (lf 3178789)) (node (node (lf 10671579287) (lf 1026943870544150552) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 1117010363385823290) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 999881586957123606) (lf 16577781959) (lf 16577781959)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 900814492802809900) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 1053967667600113764) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 131956429504624) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 855785095410728998) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 123158188318784) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 900818886352912436) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 7453232278088559411208) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018049) (lf 7453376422963449479230) (lf 17249018049) (lf 17249018049))) (node (node (lf 153933775577096) (lf 1116978479696379928) (lf 153933775577096) (lf 153933775577096)) (node (lf 11437512784544503578646) (lf 8633941017687197483062) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821471) (lf 909828289194442764) (lf 17248821471) (lf 17248821471)) (lf 3522861)) (node (node (lf 106113677910169) (lf 1035922482765021228) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819292319) (lf 981894682815037504) (lf 12819292319) (lf 12819292319)) (node (lf 1974501) (lf 6494019610548032061466) (lf 1974501) (lf 1974501)) (lf 3539307))) (node (node (node (lf 40133852209157) (lf 900818886352863243) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831861283) (lf 7896026213243641315372) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416439491) (lf 1117024664016584816) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 828759099868315690) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 119861129863254) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 981894682009731124) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 891813890416492552) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 1270031589404983306) (lf 8486313005409049673752) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925158) (lf 1026940574022533174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 6125039690877872898070) (lf 15772459235) (lf 15772459235)) (lf 3391803)) (node (node (lf 2885984291) (lf 119858982518838) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 1080983770222166080) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307900137643) (lf 8191264180520473935898) (lf 130307900137643) (lf 130307900137643)) (lf 3408249))) (node (node (node (lf 1400971) (lf 900819990092513334) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1008911881190506540) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436383245) (lf 6124994647185017716744) (lf 5436383245) (lf 5436383245)) (node (lf 16577781975) (lf 101166881472560) (lf 16577781975) (lf 16577781975))) (node (node (lf 1482899) (lf 136354072559627) (lf 1482899) (lf 1482899)) (node (lf 16174686353) (lf 1053962171652587572) (lf 16174686353) (lf 16174686353)) (node (lf 14430052505) (lf 8781541966586139164680) (lf 14430052505) (lf 14430052505)) (lf 3162391)) (node (node (lf 846764701413228684) (lf 981890282084106264) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 9150639002936354357302) (lf 12953526425) (lf 12953526425)) (node (lf 15369789605) (lf 7305676347593705472022) (lf 15369789605) (lf 15369789605)) (lf 3342663)) (node (node (lf 55528894275619) (lf 119859653607488) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 1080994218402152620) (lf 999900283084193824) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 810731504870522904))))) (node (node (node (node (node (lf 155653) (lf 119856969080856) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 1080969474155085888) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778593349) (lf 1026943873765376072) (lf 6778593349) (lf 6778593349)) (node (lf 62129856897103) (lf 1071944679626932256) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293049477) (lf 123157517262902) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 8633977040986658373676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 7305586267904576503816) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 7453340386469849055280) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286277) (lf 126458870685798) (lf 1286277) (lf 1286277)) (node (lf 3959857203) (lf 1053965470187470900) (lf 3959857203) (lf 3959857203)) (node (lf 1646745) (lf 8781587002582412951560) (lf 1646745) (lf 1646745)) (lf 3490073)) (node (node (lf 6375612447) (lf 1008916277894905880) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629418) (lf 963880277192015930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808365607) (lf 855785094336987158) (lf 61029808365607) (lf 61029808365607)) (lf 3391821))) (node (node (node (lf 1335435) (lf 14631010315) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 125358956576868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 1080987070233444438) (lf 113812943986883) (lf 113812943986883)) (node (lf 8855513644349823500462) (lf 7453340379872779288612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302663) (lf 15033524282) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 9150638997438796218412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 6272631650169745866760) (lf 16040714443) (lf 16040714443)) (node (lf 16040845503) (lf 130854232637508) (lf 16040845503) (lf 16040845503))) (node (node (lf 118209782210711) (lf 1117021359777448042) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058227) (lf 1026920777309962294) (lf 12685058227) (lf 12685058227)) (node (lf 15101321431) (lf 7453223273088327909388) (lf 15101321431) (lf 15101321431)) (lf 3260711)) (node (node (lf 14966841503) (lf 8855464059666025971736) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148511) (lf 125359358771258) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 7674755344256643710998) (lf 135805189808295) (lf 135805189808295)) (lf 3424613))) (node (node (node (lf 1351813) (lf 123156845395979) (lf 1351813) (lf 1351813)) (node (lf 1450149) (lf 1117024659453182064) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 1117018066544164964) (lf 14027399367) (lf 14027399367)) (node (lf 16175177905) (lf 999900283486847014) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436088337) (lf 963880280748900424) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1035926877187293236) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 7305676339897124077576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 999907975236206660) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349911) (lf 1008900884731887640) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 8412616117599299239990) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821409) (lf 909804095509397516) (lf 17248821409) (lf 17248821409)) (lf 3375413)) (node (node (lf 123708011454621) (lf 864790094971142196) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028256) (lf 8855337980866691924032) (lf 175926223028256) (lf 175926223028256)) (node (lf 2040009) (lf 7453250302382673575962) (lf 2040009) (lf 2040009)) (lf 3342703))) (node (node (node (lf 9740205143287027277830) (lf 123157382332423) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 6051162634893771505672) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147495) (lf 999900283755282474) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1080981567373705302) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 8855337974269622157364) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 855758700554993672) (lf 14967038151) (lf 14967038151)) (lf 3326217)) (node (node (lf 711654513434574986) (lf 1008906382290108440) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288719541) (lf 1035951071812173878) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007331) (lf 6493992586751244533782) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 11476967587) (lf 1080963976596946998) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 1080987068757049408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071986469458690250) (lf 7305658338692754096160) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 123155503996952) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 123158725361736) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 1117015866312949832) (lf 56629748359235) (lf 56629748359235)) (node (lf 110620845065368920025317422) (lf 7674755349754201849888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523466) (lf 1053942377423388726) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739125901) (lf 8855401020266358947884) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 6272586614173472079880) (lf 5302214727) (lf 5302214727)) (node (lf 2105593) (lf 999895880608284720) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 131956428824688) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 8634103146174271488052) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 4228112407) (lf 981902376712192024) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 1053952271081603130) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400242012121219142) (lf 936849887629803542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673))) (node (node (node (lf 1597603) (lf 15033663627) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 136354072854648) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 8855473100950141190230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713584) (lf 7674737337554715590692) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695903) (lf 128649974464523) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 7896026217641687826484) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 7453223270889304653832) (lf 1712209) (lf 1712209)) (node (lf 140753462083774) (lf 1071965575314260038) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 7896026205551489900678) (lf 85772107989016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058213) (lf 1116992771199549494) (lf 12685058213) (lf 12685058213)) (node (lf 122610245099679) (lf 828755799320117260) (lf 122610245099679) (lf 122610245099679)) (lf 3195179)) (node (node (lf 35736342700049) (lf 9150666008041444212760) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732412989545260630046) (lf 136354475212858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892581) (lf 6272613645666841002010) (lf 1892581) (lf 1892581)) (lf 3359079))) (node (node (node (lf 319495) (lf 1053936880133685292) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 981883686356418604) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 1117021365079048298) (lf 13490512009) (lf 13490512009)) (node (lf 9445818464107209818288) (lf 909818389160558630) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456909) (lf 123158724673547) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 7896071253637961613364) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898621072) (lf 792708305771692040) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3318163) (lf 7674755370644922777670) (lf 3318163) (lf 3318163))) (node (node (lf 1253513) (lf 810731499703140376) (lf 1253513) (lf 1253513)) (node (lf 105015642841255) (lf 9150485880549023481910) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 7084274890716363292816) (lf 123157383184436) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691389089) (lf 8412679173491640680512) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545429098570) (lf 7453277323980437848090) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393))) (node (node (node (lf 1138699) (lf 1026919677798285323) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 119858310627372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436432453) (lf 630578719186059272) (lf 5436432453) (lf 5436432453)) (node (lf 7986798647) (lf 909820588183814186) (lf 7986798647) (lf 7986798647))) (node (node (lf 1466515) (lf 125358956404836) (lf 1466515) (lf 1466515)) (node (lf 12953460909) (lf 8412679166894570913844) (lf 12953460909) (lf 12953460909)) (node (lf 16577650839) (lf 909801896486141960) (lf 16577650839) (lf 16577650839)) (lf 3293453)) (node (node (lf 10805813403) (lf 963853888912834584) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 12013854883) (lf 14631010362) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 1071985919098699946) (lf 7453250305681208459296) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1080947482513244184) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 1080973872201597000) (lf 12148056197) (lf 12148056197)) (node (lf 47834057990211) (lf 9150666034429723279432) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194343) (lf 7305658340891777351716) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187979) (lf 109960491499578) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1053962171115716652) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 7674539163777948139528) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 8191264192615101841456) (lf 1941693) (lf 1941693))) (node (node (lf 47830836387863) (lf 136354475212811) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 9150620987438333214772) (lf 12282388627) (lf 12282388627)) (node (lf 14698496154) (lf 7453160222693544607756) (lf 14698496154) (lf 14698496154)) (lf 3244321)) (node (node (lf 10805829783) (lf 123159933288472) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 1026938369496236090) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 891795194289618966) (lf 16577847527) (lf 16577847527)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 136349911965816) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 131956428996720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 125359359737956) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 828759099599880230) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1140957193) (lf 900825487919087680) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8486322028001467220020) (lf 7449468971) (lf 7449468971)) (node (lf 7583965257) (lf 828753600028393480) (lf 7583965257) (lf 7583965257)) (node (lf 2105569) (lf 1071971072872398928) (lf 2105569) (lf 2105569))) (node (node (lf 153933775577110) (lf 1026906487148806168) (lf 153933775577110) (lf 153933775577110)) (node (lf 34638307581975) (lf 1008911881861595190) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038111) (lf 7453277316283856453644) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 10625612834976808763408) (lf 963864888726962220) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575599) (lf 1080990361923141690) (lf 12953575599) (lf 12953575599)) (node (lf 2040039) (lf 6272640667264605274138) (lf 2040039) (lf 2040039)) (lf 3391851))) (node (node (node (lf 1368199) (lf 98965375107124) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 819749694074175532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646729) (lf 1117019166458445926) (lf 1646729) (lf 1646729)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 1117002667811340360) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605713) (lf 8486367063997741006900) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 8191147077034557440008) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 981883685014241304) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8634040096878999814198) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181492323) (lf 6272586621870053474326) (lf 7181492323) (lf 7181492323)) (lf 3506487)) (node (node (lf 8265006124671624741008) (lf 100066027585590) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 1026940574693621824) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407546245347) (lf 891797393312874522) (lf 131407546245347) (lf 131407546245347)) (lf 3391859))) (node (node (node (lf 614411) (lf 1116991671687872523) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 5033730061) (lf 8190984947447971807240) (lf 5033730061) (lf 5033730061)) (node (lf 2023655) (lf 7674755355251759988778) (lf 2023655) (lf 2023655))) (node (node (lf 12147957907) (lf 128657491320938) (lf 12147957907) (lf 12147957907)) (node (lf 132504104607917) (lf 123159933517876) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761481) (lf 7453376393276635529224) (lf 1761481) (lf 1761481)) (lf 3260687)) (node (node (lf 12684894365) (lf 1053925882802421784) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 8855473083357955145782) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603336999258325028) (lf 7674593214670058078230) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 131951865233466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 8486466154184659615816) (lf 6644359235) (lf 6644359235)) (node (lf 16175177957) (lf 891813892027105312) (lf 16175177957) (lf 16175177957)) (lf 125353386082315)))) (node (node (node (node (lf 1204359) (lf 10470121530) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1026938373254447190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1053962173934288982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 828759099465662500) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 14630207499) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1117015864433901612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 7305631303900850290696) (lf 14966989007) (lf 14966989007)) (node (lf 17248805055) (lf 108863999754308) (lf 17248805055) (lf 17248805055))) (node (node (lf 84023517546408279781031942) (lf 1053968763756265483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 20669964338) (lf 900819985864540214) (lf 20669964338) (lf 20669964338)) (node (lf 1576312102153994270) (lf 7453178237092054122508) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227941)) (node (node (lf 12819095707) (lf 1053965468308422680) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 15034171450) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 1071939182068793366) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 9463472261) (lf 963864887317676076) (lf 9463472261) (lf 9463472261)) (node (lf 1515687) (lf 1053968767111741542) (lf 1515687) (lf 1515687)) (node (lf 44535120437257) (lf 136354476015736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 101166210383910) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731785) (lf 123158187737099) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 963869282075623476) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 7674593206973476683784) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952545) (lf 7674755366246876266558) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780631) (lf 6641602569237720039448) (lf 10805780631) (lf 10805780631)) (node (lf 11437512780695877238806) (lf 8855301946572114755638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321377) (lf 936849886958714892) (lf 15101321377) (lf 15101321377)) (lf 3178801)) (node (node (lf 123708011454623) (lf 1080958479038808108) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144030826654) (lf 1008916280579260480) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040037) (lf 828755800259641370) (lf 2040037) (lf 2040037)) (lf 3162479))) (node (node (node (lf 40133852274697) (lf 900818890849321012) (lf 40133852274697) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 981884785868062764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 9150621013826612281444) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 7453277332776530870314) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 123159664713814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 1008916279773954100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 909828288926007304) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211529)) (node (node (lf 1270046982769172490) (lf 8633886957998994522136) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 9076653869361651925142) (lf 1053962171786805302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 828750302432985110) (lf 15369789635) (lf 15369789635)) (lf 3440955)) (node (node (lf 3422855203) (lf 123157517402166) (lf 3422855203) (lf 3422855203)) (node (lf 141300197630113) (lf 1117012567241195584) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411962059) (lf 8781559990880253329434) (lf 131407411962059) (lf 131407411962059)) (lf 3424633))) (node (node (node (lf 1663115) (lf 963870384875814966) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 7896107278036934131756) (lf 26941055082509) (lf 26941055082509)) (node (lf 663565) (lf 6272568599774962565128) (lf 663565) (lf 663565)) (node (lf 16577781943) (lf 891813893100847152) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286297) (lf 136354072715384) (lf 1286297) (lf 1286297)) (node (lf 132504104607889) (lf 1080983769416859700) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843401) (lf 7674755336560062316552) (lf 1843401) (lf 1843401)) (lf 3227927)) (node (node (lf 1302559) (lf 1008911879848329240) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 900825483422728250) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 7453250300183650320406) (lf 130307497681061) (lf 130307497681061)) (lf 3457353)) (node (node (lf 29140078338053) (lf 123158188490816) (lf 29140078338053) (lf 29140078338053)) (node (lf 124258371551427) (lf 123159933681736) (lf 124258371551427) (lf 124258371551427)) (node (lf 1957999) (lf 7453340377673756033056) (lf 1957999) (lf 1957999)) (lf 83571943882776))))) (node (node (node (node (node (lf 286725) (lf 123155503054855) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1116998271174115392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715013) (lf 1035951073020133448) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856897071) (lf 7453376406470775062560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 1026920777309929483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7453160220494521352200) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 891809487940780080) (lf 25233924214) (lf 25233924214))) (node (node (lf 1482909) (lf 126458870415371) (lf 1482909) (lf 1482909)) (node (lf 3557187603) (lf 1080987067951743028) (lf 3557187603) (lf 3557187603)) (node (lf 2039961) (lf 8781650052977196253192) (lf 2039961) (lf 2039961)) (lf 3162395)) (node (node (lf 2080595991) (lf 8412616101106624823320) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 119860189790266) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 56631493189671) (lf 101165136642070) (lf 56631493189671) (lf 56631493189671)) (lf 3490125))) (node (node (node (lf 1597579) (lf 14631010443) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 126458468204646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393151171) (lf 1117015867252473942) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974385) (lf 891802890871013412) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 125351036928011) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 819754092120686644) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 6493992579054663139336) (lf 14966972615) (lf 14966972615)) (node (lf 140753999085790) (lf 909835988728627270) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 6715326495144419672198) (lf 774704908015599640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170917) (lf 1035927976698921014) (lf 12148170917) (lf 12148170917)) (node (lf 15101321423) (lf 828753600296828940) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 8191210140627843104918) (lf 8855473066865280729112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 126458870415418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870067985174806694) (lf 8191264178321450680342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 1105927) (lf 123156846174252) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 6715425585324827770924) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 1053968771272491110) (lf 14027399367) (lf 14027399367)) (node (lf 132507057660081) (lf 1071957877524906022) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 119860190339144) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1053941275965210676) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360086160) (lf 7453250292487068925960) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195139) (lf 1071965570347876420) (lf 3195139) (lf 3195139))) (node (node (lf 10805780617) (lf 8412490000317058220056) (lf 10805780617) (lf 10805780617)) (node (lf 105015777091735) (lf 8486403093894271664182) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345375905) (lf 936825693676273676) (lf 141302345375905) (lf 141302345375905)) (lf 3391797)) (node (node (lf 106113677861009) (lf 900818891990171700) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222913568) (lf 9150485886046581620800) (lf 175926222913568) (lf 175926222913568)) (node (lf 1117024664420122824) (lf 7674611231267590848538) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375473))) (node (node (node (lf 13490069641) (lf 123157383012404) (lf 13490069641) (lf 13490069641)) (node (lf 129204227498147) (lf 8855256905078282829868) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173398212746) (lf 6272523563778688778248) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147479) (lf 1071957877793341482) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1117010364392734806) (lf 5570256915) (lf 5570256915)) (node (lf 12953460911) (lf 9150485879449511854132) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 7305766411889671651336) (lf 14967038103) (lf 14967038103)) (lf 3178765)) (node (node (lf 8043492070650799079562) (lf 8633895965198249279512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 1053965470321688630) (lf 12416639157) (lf 12416639157)) (node (lf 15772442819) (lf 828752501456273430) (lf 15772442819) (lf 15772442819)) (lf 3309887)) (node (node (lf 12013838499) (lf 1116992773615976502) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933327044768) (lf 1117015865776078912) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071986469458690218) (lf 7453232291282698944544) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 1026930676673052744) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 9150611991234194735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 8191264183819008819232) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907278172292) (lf 1053942377691824182) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390243469) (lf 123159933452332) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 693629113969360904) (lf 6375989323) (lf 6375989323)) (node (lf 2039993) (lf 7453376415266868084784) (lf 2039993) (lf 2039993))) (node (node (lf 30238247673875) (lf 131956428636171) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 14899962058) (lf 828744804203675660) (lf 14899962058) (lf 14899962058)) (lf 3293467)) (node (node (lf 6375596055) (lf 1008923974476415000) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 1080973869248479290) (lf 12953559221) (lf 12953559221)) (node (lf 13208400242012121219110) (lf 999900282413105174) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 126454307012619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 125359359230052) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 9150621006130030886998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792661942320) (lf 7674755351953225105444) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695919) (lf 128652189450298) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 981884786404933684) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 7674584199774221926408) (lf 5436465225) (lf 5436465225)) (node (lf 135255903944894) (lf 936859785516154954) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 7896026205551422750854) (lf 864776900563173400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571364) (lf 7379562420672666271798) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070927) (lf 765688907030675468) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 10625612834976808763408) (lf 819749700650844204) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691372719) (lf 1035953265466703930) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175128777) (lf 7453205266386399789082) (lf 16175128777) (lf 16175128777)) (lf 3408231))) (node (node (node (lf 581639) (lf 819754091852234759) (lf 581639) (lf 581639)) (node (lf 1515697) (lf 1008905284120641580) (lf 1515697) (lf 1515697)) (node (lf 1712329) (lf 1117024663613931632) (lf 1712329) (lf 1712329)) (node (lf 974947) (lf 936839987327434790) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1026930675532202056) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 981890283963154484) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 7305703361494888349704) (lf 5839151171) (lf 5839151171)) (node (lf 3326211) (lf 8191264204709729747014) (lf 3326211) (lf 3326211))) (node (node (lf 1515673) (lf 7084360455804573614104) (lf 1515673) (lf 1515673)) (node (lf 105015642841239) (lf 981902378725457974) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 7674755338759085572108) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 8264866511433774596240) (lf 1026919681556774964) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744825) (lf 8634040102376557953088) (lf 141300197744825) (lf 141300197744825)) (node (lf 1630363545429098538) (lf 909828290133966874) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023))) (node (node (node (lf 106507) (lf 1035926877187244043) (lf 106507) (lf 106507)) (node (lf 1053937981860438154) (lf 123156845510700) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 663627) (lf 7305541231908302716936) (lf 663627) (lf 663627)) (node (lf 7986667575) (lf 936842186350690346) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 125358956437604) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 8486466143189543338036) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 936823494653018120) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 10537361549) (lf 119856968450072) (lf 10537361549) (lf 10537361549)) (node (lf 12416639129) (lf 8634103147273783115830) (lf 12416639129) (lf 12416639129)) (node (lf 195719848542276) (lf 747680006079299606) (lf 195719848542276) (lf 195719848542276)) (lf 3440961)) (node (node (lf 15235080355) (lf 15033663546) (lf 15235080355) (lf 15235080355)) (node (lf 5570601027) (lf 981902379933417544) (lf 5570601027) (lf 5570601027)) (node (lf 16175177963) (lf 7305703374689027883040) (lf 16175177963) (lf 16175177963)) (lf 83571943604235)))) (node (node (node (node (lf 1204357) (lf 1116976279532273688) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 1117002669220626504) (lf 15369412773) (lf 15369412773)) (node (lf 56630151012419) (lf 123159933796438) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194319) (lf 7453232293481722200100) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187975) (lf 117656804573242) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 1080983768879988780) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 6493974564656153624584) (lf 7449862223) (lf 7449862223)) (node (lf 17181802684) (lf 909831590682116158) (lf 17181802684) (lf 17181802684))) (node (node (lf 47832447000599) (lf 136354475368568) (lf 47832447000599) (lf 47832447000599)) (node (lf 819754100241744018) (lf 8855491096656953032756) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826911) (lf 7674521151578461880332) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 12819112095) (lf 1026940572009267224) (lf 12819112095) (lf 12819112095)) (node (lf 12685058205) (lf 1053959967663112250) (lf 12685058205) (lf 12685058205)) (node (lf 16040911047) (lf 909809593067536406) (lf 16040911047) (lf 16040911047)) (lf 3211615))) (node (node (node (lf 2483134469) (lf 810742494416699403) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 136354475507832) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 126458871365734) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 7305703377987562766374) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214731789) (lf 963875882433953856) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 8633895980591412068404) (lf 4228243495) (lf 4228243495)) (node (lf 62127843385361) (lf 747672309497905160) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105537) (lf 891817184522174526) (lf 2105537) (lf 2105537))) (node (node (lf 153933305790472) (lf 1035913686403563544) (lf 153933305790472) (lf 153933305790472)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 8265145767599913156766) (lf 101164465553420) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440941)) (node (node (lf 106113677910173) (lf 119858311430188) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 1117019159478976570) (lf 12953575583) (lf 12953575583)) (node (lf 1892553) (lf 828753601236353050) (lf 1892553) (lf 1892553)) (lf 3441003))) (node (node (node (lf 1630343) (lf 864790088797028363) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1080992568462671978) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7674755353052736733222) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1117002668079775816) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 8855301945472603127860) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 8781442887394336833544) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 8191291228506517274698) (lf 3547567) (lf 3547567))) (node (node (lf 32437673615379) (lf 1008905282778464280) (lf 32437673615379) (lf 32437673615379)) (node (lf 135802505322647) (lf 8855401025763917086774) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181459523) (lf 828747003898052630) (lf 7181459523) (lf 7181459523)) (lf 3522871)) (node (node (lf 8265006124671490523280) (lf 900819991501799478) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 1035947773948379200) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245323) (lf 7453376403172240179226) (lf 131407546245323) (lf 131407546245323)) (lf 3252619))) (node (node (node (lf 1155211) (lf 100059450884107) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 614413) (lf 5903633718300100444168) (lf 614413) (lf 614413)) (node (lf 2023639) (lf 8191264189316566958122) (lf 2023639) (lf 2023639))) (node (node (lf 1253523) (lf 136354072559623) (lf 1253523) (lf 1253523)) (node (lf 12953460881) (lf 1026940573888315444) (lf 12953460881) (lf 12953460881)) (node (lf 2040023) (lf 7674737322161552801800) (lf 2040023) (lf 2040023)) (lf 3293455)) (node (node (lf 103914654638221) (lf 1080947480969297944) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 9150620988537844842550) (lf 12416622745) (lf 12416622745)) (node (lf 195719848296484) (lf 6494019608349008805910) (lf 195719848296484) (lf 195719848296484)) (lf 3162439)) (node (node (lf 1351717) (lf 900825489059938368) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8634040106774604464200) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 909828290536620064) (lf 16175177901) (lf 16175177901)) (lf 126452897726475)))) (node (node (node (node (lf 1335431) (lf 109961632866376) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1053959971018719318) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1080983771698561110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 7453277329477995986980) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 15032860679) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 8634112148975479734316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 7453205256490795139080) (lf 16040730831) (lf 16040730831)) (node (lf 16577847519) (lf 111063023042628) (lf 16577847519) (lf 16577847519))) (node (node (lf 100615985504407) (lf 1080990361923141643) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856932) (lf 963870381587251254) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195727) (lf 7305631306099873546252) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 14966579355) (lf 1080987066072694808) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 125358956118074) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526567) (lf 7453376400973216923670) (lf 131407143526567) (lf 131407143526567)) (lf 3514795))) (node (node (node (lf 1122437) (lf 963864887586111532) (lf 1122437) (lf 1122437)) (node (lf 1368201) (lf 1117019161895043174) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154308) (lf 1035953273251348580) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 141303419363505) (lf 891813892429758502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 119858847498292) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 8191102041038283653128) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952513) (lf 8191264200311683235902) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393367) (lf 7379472332187444281368) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 7896107283534492270646) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025113761) (lf 999900281742016524) (lf 123710025113761) (lf 123710025113761)) (lf 3211569)) (node (node (lf 106113677893785) (lf 1116987276057837612) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 1876169) (lf 7010528444612839030810) (lf 1876169) (lf 1876169)) (lf 3211631))) (node (node (node (lf 9739988966106397196292) (lf 963869285364187188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1008906383632285740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 9150639029324633423974) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 891813892698193962) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 123159664312331) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8412616116499787612212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 936849886690279432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913)) (node (node (lf 10404224882845061103626) (lf 8855247886883911794712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076626847213796245654) (lf 1080983769551077430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 720658408315027478) (lf 15369789603) (lf 15369789603)) (lf 3473723)) (node (node (lf 2886000675) (lf 1026920781068402742) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 1026943873228505152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411962027) (lf 7453223284083444187168) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))) (node (node (node (lf 1155085) (lf 123157516566535) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 981894681472860204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 565261) (lf 6493929528659879837704) (lf 565261) (lf 565261)) (node (lf 16577650871) (lf 909828291610361904) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957893) (lf 125359359058020) (lf 12147957893) (lf 12147957893)) (node (lf 8855301943827497320592) (lf 1117012566435889204) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040033) (lf 8191264170624869285896) (lf 2040033) (lf 2040033)) (lf 3277079)) (node (node (lf 2214846491) (lf 8633941001194523066392) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 963875879145439290) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15906676901) (lf 828759098526138390) (lf 15906676901) (lf 15906676901)) (lf 3490121)) (node (node (lf 55528894341157) (lf 1026926278626541632) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512387) (lf 1026940575230492744) (lf 4899512387) (lf 4899512387)) (node (lf 62129856929895) (lf 891800691847757856) (lf 62129856929895) (lf 62129856929895)) (lf 83572212318232))))) (node (node (node (node (node (lf 286731) (lf 123155503964184) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 963880281889751112) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1053965471529648200) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 7674737335355692335136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 702640716170477700) (lf 1035927976698888199) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460059301) (lf 981902378054369324) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 7674521149379438624776) (lf 6376005711) (lf 6376005711)) (node (lf 3080313) (lf 909823886718697520) (lf 3080313) (lf 3080313))) (node (node (lf 1482885) (lf 126458870718566) (lf 1482885) (lf 1482885)) (node (lf 3959873587) (lf 1117015864970772532) (lf 3959873587) (lf 3959873587)) (node (lf 15101141145) (lf 6051207673089068548108) (lf 15101141145) (lf 15101141145)) (lf 3195163)) (node (node (lf 4228112411) (lf 8633977029991542095896) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814563866) (lf 123158724673594) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808136231) (lf 891813891356016662) (lf 61029808136231) (lf 61029808136231)) (lf 3178833))) (node (node (node (lf 1335443) (lf 15033663623) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 128657491460202) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856716849) (lf 909817289648930852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 125353654517818) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 738665110243147784) (lf 16040714439) (lf 16040714439)) (node (lf 140753999085758) (lf 936857586492899398) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 7895918115861830975622) (lf 810733705034629144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090997) (lf 1053942375476838454) (lf 12685090997) (lf 12685090997)) (node (lf 15101321375) (lf 7305658327697637818380) (lf 15101321375) (lf 15101321375)) (lf 3326247)) (node (node (lf 1318945) (lf 9150620972045170425880) (lf 1318945) (lf 1318945)) (node (lf 11732417495893935505438) (lf 128657893703738) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16175128805) (lf 8781559988681230073878) (lf 16175128805) (lf 16175128805)) (lf 3506533))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 1515685) (lf 7379508371979579588652) (lf 1515685) (lf 1515685)) (node (lf 114912455614601) (lf 1117019166055792742) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248952529) (lf 7453340380972290916390) (lf 17248952529) (lf 17248952529))) (node (node (lf 9731940489) (lf 123158724673543) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1080962874132086836) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 7674611221371986198536) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227907) (lf 999913472794427460) (lf 3227907) (lf 3227907))) (node (node (lf 12416458905) (lf 8855211858086892765208) (lf 12416458905) (lf 12416458905)) (node (lf 135802505339063) (lf 8633977046484216512566) (lf 135802505339063) (lf 135802505339063)) (node (lf 1153045214564843680) (lf 1071933684510654476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424565)) (node (node (lf 123708011454617) (lf 963869286773473332) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 981902379396546624) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 8781415875692177211418) (lf 1925227) (lf 1925227)) (lf 3408241))) (node (node (node (lf 13490135177) (lf 123157382332427) (lf 13490135177) (lf 13490135177)) (node (lf 129204361715875) (lf 900814488306401324) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053962173196812426) (lf 6493884492663606050824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 7453340383171314171946) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 15034171403) (lf 1237139) (lf 1237139)) (node (lf 16174686383) (lf 981902378591240244) (lf 16174686383) (lf 16174686383)) (node (lf 16577650887) (lf 7453340364479616499720) (lf 16577650887) (lf 16577650887)) (lf 3195149)) (node (node (lf 981871590655615114) (lf 8855256894083166552088) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953526455) (lf 1080987068085960758) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 7453223278585886048278) (lf 15772442787) (lf 15772442787)) (lf 3350935)) (node (node (lf 15235063971) (lf 109961632350266) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 8855464081656258527296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071986469458493610) (lf 7674593220167616217120) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911486239457304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1035937875927810120) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 9150620998433449492552) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194347) (lf 8781559994178788212768) (lf 16175194347) (lf 16175194347))) (node (node (lf 647179) (lf 105557411708939) (lf 647179) (lf 647179)) (node (lf 130304007577765) (lf 1026940573351444524) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 7305604282303086018568) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 7674737344151785357360) (lf 2105581) (lf 2105581))) (node (node (lf 47830433718291) (lf 131956428857456) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 8634112153373526245428) (lf 12148170899) (lf 12148170899)) (node (lf 14899962010) (lf 675616914483101708) (lf 14899962010) (lf 14899962010)) (lf 3178785)) (node (node (lf 6375858207) (lf 8486466127796380549144) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 1117002666804314170) (lf 12953559213) (lf 12953559213)) (node (lf 13208400238163494748198) (lf 1071957876451164182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359063))) (node (node (node (lf 872488965) (lf 128653330571370) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 126458870857830) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 8855491115348650704982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1657386792661942320) (lf 828755801064947750) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7600842271574581133446) (lf 131948912001035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1008906384169156660) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 8781388844198808289288) (lf 7583965263) (lf 7583965263)) (node (lf 2105593) (lf 999910180299456586) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 900805697582202904) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 7896071254737473241142) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 7453250294686092181516) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 1297054836638023696) (lf 94568469446700) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691372703) (lf 1053967664244621370) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974503) (lf 828752501724708890) (lf 1974503) (lf 1974503)) (lf 3457383))) (node (node (node (lf 1122439) (lf 819754091852234763) (lf 1122439) (lf 1122439)) (node (lf 1450121) (lf 8486313016404165951532) (lf 1450121) (lf 1450121)) (node (lf 14027399305) (lf 1117018066946818148) (lf 14027399305) (lf 14027399305)) (node (lf 974899) (lf 999890383050145830) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1053952271081603083) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688749) (lf 1008911881727377460) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 7453277314084833198088) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 8781560015069509140550) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349897) (lf 7379508360984463310872) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 8412679167994082541622) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778806339) (lf 8191264172823892541452) (lf 6778806339) (lf 6778806339)) (lf 3408183)) (node (node (lf 8265006124671624773784) (lf 1035926880811532340) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 8855401031261475225664) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545428901930) (lf 999900282681540634) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539313))) (node (node (node (lf 221195) (lf 1053941275965161483) (lf 221195) (lf 221195)) (node (lf 1053936882281627786) (lf 1053936877918699564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436432397) (lf 7453115184498247565320) (lf 5436432397) (lf 5436432397)) (node (lf 2040055) (lf 7453376411968333201450) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 126458467762187) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8634040095779488186420) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 999873890375729160) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 12684861595) (lf 123155503333400) (lf 12684861595) (lf 12684861595)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542244) (lf 7305658333195195957270) (lf 195719848542244) (lf 195719848542244)) (lf 3473729)) (node (node (lf 12013887651) (lf 125354795368506) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1008923977697640520) (lf 5033746499) (lf 5033746499)) (node (lf 15906726117) (lf 7453277327278972731424) (lf 15906726117) (lf 15906726117)) (lf 117656804573195)))) (node (node (node (node (lf 1335429) (lf 98966515908619) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 119861130002518) (lf 15369281669) (lf 15369281669)) (node (lf 56630687883331) (lf 1026940576170016854) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194287) (lf 828755800930730020) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302673) (lf 117653516009483) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1117012565899018284) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 828750301493461000) (lf 14027448523) (lf 14027448523)) (node (lf 17248936159) (lf 936853188446388286) (lf 17248936159) (lf 17248936159))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 9150639001836842729524) (lf 1482805) (lf 1482805)) (node (lf 1576312102153994270) (lf 6272586616372495335436) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3326241)) (node (node (lf 14966595743) (lf 1117012564556840984) (lf 14966595743) (lf 14966595743)) (node (lf 12684992669) (lf 1080981565829988410) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 936831191234412566) (lf 16040911015) (lf 16040911015)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 94561892663307) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 1035953269090599012) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 128657894621290) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 7453277330577507614758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473613) (lf 119859652853767) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 8855256909476329340980) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 7305658325498614562824) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018097) (lf 909831583300091966) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261025489527685128) (lf 1053928084913078296) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503578662) (lf 8486367065097252634678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321425) (lf 891813890684928012) (lf 15101321425) (lf 15101321425)) (lf 3457325)) (node (node (lf 123705863954589) (lf 123156846313516) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819292335) (lf 7896107289032050409536) (lf 12819292335) (lf 12819292335)) (node (lf 16175112393) (lf 7453232287984164061210) (lf 16175112393) (lf 16175112393)) (lf 3457387))) (node (node (node (lf 1122313) (lf 900818890580885556) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 1117021365481701482) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 8191264187117543702566) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027071633) (lf 119861129830486) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 7896107282434980642868) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 101164197117960) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8781650089261079969866) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 8412526029114077249560) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7010591510958326464662) (lf 123159933534262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 7453178242589612261398) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 2617548835) (lf 963870386285101110) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1053962172457893952) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407546245291) (lf 7674755346455666966554) (lf 131407546245291) (lf 131407546245291)) (lf 3375481))) (node (node (node (lf 1269899) (lf 100064886734902) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 981890283426283564) (lf 26941055131661) (lf 26941055131661)) (node (lf 663621) (lf 6051207670890045292552) (lf 663621) (lf 663621)) (node (lf 2023607) (lf 8781559999676346351658) (lf 2023607) (lf 2023607))) (node (node (lf 1286291) (lf 136354072682616) (lf 1286291) (lf 1286291)) (node (lf 16174817457) (lf 1035947773143072820) (lf 16174817457) (lf 16174817457)) (node (lf 1761433) (lf 8191246156226359771144) (lf 1761433) (lf 1761433)) (lf 3326223)) (node (node (lf 12684861581) (lf 1116976278525132824) (lf 12684861581) (lf 12684861581)) (node (lf 16711622837) (lf 8855491097756464660534) (lf 16711622837) (lf 16711622837)) (node (lf 15906676963) (lf 828755799991205910) (lf 15906676963) (lf 15906676963)) (lf 3227975)) (node (node (lf 55528357404707) (lf 963875883843240000) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 8855401035659521736776) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 936849888300892192) (lf 15906676909) (lf 15906676909)) (lf 774702707851493400)))) (node (node (node (node (lf 1597575) (lf 109961632899144) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1117010365802020950) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 1117012568717590614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911055) (lf 909828290805055524) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 15033491514) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 8855473077860397006892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 7674566185375712411656) (lf 13893198023) (lf 13893198023)) (node (lf 16577847487) (lf 114361557975108) (lf 16577847487) (lf 16577847487))) (node (node (lf 118209782161559) (lf 1117019159478976523) (lf 118209782161559) (lf 118209782161559)) (node (lf 20669964324) (lf 119858981716022) (lf 20669964324) (lf 20669964324)) (node (lf 15101321435) (lf 7453205258689818394636) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 12819095703) (lf 1117015863091724312) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 131956025983034) (lf 35738356211759) (lf 35738356211759)) (node (lf 127008828350631) (lf 7674737329858134196246) (lf 127008828350631) (lf 127008828350631)) (lf 3375461))) (node (node (node (lf 1155205) (lf 119858310512651) (lf 1155205) (lf 1155205)) (node (lf 12416589989) (lf 1080992563899269226) (lf 12416589989) (lf 12416589989)) (node (lf 1477220814650114056) (lf 1053967671760863332) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507191877809) (lf 909828290939273254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 1053947875249963072) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 123157382381620) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 6494019600652427411464) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248821441) (lf 909835981346619460) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253527) (lf 7895981166252251250712) (lf 1253527) (lf 1253527)) (node (lf 101717107957927) (lf 981894682143948854) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821457) (lf 7453340366678639755276) (lf 17248821457) (lf 17248821457)) (lf 3244337)) (node (node (lf 106113677893777) (lf 819754098697355316) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040049) (lf 765696603612069914) (lf 2040049) (lf 2040049)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 8412535047308448284716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 9150666050922397696102) (lf 129207314768067) (lf 129207314768067)) (node (lf 16510632114) (lf 909828291207708714) (lf 16510632114) (lf 16510632114))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 8486403092794760036404) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104419007622332438) (lf 999900281473581064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260681)) (node (node (lf 120407194837147) (lf 9150395792063801491480) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 1117012566570106934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772475619) (lf 7453205264187376533526) (lf 15772475619) (lf 15772475619)) (lf 3211583)) (node (node (lf 3422871587) (lf 1035927980323160118) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 1035951072483262528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411765419) (lf 828753601639006240) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))) (node (node (node (lf 9887652990688889487364) (lf 123157517230134) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 1008916279237083180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061718728716) (lf 828744803935240200) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2039929) (lf 936849889374634032) (lf 2039929) (lf 2039929))) (node (node (lf 1253509) (lf 125359358771211) (lf 1253509) (lf 1253509)) (node (lf 1466419) (lf 1026943872423198772) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 8781559980984648679432) (lf 1843353) (lf 1843353)) (lf 3293463)) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 119859652853818) (lf 34638576050203) (lf 34638576050203)) (node (lf 129757741858980) (lf 7305703369191469744150) (lf 129757741858980) (lf 129757741858980)) (lf 3195211)) (node (node (lf 55528357404677) (lf 1035933477881299008) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715075) (lf 1053962172994764872) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856929871) (lf 936836688792551456) (lf 62129856929871) (lf 62129856929871)) (lf 900803497418096664))))))
set_option maxRecDepth 524288 in
private def p29102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32141bf8fe901be1d927e7c2b5030e01bc80f8fcf1f1a037c0ac87070fce1d7c1d44fcf856a012c0c3806f077e3e3406f8fcf198a34bc6f580bd1e9e00bc0cb812f0a76074c06b81591ce61c2438387d50fce1b743778061095a02427e7c2b50096061c037837f1f9d3e3615a804b00de35ec689837f1e7e09dc7c6825ea03f14445ad8b31203a2d7416a8a5b0be217a414f86590d221aa280ec60f20371ac43555017a02e36dc1998d56a02f01bc0c39017203338dc7188d711a520aac1bf80df04ee057412f8fc79f8e1c2a80bc06f056a0ccc6c08c851af6344c05e837f03ba00bc13b8fc504c1405606b84c4a027373474a9011202638fa1f2c2b50096061c7f483e51e7d404e15a804b030e01bc72f8d8906fe037c7e7cf3f02ba3f3c39243e58e421f543b043dd87ca1a441ee50119c7e0ccc6c447058fca1c127e0c2a9016e3cfc13b8fc09f573eac1304ef180f23bc2112c04b0449403e062848701211bce37980909fb7012c7ed500d81b2402e24d80aea0130b94057500785ce02ba0d6c3bf035940161998f3ea0071dd436c50018b5e13127ffc09909891d063a080909ffb0abc79f477f8fce1dfa7b4c0911ed20462234c07b08d13fe60c3806f1ff1119603d84a108c93fee1998f4e9ff3037c1998f9c9fef098400581569fe33fc42344ff59f3e1cb27f9c047087210727f8c01f015d1bde37b80908ddb024437687e50db201827f7c047026204627f6c39b03593fae37680909e873d0c1124fdd9fba02423e9c7e90fa6195a7e0c07f1f821c927f0c0471fc13fa61bf83a49fcf3e7c39f4fe58176018e02380629fc700fc0434fe1806201727efc13101760aa47a74f73808e3cea7a7c0471ee61e643928223001600147a74f73808e1b8437f8f728e831d041134fdd8de61d8e3df87629fb7037c0c2807106fe0ccc0ab81171ed61c227a9c00f01223d4c3624fd98f321cc27ebc0e71fa53f5605684c89fa701440d084e5024d3f460c3806f1fa13eb60738fac8ef31d9c3bc4fd1874a1d960ab87651f9f1e643864f839f0602427e6c6ef01213d561bf80911eaa055a7d0cfa103593f2e7cf86e8822f037c08b425b86fe096a7e4c07104b51d663f487589f8f1efc3974fc580fe3f0e3988fc18f321baa7dfc07501960a347c8476d8fb61db27dec44509891f6e3ee87da9f771bd40484f0f86060c6a394c7291e1e0b6a7c7c1dd1f1e3cfa3abc36707bd1b5e1e086d70ead3ee611a83589f6f3cac18c4fb583860f8a7d9c30306313ec63a587730fc63b927b1c0c91ec53ebe24e80ae9f03031c7c047cb812e02743e54fad80a2067c1a281249f370c0c7cd4fab81223d4c3954fa98fca1ca27d3c13100b93e9604887411e7d3e8e3ea87209f431c4c7cfc7d50db93e7602480911ed2046a7cdc3191e4a0e127ccc7eb0ead3e5e18c8f959e561a0a7b7c72b1ede0b727c9c03d02891b9e3f386e6811301d40444f498cae3d243cf4f91808202127bec071009607747be8f8f84ba3e3638f8f8b8fce1caa3a0c7410e413e260e183e6811303340444f8780963df27c2c07b08c93e0e37687e50dc93e0603a803b01093dfe03d849708c91bc637880908eef1f543bb4f7d83ba08927bdc25d1ef309cc0444bb384ae2eca7bbc0d71eeb15040e94f7380ba000c08b4f7180fe0b6c3738f6f8fce1cf27b6c07b092e02ba7b5c7d50df53da637d87418faa1bc2365c6cb0e813d9e0208f6580ea02227b1c07502e21f2a37cc7e50df11b0e02486c29ec3012401880bb02623cee02e80911e761b627afc7bf0e153d7603a80869e973d2c38e4f5b830a045a7acc7e50e393d5e3f387068eeb1f943ba4f558e0e3d4e3f386ee82cf01dc0b346c381221bb4361870f035d3d4607381248dfb1bf43df87229e9f045c02e8f4d8df23d2e3f286d89e931fac3e84f4180f23d027a3c6cb0e493d160e185468f671fa43d94f438e4a024436586f49e830b0c136416980ee05a279fc1dd044505a607681689e7b0b6c048873b1e771f943764f3984860f9a3e5c03f01091b4636887ca9e6f08547894f3580ee05a23aac6b10c261a9a36ac6d50ea93c96792875683db07ac0f6865e9e67198c3404f1d9e3a1d5a798c3031e5f1a14796c31b1e571f643a2c7e90e891b3e3ed86cf0eda0f02794c6690822136a3b4cf0300591b5e36b87689e4f1da43a6c7eb0e993c963f587429e470c0418d4f21822a0ce278fc66f0d4d1c0e078865e8da71b4c3814f1d8fd61f5a3c7c7eb0f1d1d1e3ee874685d30bec17480ae9e37009c01485689e3307c4162826a89970b0c13442d985b206ac1e244c18982026c265428783c60a1c1344f17894a3c5a77dc3f51df53c5e27187929e2b01ec24f83f508d13c4e1b88f11871a0cb2787c7e50e753c3635a8f0b871e1a52784c09b015607320a2c04f019e05140344f078f7e1bf2782c0a1014e00b2781c1e503ce197a780c055093e10a277fc0cf032605040e54793832e14d20eac7e50f25073e0ea8097039d3bf633786730b893bee03d849f08c13be62a28694888f126422384289def0e5c34a4ef587221a52779c5d71de30b141364eef83d209a2776c6830ade3bae3ec87a18fd21e82774c4b9097a02ba773c6650d093b9633386849dc71a1432783189dc30b543194edf860e0e6c1c14edd83d20b041194edb85aa09f276cc4110879) (ReplayFast.packedGroup 6 0x23603a808c88c701ec231446780f6119a119c053046509c603c827084d301e4134426b80f209aa136c07904d93a3603c8eee84df01e41374e5780f23bca215c05508550496028812482570144095412d80a204b2034c04f00d1021603a8084811701d4045412980a204a2093c051024d059603b816482c701dc0b1442d80aa10b2217c055085d10a602a84288e5704f47d6472987ea3c02392c0531db90ff601d808782e2021a1ecc6b30d2902461ec83fd1c8e3a0c8078dfb1ba205f4733806f012204f474a46ef8e520972048c0e701820144092812903423af4048827304ea388c72b8e9481230774154804b04ba1cac3f386ef01221b7624884e91d710ff61ec86dd07fa1c946e58ccf1c6e396c69982b503ba02cc73e873104e609e409e8e1d1caf0ca47a847258556403c72b8db71a36370c6d6806d04ee07743924e57855601bc0c38e5700963a346628d2f1bd602f401783bf1ee209cc13d8e191d26397c194812f1ea3010c0738051024a04a404e84e909d63c0c10d802d0ab60fea749cfa100b93a36025818700de0aac028837f03ba04fc0738261024a04a439581a10fce1bbc74680bd01223e9c6a7849109d23522746c2ab1f8a31ba72bc06f055638c465c8f8d1a510ff636e83d907fa372c6678e371cb601bc0c3837f008e0ad40ee82610e561f9c3778e7d1cae37bc05d8091027a039c028812502520684749849109d23a3272bc0510326050c09280dd07c90ff636e83d907fa370c7188cc500de061c0258f511bd6395c09e8e5e9ef315940164e5781ce00fc02881250252025c1df8e569ea33d440a18e5e9caf0aac05e807509d213947378e7509223de479e47378e921c1e3e6873687fb1b741ec9013027e0144383804b03ba0ff46488dad01ce049409481a11bb2025c01f8181017a01c415580751cae1f9c3958f7a9caf1bbc048849109d23752728c03f1eb90ff60ee804b00e20aac028818706fe098439587e70dde1d7c07381250252068472880bd01220ff41df8e0d092213a470243fd830e0ff2728c18705563fa464e470780e20aac0288cb91b6e02f40c3837f01ce049409481a11cae39443f387070e563fda728c0470dde024424884e91ca1404e1ec900f82763d42802c1431c7d3d460c9870d80a23d4236ec6dd0e193f8e028819302820492386c2511cf91b761ec86dd0e1a1c827eec2451c311c9612e872b0fce1cf43924fc5816e3e9e13b873180e20dfc13087310f321bac1f2800300fd1c961558fa68e1b1c940ee80710556061c1bf82610e621e64386815a9f4f03041df82da9e7f3f1412e4eb784ee09d4691472584a237321f2c071030e0dfc1f246dd9c6236dc36e8de50dff0efc060837f05561bfc71f471d80e21c5438887bf0fce1cbc3838ff68dff01c41228e1503b209d439482608dbb01440c981411ea10f661ec86dd0de91bee71182451d291bd61288e948dbb1b746e58e371cb63604037818706fe0ad40ee83330eca0982257ce19048a397a223c0b70096013c0eb827b006a088c392871d0f321f9437a86c90dfe1cec048800f02360b741f48413095e134c73784471ce51b7636e86fb0e43094472f46fb85561bec6ab833303ba01c40258f3f0e421f54396825d04ea1c2e6d882451b991bee0ee807100960aac1bf82610e5a1f54390900504a2362208bc18700960ccc08b46dd9b6e35c406f81871c620dfc03882ab02ae1c2c3df872f04c2076470a82451c7d0f661ec86fb1c8e3a0c6e88e6719ce1b746c8408780ea0324043470980ea3de236ec0bd1f4e37ec09880df030a01bc02581590e121f5436e805d00663ada7d3c0df030a077403782a91f4e097439887990e1a05627d3c2731ec51d8603783e48df70f643b08e371c6232e46db8d7100e20dfc0c380df0df6055a7c8c07100ea098412f81d904e63e4470a46fb817a011c1bf807105561c2438587d50f7e1b74397826104be00141398f631f4e37920aec0df030e0dfc03882ab0df605727e7cfdd07551bee02380710e121c2c3ea87bf0df61cbc08b825f026209cc7b18de48ec30f6402582b50ec240441998d571b0232146bd806f030e0dfc0ee82610e5a1cac3ea87e70dba1bbc3af8fcf1b4a3f8c6af8fe9877e0e9a7f1c1870192065c7f183bd02e2051c0e54fe3856a0e9a7e7c0bd0122120480784951b460e9c6d380cd077e36546af803300c210cc31c854109911d8615a804b0ec232446e58dc31aae01c40ee818b1fbe3cfc6d687210faa1cb47b1827304b91d8615a804b00de1d840c380751cb635ec6628fdf1bd603240b88fe29f1f065c29d81cc9f1b0dfc05e802f04ee3f1412f43fd85560e9a1ecc3d907f91d9639587e70ebe0eaa20ac3e9082a134c2c084811d1a10c602a84308ec30dfc0ee82610e5a1f543908f3e87fb391c7418dd11cce339c6c88d3f00960aa403781dd017a037c017827704ba1cb43ea86c70dba003c03083fd1d6d0f6680b83d91b6e372c68d8dc300960ad403682771f1d0f6680b901300de061c80c818700de0ad41ec8e5b1b020dfc0ee80df07cb05747e3826087b30ad402581871f9e0ef43b280bd07ca3e3469780df1fbe3d3c0178deb025e0f6429d83a90ec21f5436e86fb00c2046c21984d30d1a14221ecc3d90a222c7c1b8837b155a2d7c787874b0ee61f8c35486610d091d960c3806f198a)) (q (ReplayFast.packedGroup 6 0x3d866a786a31aa13d6e27684309e7f16042188d489e3302f41538de580e209dc0178f3e8ddf35c405e811b0122021c6fa86ef019a382c3958d5f030a379413a82471bb937960ee804b054e01c412e8e151f16189c78c8fcc99733d1c65c46ef810e024408d8d710e56357c0c286ef0156068c706803f017a3d940ee804b054e01c4139825d1c2a3e2c3128fcd0922121c7028fbd1c151bbe3958d5f01be0614377832f1e021fa438f46ef8e56357c01f8075017a1c240c281dd00960a9c03887b104ba1bbc70a8f8b077a3f346f280a507753d367b282971e993d4619488bf052e0a547a6c3cd0d293d0e70584891e33121c70786a31c193ade781821a9d631c2412e4e83817a0a9c13a86ea9cab150c34a4d719ae2395405b8c6f04a234e272ac2a71d0631bc13b87eb1ca93a0e1288249054e3adc69c87eb1c3d399e16586a49cab32ac1238cda9ae3021c6b846998d323ac2725c6750d49391e2f8829a853b00dc6754299853a1a4c14c4d719ae2327270ac2a71ede09726f2c4810c0602bc1658e0e9ae309446fa4cb989223eea37ecf010dfa3bca16ec2cb015d046e16e8de50122046c65c8e3f0e5635c409880c10e4201740198e4a8e43037c0be8720917f00fc04643cd879a1abc1be46eb83b200c4374c25d1fea0172365c5f1053d0b7604880871c7e34a445f8e15032a0f2c3958147048a35c465c818505ba035c72a8d2908f2392a16ec02f009202dc13b82a700e2074c03f86e90dca1bac7cf879d0d96018416e84b10a82395245fc0b704ee0a9c3f5c03503b21f5612e8fd90dd601fa385c1890f391bd602e8f4d1de50e9635986750a461a920aec74d0e85046e1288e3e812302440ae811b1b96396c74181dd0562097e1bf832f0de9046e12f815d0122046c1d28e671cbe34bc6f583bf1b8612bc70c80b7030e0aa419787eb198a00bc3dd8e930faa35ec097827300a20d241a080e700860ca408481791e06197c1c8870b04351fae6978deb077e3f74257c2a9088f02dc01a827b0fa9046e048815d074a370c12f8d2f0236399c1978447095e3312370c0d7098512be01780b7030e01bc154804b095e3d1c3708fbb00c2120421984ad1ce6035c3f284c2895f061c154832f0446089c00580b700de0aa402584af1f9a1fa67ab8158895f00bc05b84af0e431b6438281588e17156c2ac88bf005912be3908060888f12bc05b82a9006a075c13d82230e3e1b9c03f411b9cce0d5c6bd832f016e0aa40c3806f01be111c662802f0fd2012c11187231e8e3c1c3708fbb0236120426980610d9210cc20683e9085239ba223c2a9048a111c70c43a582ba0774154825f01220cbc1d28d1b04ee0ff612e872d1f463c021d2c1dd05520ff4130825d06fe09dc69f425f82ba0244197870b02ba024412f8dc31cce061c0438deb065e399c1548e5f074a088c3f4c1d7048e38621d2c3bf07491f9629d85411cea121c739472189021604219840f1cde13a42174087807e021a12fc15d0552097c0258091065e01c40ee87210fca339c6e88dfb017a1eec0be8f011b221c7c7a38f8b1f76097413a8e23027e039c01f80751fa63af42488eb91d2a039c02883490682197c78183f700591f9e1308f8b0ebd1f960ee82a9065e3c0438f87231f161d8c130837f1b5a0efc0c083a88fbb19f41ac472183ba0aa419780c90e423c0438f8f8b04ba09cc13a8f671c451c8619780c903ba0aa4780871f1f16098412e837f04e609d47b38db084bf0574048832f04be1c2e7418dcb1cb61bfe158837f03ba1bd613083fd8e5a0d7e7d1822286af0d5c32d835e84bf097c39043a58e461d8c1d4425f82ba0aa4048832f03ba3c0438f8f8b04c2097413a86f506fe1c2a0aec091065e36dc7238e311c6e0dfc158818702ba34a413b876504bd05766db8e47030e38c4158837f1c6e024419783fd197205746f283bf074a1d7c7c5826100163f420aecdb702ba35c48028db702ba35c40c9818706fe05c406482b103963e441de872f0ec60e921fecdb71c8e38c471b86ff07fa3792361c1890d851bbe15386ee8e630ac439847d580da3dc23e8c06d1f811f360258f428e83012c3a047c382fe3d821f2c2b107c9096e038825a8f830ad47fc47bf82fe3fba3ddc17f1fbd1ede2428ff28f630abc7be4061808e018202ec04700b9017e023805e82af01bc0ab42238096088a12ec07104b905660378158883b013420e407f80da01fa20dc04d083510860268420883f013420f415b80de056a114c04b0451089e02582268237012408d411980920462130c07104c1115e039845684bf01c412f47518fba1d423d1c7dd0f451e0e3f487828e671fa439946c78faa1b1a38dc7d50e351e763f28fea8d831f9436047738fca1eea3b8c7730ee11d2e3b9874a8e731dcc39c47918f3a1e423c2c79d0f091df63ce877c8f5f1f343db47ab8f9a1eba3bdc7cd0ef51e963e687a48caf1fac32b479b8fd61ec23b3c7eb0f5513463b384d08f331d9c3e147978ece1e6a3c5c7670f151e363cc87c08e2b1efc3cb46cd8f7e1c52362c7e70d89195e3e8865689a31e34268400f8d9a003a364c6c9001d1b1e363800e8d8b1b1400746c18d82003a749c0bb008e3a4a78bc37f030e0ac41d24f0180963ff2779c0df00923d6a777c0791e31132e03c84ca9dbb14ec78b428780f20a1a230c07b08c1) (ReplayFast.packedGroup 6 0x98234cc0cb00820a347b2415786fe061c0ab444b80c6093471f44158bce2c9a1aac2bd03464032102c3eb0835018e10280631cf90a76093802908510a5e1978f00852b1b9c3884063840a018c72f424586aa0d3432f411b894a3d6a048c5590bd1018e1028dcd023607741548063040a1b9438d80371d39018e1028dcd040a34e4372817d018201c408d82a900960814048824519b6018c09781311b12067c0738125024e3f4c19784e91d5e06ce7808cb91d49018e0be8297018236240cf80e7052a02640668ead0366018c09f8439024e13a475242959d06387c01f80c11eca077403882a9009609cc14a825d1c2a1ec47c58fcd0c061a6214bc17d01820a5c04c8097036601740198e9c8367030415481b2852f00fc0be870902163d32122c0c70dca046c102814b089508160488205052e38dc6e58e5b1a6601bc14e8def02fa02d41228ccf0e4200bc39584151b0109166998e37055e37bc05a8451048a3872228c2790fd50a7672d81dd055e34cc14e8ccf0faa09e422847d5805e02cc3ea429d8796065472d82af1a66033c122814f03a6387413c87eb017215047484297840a024408d82a9052e030414e8dc31a36077413b825d0e5a3e7c3958d5704a23244017813100b90a7614e8cc51a5e38b409887e49c5b00bc0be80c11bd701746dbc6df0d9a06ba6bdc3030705331615481dd198a00bc38d4cc58e560aa4060806f02fa344c06f87bf0066350a3dfc13103ba012c02e86d90df23d643ce86c10f7e3e1c24083e909a6106479f429d853a0944662429d9af6094414e8c6e9af70774154871b04a231ba38dc0c104ee1f5214bc11b0552081414b8dc31a36077413b80b70e363c64648471b848a1fac6d8429782360aa4025820501221b946978deb016e0944662871b0fca04bc1e5819500de06147bb8d2f005e39cc14b879d0db2018421d8e6a8e37094466280b705521c6c3f2c72b1af51c6e017805d0db20f2c0ca806f009606143ce82971ce6035c0a387e503a5046e6db811b1c6108160488251040a38dc6e58e5b199e021c38d8dee9c33126421447c386321d143b583c08e371c8405d817d0f861c6c037841581be10523e1c0331d0d105615781dd0096017436c86f91eb21e743608119082a3e1a390c1310e371cac6c04451848e38721e6c49909850b7632386410d2908161288091040a38c46e18cc500960aa403780bd0e5635ec0c280df010e37ac3dd832f05ba39cc2288e19065200fc0448295029a0f32228c1310096075c7f080310f861b6436d86c509021be47ac83e90232089426984170b0210c473742dd8e5635ec6e1818500de0a5c098879d0db201740198e6a852f12242438e770d4639d214ac297052a1a52102c721019a114412880911d620814648803f0e56355c098817f0e1108163908eb10182114404882dd0e5638b4098844d0d1a081413a8f5e840b0774153825d0f62385439685810c4a1c6c2e2856b048e359c01882049c5b00fc0be80cd0e131c2406080cd03ba012c153807104ba38543968f8b0c4a3e7c7e68063090210cc26247219c5a032412880911efa3d8471680c91efa1144048872105b906ce36c86df1ede1b341de81b28e4305f405881dd00961cac7a8872b0162091c7418d670e4201740198e269efb1b946d64f4d8e1205f406081dd00960a9c038825d0f623d343968f8b0b02368c7cf8f6b1f9a037c03187bf0902103c21984d3085e3b2a716c25101223ac47168f6199221cac6ab81311d06091c6d84e2d9d62114404882dd007e05f406081dd00961cac7168f518262368c7a88f5f848e359a7a8c2a700e209d4018825d1c2a1cb47c58f9f1f9a12c40304e2d83ba012c1238e8302fa030471687091e9b0a9c038825d1c2a1cb47c58f9f1f9a12c40314eb18dca021c6d64451823636da225c03b00d205f40ee804b08a200ec0348709089532ae013821a88970304153807104ba3e2c7e68ead090a112c75242dd8dca046c04882dd0132025c06380cd19f603040be81dd00960a9c03886e91f761e747a3870f04460cbc1dd83bd03610b760a682dc87fb1a6c34a42dd8122046c3728251007e03040be81dd00960a9c0388eb105ba33ec3958c8501be00fc1538f5f19560ca41fe81770e120774153825d0e5a3e8c111832f1e990ff601f81dd010a3d44139832f07f93d7e24081dd00960a9c03882750f62097470a85810e5a180c67f86a319fa1244679844319d610ac01c83e90d8d0b7601f807503ba012c15380711d6212042438485091233f46798cff0346015416e4eb19f763f647584e678a6e138c28985349bcb05f43978f5f02b135c619783450dfa3212377ce6707751ba6243848919fa1a8c67f46e5823607741538d71017a1bbc3728de51a3d1b963778d7102360244374809901ae02f40ee82a70dca3ab469c8277005e097470a872d1f3e12cc03046e5832a02f415383cb0e563dbc3728f611ef709dc017807e9ec3065402580711a9a344c0c283bb065e3c047a38fbb090e12247b04f7180ba00bc69c4f6f83ba3d647b3c223065e0eea374c6ef1ae202f408d81dd054e02447b3812f028e34e413b802f0dd13d9e05e81dd054e3c647b38d391a9f06540ee804b00e20f2c39581d31a2606142a0853b1a9a353c2438fbb0de63d1c38a8223022a146a7b3c1dd1e323a0c69182471a71))) (q (q (ReplayFast.packedGroup 6 0xaf415780d5025e072c0e981710e5633fc0ee80df07760d1c359853b0d4a1204197804b00e2353c7b78f01005e1f5436c8f470d9209cc03083e908120bf421984ad1d96184c21540dd825e339c1c080dd02f6064c0cb87fd1d2903760978e9503ba012c0c386eb07ca037406f8ead19223624243812709da3aba1c0c2af03ba012c038838102f6064c0cb87fd1d763af42438fbb1fb209741398f631a7e08fc13c8e228ffb0abc0ee804b06fe1bac130872d1f463314667438181aa0abc0e581710ffa0abc0ee837f07ca098406f872d1f460e0467fcd1308a208fc6b34cfd9b4612246d34ce7855e0774384c3d50e123a5266dc0d5025e3dd23fec23f0ff9333e6d184871b4933161998f00997300f46424c9d85d63d92648ce951d5a3a9424286ea990b114c0344c6f857a0bf23b0c0df0ec11f9e33b86a48e130dfc3f387088ffb34fc2288e2286930d041a487eb87ee197a1e9cf6302e20a4c1488ef907a6073a3f2c1951ee91efe03882b11ea91bf61ca832c8dd701c4158837f1f551ba61268e5e822f045c14680b300c61ba41268d3882a305440e946e9822e0a3405d8063010e1512361c6b3098d1a661ea81471df2073a2a2c24d1be90f4e1ed83d30d29104e3588694851b018c127824d19b5055630a86a4822f045c72f824d00c5050e27481288283075c7f08f4b0445046e185832c822f112c03181170282046c209811b1b9a032c15e82af079208fc6d88fe102861b640bd8f6e82870af4157807100961bac7f082730db20bf43ce8f6f0d86068c6ec411b851a06240be82af03ba01c402581430a8a092c68f8e0d005e017436c8f591f523e1c130858102aa1b0435183e91c1e161c08d8e048a8b050c2a2828d02f60af415783cf0dd1050e2a2828d028605f40bd82bd055e3f8436c8f6f079e37d22a2c28d02f60af415783c91ede1b647f0805d00661a62146c5450dfa0a32390c4870f390a361468f710dbe1b340d78df48dfb151414682bd055e0f3c0ca86e99ede1b647b8428d8e421ba411f81dd055e0a3412e87bf0dfa1b7c36681af1bb91efe1578071006209e46898d1f01be1efa37ecfe100ba00bc69146e98e420f2415e82af032a3dbc1dd823f0db20cbc7f086fd1acd151615785450db207747d4825d04e6032c01f8f648d3308fc71345459fc209340a1c6991c3d050608b814100c6112c0a184139a360abc0ee828d04ba09e46d8823f1b99050e6e88143030236b420986d91fc236c40b88fbe88270abc0ee8f591f523c041d18260828737440a18dad1b9a0abc0ee84130db21b7c7ac8fa90d9a3c047f6826088273f8411f8db0828737340658dd1055e3fec6ab81710285055e33a86b30a461aa20a1c1930285053e0d0812482870f540a181ca8283045c2258063029e055c0c38415028234fc017805d0db23d641c0cf01065e403a0a0c187082a0abc0a08f6282af018c2258117029e0abc0ee8157051a09841bf8d3f005e017436c86df1eb21b34780832f201e06bc6fd428d8e5a3e7c02e8033005e350a0abc0630896045c0a781571d2a055c15781411ec637ec08582cd08260a3415781dd1fc21b647ac8fa91e023e1c130866b07020ce479383c088273a4c11f80311c45053e0a781571b21053e15785451e9e0ccc74a80df029e0a3611f8e22829f0abc7a7833303ba01c402580311fc21b6437c8f590f3a1b0408c8f8709020fa426984130b0210c475c414184e60a343758e22822f112c0318117029e0502361c495090e376c31f8dd6829f053c04b80d101aa036464e8cfb0d8605f415e82af00e2012c3f283bb065e3bcc78386e90de51f961e48cda829f093c0a786c3990a1c8466d414f99b60f2406f82bd055e0774038814f193a379412e827305fa35c41dd81a319fa1b0c24a848719fe18fc67d4721833e0af41e4834507751c762f686fb8c1e179a125c17d030a357a120c2af03ba01c402586f11f463d9a0a7c195079e0af41dd832f0df9045e22582af00c6045c06880d51922339c64e84150e39045e0318117028332441258dcc822f112c1578063022e050420a8721055e1144120824b1c3d050615781dd029e339c1bf8fdb04c232143968141201d053e15784510df60abc0ee837f07ca098406e872d1f46053c14b8fe2829f092c8088f00822f112c1578117082a053c390cce7193a1c761bf871d035d053e1278062822f112c15781dd00c6045c6738c6f06fe3f6c1308c850e5e064c09d876302e21c240e5411788960abc0ee81171a7e0dfc1f28fdb04c20374689872d1fc605067d18296822f05040b881168283112c0b8814e822f112c15781dd00e2012c031804f0e4234fc1bf818704c21cb47c58f6b1f9a045c2408d13032605043fe80ae8e430abc0ee8f8104e609743968f6b05d63bfc1258e95022e36222a2c187030a364220ac18702fa37ea0a7c063055e07740258cb9029e018c15f80a903a2151429e86aa829f02a40e58063057e01c40a787eb082a339c3f28cfe882b0b847c0414f80c63aec67d8d4d0e420dfc77f814f05260d5c808841499730b8c1ea8d391f02336a3f5c0711a7e35443f2c37f030e12247d5472199f63e046a6471b816600bc02e4711815a130a384c3bd07aa3c5c197900f20211c1635a86a68dcb068c1dd415782ae1b6402e8003000a0f920abc37f05621c147d481570016) (ReplayFast.packedGroup 6 0x3e8c20b82289aaf1f6c7714d518a9a3bb26a7c5751a9b3bac3414d49832a13c40e94d3f8c5634ce36887de9a470f0c7724d1f8a96154c5b64cff88c217aa67ec4a70d49166e27183f70d4a166c2154ce79f9601fa078c0f11e69336e21984c28db71b1436d4ccf80923da2662c6b30d4932462b0891f8cf6197a48ec57f0bee023248dc4e3122f129421747f5893e1fd2482c19b05860eea477c29301963d9245ec54b0add22a617583e691130834196486d8d721a52423c0e902c520b62f686948ffb033426347f587ea10aa3f2c56d0f461ed235bc6b70d291cbe225872f08fd1f563a583188f1b19f427747818cfa0d6a3b6c6bb0d291d961c686948ec31d6c3a38f0e8e63070c1f0472f8f361e02375c6bd05ee0f9a36ec55d0ab600b20e0c1c10d6624122e7c07300e2173a34ec1b70a8d1a6630b8615015e06dc25f85468813185c05743c38eda0f0a0e0c82d0d3a241437584090d4a185430b86a907321fd403581b70a8e13f425f891f015e1a641dc86c3111106de0e081b7015d1026337891f0cee222434e882d00da01c436186dd0d2a17cc2fa8409122e211c3dc8739050207f4082886c8dbb0e4434c88bd073622a2361c75b0fb63b9234ec9050dd601bc03888a90dba241437586c3123a23bc286882d0eb61d743ed87070e5e1a7434a85d50d491a76330869c8e5f01b40388391072e22f442386ff85aa09fa375c51f11dd1b0e361891a8dd30b2c31146c3920a01bc03888ef0a3e22a436186dd870e0e241cc83070d5219dc44446c380e601c43ad875d0fb61ebc2e785d10bf61934352869d8cde1a1448f469980de01c41c388a88a8b0c0c1c4444b80e601c41f2441d8fb61ed220ac2eb07bd102603980710be617b448b891b07cb15342e843d78946188a1e9c6750d590f2603a80c9015d0e9e1bf83aa8693400c0304347832e035c80542978abe178a14ac033086e1074801805e852335442c38d48851b0afc31f8261893a188a12fc0770a4a147c057801b02c9092e0cc80ed02c5090603f8295035d06ce078816282cf03a40c8816b02c502462f7809081bb14340b3406380c6037437441178db2018206ec11700c6112c06e80b1051a02ec05f80b30a8a06cc120812f07a634e2120c24b0482346a125c3d5055e0774120824b1a261cac807825f1a7d092e09780df0a82074c0ca83e51a7d09067b1817105260a4434c41b39a9a3ab409783d51ec605c414982911caa073a0bdc4a707f5037622582af03ba012c0388117025e018c14680dd02f636b40988dcd1aae039c3958fd31ba237640c082411bae06cc1258dd509223eec7a38fd90f1a09741398f01065e04a427582611bb6161c30642618152036431f82fd07ae1aa2125c4e9088604a41a48e188367039c7e98dd9055e012c038812709d237542488fbb1e8e06ca120cdcd0262355c3958dd1030204bc0738fd31bb20abc02580710e5d06ce0738297024905ee06e828d08960abc0258071022e04bc031817b04c2090434e80e70e56067c09281271d5e37d419784e9030606ca120c12f1fae126c0d182bd04960d1c0988d89079209043518da70926399c6ce434783461d8424d81a30d46383c2498e671c090986031811708960a3406e834704c2093474a4261825e05ec1d381a501ce10540ee804b0dd60984197812909d213ac20486c3092a124476746c39d9a124c76b44098156036431f86c30d510e9e20a82af009601c409783a701ce0494093832f1f4a098436e8ebc84c30abc0ee837f0eca09821d3c41501b2077402583a70dd6120420481311b4a12542488da71b3a18fc7de434781ba018c08b844b068e0a321c0c5671ef10d1e0978fd7082a0e9c1c0840882f70d1c0bd819f0d3b15141c0c131049a36220bdc347055e012c038812f070205ec073872b024e3abc6fa8ead09a6060c34e417b857a092c0bd81311b12333c37f417b857a05ec3984381825e3f5c1a382bd04960e043b081310dfe36223b0c2bd0e6337d437fc3c904810e067a181310d4633f21a3c2af009601c40978415068e0e0407381a10dfe3aec75e872f890e3eec3798f470e2a3c04197812909a6145a37fc1dd009604bc37586ff065e04a427487098e12121c2488eca8e133b542428ecc87030d1c0558415055e077402583a7034a0dfc37582610e5a3e7c7d184090262368c2428d9d09c60e040198d9487030abc7c380610b0210cc2174347882a0abc0258071025e0d1c0738125024e0cbc26983810dfe3aec75e869d890e1bcc38a8516870304bc7e94347882a0abc0ee804b074e0dfc37583470ec2333a1a3c1dd074e105402586eb09020d1c1de84090262368c67e8485057e3674271869d0702032c23d8d1287030154057802500ea10c46898755070110260ee82af06fe098439787631abe0ccc1d543a79bf604c46c84347855e07741bf82610e5e1d8c1d3417b9c16121c70640dd80c603741268dcc81bb018c06a844b022e04bc06e83470fca018c08b844b068e03741268cdb02f6064c74a82af03ba0dfc3b08d8887031cc413982fc868f0abc0ee83cf0e110376031811708960a3406a82af03ba04bc06e83cf032a072c0b88173068e035409783cf032a074c35982bd1a721a543ea853b077609cc33b82fd0c6e1a921a3c0d5079e04bc0ca81cb02e20af4157872b19fe06141208195079e)) (q (ReplayFast.packedGroup 6 0x244421980a7012a132448586870fbe1b4468884b31215062e403880f00b6044448887f10866029c051809500aa014c0288fbb0992242c34387d90fbe1e843688d11087612c47248d930ada0934098854b03c23a146fe8f2d03a6062c1e58eb49a23028c04a805500a601446cf8e530c6604c41238e071f4e07340e98171077a3442407c0551eb63d0c4074fbb822224442d789031f6b198c2a586810fb21e84749484183fa0e5c4204fb180aa013c6748fb1080623f27d8c055009e10cc05380950b72132448584b319e93eb63ec8fab8e8a3c8a7d4c2dd09891f360bf87cc87e707840ef865687e3161c15b86f10eee108400683f307e23e7419a83311b931a0432b87d69af3006c00886bd0d2a1d941c88108995f10cc0278d79009e220c1238cae9af3091c6564c9380a6013c65a45898efa1f82071c08f049a3342047c051009e321c0bf80531976075c060808f01c30aa40228fcd1f763cb43628f470b12161407080e30446195c08687d70d022052047c053009e32ec1548051190e028c022801b011e103c245822519f61c7c36280df192612be2858f3487ab3d2c0a8c14d014602540298dff1c9a05440e683d502e23a241de84af1a8934462578d4a8deb015402880450dea34446bf87d11af11bd605d81310f761bd46e44fa780aa3d2c7154fa58b5e13227d0c745063d0546051809502a13d0e21980551e863e327c8cd85026237c27c6cea71f0f10dc74f4f8182ee02127bec6550c9e136a7bcc1311bf9374e051809500aa014c02881cd03a605ac1e58d931c923ad43e08dd29eeb153475e86869ee3014c02a804f196e0adc15a8cf90d4633927b7c5c5049a091c2c08ccb194e075c7964f5f814e007c7af4f6b864e0e4407d837c9ecf152c2b64e6f9cde1a1a7afc5ed08c521e615b82a919c218ec664411181460254027887902221a347af850503a63d9c21c8f69886a335a7b3c5050d1a203c4034f619eb63362088c1110a0a201a79fc38f05e60f9a088c68d1e7e1a3443c81111ebe10e421d80551d353d7e28088c8822313d4346887f11b60144027811518fd0436088810d1ea53d6e21c843b1d353d5636c877508353d462fb8f0c9e9f17dc34a47c386021f0a14ac3eb05291f563ea88bc9e9b04c46fc4f4b814e02542614f43814602540e981cd0722029c16e84c890f31a342e184f50a0a029c051809500aa014402785b30b7e13246c58ea719ba1ffc7a18e9f03a610dc79f88c1022a21e2407c05500a2013c6c38cd9026237ca3ffc80f0ffe10444004f4380a2013c6c58cdd026237da441c0a7012a220a79fc05300a20ec41ab4f2d85521f3201dc03b018e01a2793cf0508553c86253842a82ab1ac40aa4f178cee1a9a783c2ad016e1bc21d5c18f05720eaa77fc049031a3eea77cc3f90cbd04ee09d81268e4f142c77d460b82da211a16bc58700e617240ee87cd044a1ec439382d70f32182a779c0430afd3b8e1e186869daf02bc0db80cd1dab0e5c767c17901d23cd260ec4f1183930be25185db07f2118a60ec6b30cc619943308c2b183a147c35486a5073217ec30c8b97185e193c326850f0a1a054c22a83851bca172a766c79b0e853af63ec87a10ad93aee3098eb98ce61a92758c67d0cbd3a9635f8f0a9d3315342b64e058cee0ec47024e958a1a1fd42774e93880615b2748ce910f4a15bc32686531f2d3a463a487df1dc5382e349868f1f691f962a687e50b9522b62fe85530b95229e6598e3b086e38f243bc7a30f91214e43b881b071e01d403c8e0b03ea0bac1068211053e214c45385f1060222b4743c54d0ade1f563ea87a89c17206c03a80791c152096412881a9d0701d403c85f704320a82412c07500f20bac410c20d0531206e41088a31c2a206a410c82109fa208470a88251065208641288211229398e1cc87558ce61d5241ec3990d4d20ae13d8d2a904338344158e8310420e44050809d00ea01e403b8dd509ea05e441e85351a7a373c731837f04ee3a641e78e80904320ac27a88209d0701ec03b85150a2220ac27a88d89cef12cc3144e7580f601dc2884d159cea34542358d0e9ceb11bc2398d96905720ac1c884d30d72028404e866f1baa14d4352802100461a540828635062a197c2e985770bf1220e31c84c8904b220c6ea88249b5f346413c8dae9ce7071c1f346fb8bda1bea441ce151106199c70a81051e6221a2737c7d90e8a3c3a735cfb30ade399e3d287489bdf0e3c03a807905e637ba72fc3011f620c7270ac39100ea01dc70a4e5b86023cb47724e378e8a0c6a706ce0d072237440e18e319baa23a2716c02100260422713c7471f65388e7d88f0e9c3f1f643a28fb29c3b01ec03b851f0a2138560e181789c1f19b47904e0d8042004c1bc83710211382e17582989c0b1ad435445918b22197a6edc3931bb537ee36886289beb17c47864def8bea0a7a6f2c7af0eb91bee03d80790df537762a6856e9bb7083415043398cce0ce26ecc7590e9d0ce619c8dd78d0a1b5636a87e29bab01ec03b851282bb057419c4dd180ea01dc0bc48a9871e22a26e5c60f0c9536c6326865109b507c60f781f10cbd36b603882a71f75369e04483971eb91b0602581d70d81369601f80cb050a3d926cec0d5032e02ba6c8c4a7085d36063248d71893213126b3c1e304d1357e06f818500923f343788f9d0d8a) (ReplayFast.packedGroup 6 0xc7c21fce670ae9051e0a3801b00220c9c0b98108881f02540088da701120d7e2fa8694866b02540088f8085af0294027801d04e609a416b8c6304ea3192198cf951e450b5e13b827b194508a647188b505aa20ea071c279197d023e0478433009e038c11485370a82337c650804f05ae093466942d780a2013c644817f029a029c04a80c105ae1314194c6411af10b5e0278053197a0aa4346814d00aa33dc05380950022131416e8639064e369c682837d18e6124c2c3825f865e01b43a0422981c6013c114825f1a0210d4677425f811e038c11484330a7614e412f843509fe013c6498cd7090a0ca4000800505ae01440278045003600446408c990d2a1a340bf80c3064e0cc408482af1ed61bc4197835e85af0004242809500a2013c0088c8119321a340bf80c3066a330416b8f6f0bee15f47b28ca7006a31aa16bc2af009e0b5a194c051009e0ca46408c9902fe030c34683f3890a013c19a8cc100e20abc1f9840f1ede0b5e31a8f5f0c8633c467582d71995103e0538095009e007c00885f71eca118c635846f19d50fce2f685ef1edd0cd6052804f003a0cd413585ed0bde17647b7807319d50cd62fb85f505163dbc0368c6a86531a54346832906630294027801b002200741938109072e09a46604329866209341944331890a031425881dd055e01c4028804f003600440848695190205bc7b58c8d065e357a194c04f1995097e047853901c60294029804f008a006c008801d197633740a6868d19da097c34a832702120e5c7b5817704d20cbc6388cc7006e09343e88cd084bf023c28f80e3009e33b402780a7003e118467d80950022100c2398c711eca17dc475422981c601540278cf506620fcc071804f00aa3364346808f19ee14ec64d814d19d208a447b86650d021f643a288611e1e2262114c04f00aa33dc0518f7101860144641817f00a632dc66c80a5012a0114082832904be32a4647803903ae01bc06f88310cca1a043ef87d70f561e3c26d84cd0d8e1b2440186f11e8e045424482291b62162a198c0e3009e015466c868d011e0cc427888e486630fcc071804f00aa33640478cf70a76326c061814d00a632dc0288c83008a103c19a833106661a0467287d90fbe1d143bd843f09e21fbc4008f710d461a8467c848909061f4c1f684b5065232a401c81d7021912d642e8f0f1129120e02a80530a92160c2d288de881f013c02a853b1936030c0288c8302fe103c672804f00aa014464180a30036148c7b886a30fde33e42448f351f3a037c647440f809e015429d8c9b018614e40298cb700a2320c05280a3003600741cc852310f63c5c44a8f35191e1f041bf8483198633cc206c5df04e10fce071804f00aa023c28f8cf681c7023c219805500a2038c21d843709e213fc27e83f31da2367c29d8e070262147c40143f380aa014429b85410a7e3aa46d08e090262205440086650d021f643eb87450f1e3df41ea8695064e0c6c3fc43d5814e02540a8c6410989038e04784ff011e054429b805501c63d6c74f40e3811e054429b853b0a720f5407184f109fa200440a866507e61a5419387f91e621fea1f9c8150cca1fb405d805500a601442078ec11b2e3934208840d09ae1a043ef87d70da20fcc3e682b705523b2431686351025103e33284390d021f643eb87a10f1e36c42b6880d0afa029404a8011003a17cc2fb85ef10263d943fb826b0966351473682791c510f5602a818a875337dc21c8df2831737f421c8dfe82a305440c584391d8e1504700418b80aa3b0a0a8c0551d8602ec071805300a213c427f84fd10021fb440a8d991d42393c208840d0cca135c34087d707e61f34154824d1d15038e02a805101c610e47618d930a763de2071c0e31d8e365c29d81311bfd038e29b85411b3204c4700408f80a20444488818b011e240c208866311b61a043ec87a101c610e421b815109ee201c7a18f9082a310cc028814d100e091c1d48d971c5204c40a843a9814e025400d801109920b742dc832711fa2194084854b108215c2071c1111222023c48186630d021f8436987d90e8a062c3f88433014e0254029804f07aa0534403813502720ea421a80e31976132416e832710ca3c3c44f40e3886a103c20581110866013c2c38caf007212d444180e31a0112d60eb817f014e02540278d030992192466a80c101c1038e219804f1106038a1d4c17f0222244448186630d021f7c3bd840f0fe2013c0228c9319de11042c380c319e2093466582a90de61d8c154817f0d46338c19983bf07510f560478903031610cc029804f1966161c670888303c33da466e408f8316078421980a7012a013c0478cd7086a3e9466e408f8316078408889110fe210cc028804f029a201c0478c9319020f5467684850b5e242c25a86870fc21b4c09c817f0b563dba258c3270d290f5605380951f49023e0888433029a142402a80510cf213bc403818b03c224442d786870fc21b4c09c85ab1222242c34387df0da2029c04a843309920fac21a87f1009e23f420282470c66023c65641e1886e10e421980a7012a015402885af09923e346cb814d100e04c41ea82471c51062e7d88111122210cc053809500aa014c028818b029a052427b81011eb63e3471e8d871be6236c43284c90c92199473d86811f5a1eea0c5c18b11fa16e4403880f0222)))) (q (q (q (ReplayFast.packedGroup 6 0xcce2b1802c85af1af4325425f8b2a3c82114c0b319ce01720f0c7e7077505d61cb86bb06bd0546331854b1d7a1a0a0a3c50f08d1046638f822281c71c7c11240a78a3e151a052c6cf0d0d023e0c684d90231016616a83c4803f05d434a401d82fe0f52008c53f0d29002e03881dd0d89000e21980a7012a0044261800300aa013c00581e119b1002e008808f0a2a10cc02a8051029a1a34005401b9932327c21a8c9a8023000c0478055009e0164008801b003a33a464d854119ea021c23c8c6c803b10cc028804f003a320464c818d0a82051c676808709fa31ac05c83f2803b013c00e8541003e093464a401f809e014400e854118ea13640a6853f0866007c34a82470816097a00fc5150d26038a00ec4350922013c0228333193e063426c808718e20934668815100da0aa405b86f6803700440018055009e336466b8c97086a150466e401180b2000c047843300aa013c0c1801119b2335c248843519ba006c00e8c6905ae0cd40bb8228803b029c04a804f008a01b405a86f710f2131200dc04f00aa33640288c7f09b212440a8401180b2000c0478433014a01540278045003a0044674814d0d1a0fc46368037003e0c9c25a801b049a3dac6668269065e1f44661401f87e2007c027805518da33a423c8cf487e305340d3851508160fc416bc53f05ae1a52205c4b506690b5e34780a7012a103c2624011811e14540d3800305ae1a3c2a38059002210cc00f433380a2013c6408329886a321a16bc003011e016400883d884d734cc31441518f2e146a071c0a7012a1a3c7d4854680230294028804f008a00740088c81029a0c9c00d868d048e12d40bb8f6b18ee09341348c61065e00e463e87d118f5004612384d90a2a069c3488547012a00446d3825f049a0294027801d194a319c0a684b502a209a4071425f85ae05441cb82298726006a0a8c4f110750166001808f086601540298051009e32dc6598c79196a13640a684351976007c25a824709e20cd4126883b05ae32c200fc0a7012a3ea2001c08f0a2a10cc053809500aa014c0288003045210ec00f8e3d1ade394c0a680590a82378c0988fa9029a014c02a84b5048e0cd412687f71c26349c13d8e34803f08a40198003011e0154028801f04be09ac2a0853f065202ec0c1833302a2361a00dc01b002213fc08443d581760542199c53f0d1a029400d8011003a053434a8327096a042419a824d02de3dac134832f0de90ca60528055008a006c008801d1be605343468695064e12d40848335049a3dac68e8ded04d20cbc3e88de884d7029c12f809519b5097e00f82290876000c0478515086601540288ea7029a1a3400583f1028f051c72a4151826237aa00fc2290876000c219805502a2007c0eb83d5048e38aa0a8c229087610cc053809500aa05447c6401f8d1a05340478433014e0254126801f02a21a3c28a805500a2151c005c00b0a11007e114843b000610cc02a83331d1e08a421d80510006015421983331b3e023c28a80a7003e02f4154825f04d616042d582251e8e0ca477f848d092a1c2476985d508c50cce2a08f4a8653100c3f9425f814a025402a8011003a19042f685f50c6a3d7c12f426b814e029404a8055003e004400e85c50bde17dc26284630c46097e1358f651d963b4c73885d91a9508a6001808f0866025402a805300a23a6c6c98e49029a063412f8ec1017e121c3468329081637f40a385430d2a135c324824d0c5a3a1415486470446089419985811d6a17141e585f71a9208a2324c05500a6192472444d7811e000c02a8e9b04be0ca4760840b1bfa150c0a38695090e02fc0288d93031a014c72484d7022a093474282a90c8e088c324c1d7048e3892323c05500a6392415480451f463d1c3788dad00da39a46a0828b1ec518b602a80531c92029404a8011003a190c2f685f50c6a3d7c742826b1eca3b1475f8e691a8207742ecc5c91e31135e0018055011e3a6c12f83291d82102c6fe8543028e1a540a680a5003a135c2f685f50c6a3d7c408826b1d8a3afc2e48e6889af12cc409440b8a2a069c1f8c6b30a8d0ca602a8ec10d1a121c05f814d00a2364c219850909a6374c0c58131100d097e2198f4b000601540288d930a8237f409884ab1d36053421e868d0ef62054070c7df0d0d0166053809509921a34284805500a21a34277832905ba19f4193837c800710e421b808f0866029c04a805100b2102c00188010ffe13648008d96800710cc04784370872102c02c80e10d1a142424880a7012a014c028805b0006365c6b684c50c8e18e42a0832905ba103c6cd8d5d064e343c15b85870306097c1be400380b60164205843301c21a342848439086e023c2488053031a136409887ef11ca091c12683f11c9a38a474481d700050fc6053809500a6011426286390a8237841f88e0281c310e421b8433014e025402a80511f1a361407084c3026215046f8440b825e0534070c059087210dc0478433014e025402a805300a23e346c28e3b098a135c3248e7880b3023c28a805500a2002a001c00308163cb2005c67509dd000e15480bd008a000c378812f00b21ddc07084210016087c7ce458983ae088a2c1c2571dbd15d62c4843c89b7196c27744d7892201140c684d90fde000e05e82a90f3a333c36c800300b912d600d801107260e5c084448383fa) (ReplayFast.packedGroup 6 0xe4c7644ed38cde2de47638b390ce62dc433081a70d661a0c3ec87e30f421d143b8805914c63b3434a83931da32c9c7878ab492cb13fc4b243c3873219bc5bc8ec7167219cc5b881a707863cca766c5f716da347c74984fb168d3b2e3b28b271d933cc455a44098c2a1022763c1c313c1367615f8d9c9d8b0ed41d980ae9d871acc1d986a7057e382a75fc1c907c53af61cd83c086b7197432c835a9d7708ac0f94eb58b42197a757c0fb19ad1fce04c87f29d53064479a4ea18616324213ec25704f9396676685cc9c2f3ecc13a8d7a905739644158e1682c3058428742bb85760afc2f24e8f857609a267cc09719f13a360cc81269d17066407681249d13066c79a4e85894e13ba741c2c304e13a061ae8359033e049a668ccd11d1210dc74743a98752325a738c1611ce239f667785129ce31434287846302c23c12734c15f0a1d399e33d8e530cbd3956186830f0059394e18883130059393e24d84c29bf3390c66f8e811b1a1eec6fc4e4d8cfa3926189865e996f1d1465b411f823e0d5a71ac3150cbd38ae35181a106ad3896091878c81d703ac32f4e13813602ac0e94e0986260d62701ce7d08de34c2700c30306022c826fec68d1d3d37ee04081789bdb06dc05780811da9365e2f88ea49b271e8474c443f887e0c62640cd97190210e46c94deb967225f408a8bcc967f29f46368b3e9bd315347494c8d86360c7c1808c8c9bc72a840fe8b129bc315342e54d41894635026e9c3710dd5372635f85f90ec936c63338c8e9b5b07f47484da79a9a0cb23f7c5fd0fdd36861bd83e69b0b1a346c24d9b8a4a1aaa6ccc6b30d321a92420c4651081360633c865f066715841994d79993e00b26afc0e10add31de35e8c769abb19d42844d4d8412084c0164d4b86f21baa070c7a501c135266a486869913199c6444d499dd6377265ec61705d232f40574d458a022b6a68ec6af0f9e347429a4d4180f63fc269ec54d0b99349e65d87d29a4707f4743476f8ede0f0268ec6af0c9212a43e74d11894214d2687c7a70efa1102682c7eb086134062fc869489bb145426e476f8da21dba67cc0ab098533de05682c50d6a123429a86aa99eb19cc35347c585aa18aa3b3c7670f8933ce34783e699df1284231472d83b21b1c3968fc899db155c48f4ce985aa1b3a2aec55d041615fa673cf8519cb12842518c6099c7154c2fe85cc99c3199c3328aaa847f0f8411f83e299b712a43c94cd7812602740e98dd090833c547c2884109dd335616a83c099a70fec0164ccf8d1e1a9a209c5f30825330e7578ea108e634f265ec1bf07c532ee32a831a996f0bfc18c4cb58fbe12cc6fd4cb18aba155c7934caf8b7a1422630c6af18c121ce439831e995b04942774ca983fa2a42650c0fb0a11327e33d8c9b8ac6197a64cc553190d325633c865e9927104408a8d868fdb17d43f646cf8d9e1a0a647cd4d1d3132360fe8a6299130c046e44c8788221a143ef87ab0b1531f62a586631dd931ee180866b0cad31de17b83de98eb399c18f4c738cf60d72638c0a9039531b60fe8e5e98d70bdc16b42f985f2401a630c66f0d492c8e0fe88f786020c62020c0411eb923ae166829a91cb0fe42b448e38bf60e6480d48df892e128c32548d3892e118a45ac3f5093e118a44cc6390d49225633a865e91073c3c18d8301164521ee33c85a490f31a1c3ec87451e1e0c6c1808b268ff71fec34248739e561a1a437c36706ad21b61c7886c90c303a4084485d8736348a42cc6af0f9d215e00188d285130a241428252908302ac092483b85de0a8a3cdc79b0f8920c63598eb8903b12ac31448178d6a1a9240ac5530cc63722409cf251af5204678e8d7a88d3128c1628468901f19cc2d244d78bf6135a234c271005611a2207c663081e22b2406c0d70991200e7db86868fb71f6c34348018fb21a1a3ffc7b30f8e18a23fdcfa10fb11fe6090878c8fef1aec2a347f38152074a3f7c4110b1516c62d285b108511fb617982d68fcf1d6476f47d18006215a160c003103907a60f482c104e11f3e33786a88b37139c2cd4241816a09023dfc1870f7d1f3602587d08f8301b478343a785620e9a005c04b00151ee606c8d8084b70ac412d47398d7a3cfa09dc1930275146e35a851a850f0b0c143472f87263a0a384c6b11d751bd62ee8eee8c931abc78f464785823a32316c5af0b8210aa2ecc8a50a8701bc03885448a7f07f414044b58a7e21642a18871096a01cc03684b30bb2215416a88350bee17c4435886f08061cba2ecc81710ce12d41668e0b0bb20ec43ad884f0fb613f477288728bb301bc0388399070e21422a1c5ed10de17cc435844b0f6a1e8c2a6856d0806216429fc4fb10cd12d60368071096a21c42fa85ed0be620d4437886b08961ee439c827e896b14fc43784b50382150c22585ab10d5150e3d987c70f721ce43da87a30a7e21bc036807104fe20d42fb886b0a9a15b423b8632896b14fc43780730bfa12d4456453f80da01c42f8883504fe17bc43587350e721f6c3d187cf0a7e21cc31984770ada1934340453f8e6a1e8c2f7886b0b6607042a5856d0806140442c451b87623c5a26bc3991e2d12d63d987c70c55123633a8704881f1074342440b8c660fce699868687e3128c16285df0c450f56294850e878b1acc3544229805e08a21afc1d7056a088a19ac19d108d)) (q (ReplayFast.packedGroup 6 0xa9c0ee80e5001520f633387df0d05202e41e85ab133215344b782571c46193c333866512c62634405879f0ade07d40fe895502360e54498480b9f32202a711c5ab1332153434087d90f6611c42e84dfd92f61ad43b2483d8b563dd44cc480b84ae0e240a983d513251de628983350a1910861e085fb10790c762d785ab133219cc18e85630cbe0c34188895512c625bc7118421133d0c762d785ab1332108418e80f7126110864ce85011306130420184b31bf90c764058045063a00b40818930863b16ac4cc85af133a19cc18e85f1133615342c083e90ac216d44c184c10a12100c2598e931192134c2138ec10f4e1e842fd85ff08421df43e385a5046e1de422086331c521b8c05e8fe0863b26644a185f90abe197c17f8931020a040c4aa821b03fa0c743a587e31c521404279899f1dce2632714c99d1306130420184b31c513de60fa8eec9ee3186428d4f6f9dca258a7b5c0cf03993af618589631d7a25ba6cec4a91b393d8e33a85330d513d360238f4c9ebf293c5618257161d3d36024804d19051bce02380bd054e1bca7a5c69302f13b367668fe0913f227c1d88f1707ba0714204435598c20d543244f4581d2143a7a1c36502353cfe05980609e7b188c25486a89e5b0b141384f2b893210ba36bcedf07361b5a793c6b51d8a1aa232ac65509bd025604a86329e3f009c0844f1981d6042278ac39102f13b4e0f882688dab199c34086d5066d3b460f884ca9d9b3f9c16d4ecb805e017a763c6670cca2cf2746c097015613121c2c3070709375e17f83849ba706740b1412b834204aa6bfc07100de345a076c0ed1d19127e06781d28863127c1fa84309adf11ec14146c18bde1b02071c04900960cea005c00b01c535b614c8d598076094a699c51f0a1d337e09e8c7981ce04a2488c19f0255242e0de83911a9503ce079802c9207143c28983f919dd23f633a86a511bf14a446dc4a108c12326259840310ef18a443b856c917311ac314461191be18442f1489f83720ebc1ee45758aea1a02432c38d10c921fe22f850c90cb0d8c08d4827818a121c79e4807871e0bcc35e83e28fff1ffc2e547f18a5214323b3c1f505451bb60c881628917011c37643ef89160fbc20d43d187a20f1c34a46c18ab21792088c1110ed518c630785e48b0b1d9c2c545718bea3c3226ac6651e61105e1c88136844308842c641db9b1a3d3466f41378d7a20b208bc5df08c504463ac80a386060e12022c0031192011427988da812b34cc3414045808a076c481405383ea21ca028c65d0cb20d72022c04510fe04444888665000623242de88fd00a20254432405180a601441b2830b0cee0d7204ac11112221a0c3ec854b0fae227c02ac745060632ec32b4045808a045440380030a062322022c0031192140c0518045060e227a022c1db1206015420b80950b0e1614051821f0222201c48886650d021f8436987df0da21f643d0800311921f4c2678135026e011405e86310b82242a022c00311921fc40228116826f000c46487f1008a04dc08bc1170db600cc2b885bd11f9045e01886c1022d04de05f80c3026d076e00185b51191028e00188c9014616d448140a390fe044448886650d021f643eb8095014601542c281db09aa0d9443287d30606227a26ac05300a20d7417f865683b7025402a858700a6014426a81db06ae36343518d8e83b7044448886650d021f643a283651976219202ac1111222199434087d70f1e1f7c3d58003119201540288d8709be093422685c10ca235fc6cf890b0c4e162a051c67710fd025602980511ad6025408889110cca0db41ba887f1ba6219204ac05100a60444488866509a614242198d6b00a6014402a8d6f009e31e46b683eb006602544328105104d02564038051009e014c63c811112221fc40518095008a374c43f83671172074c6ac87fb1e5e06ac0ed83050db71b6c0304dd38602375c19d4c8d8d623c5a5a9c30707360cda593c1f104e10e9e0c383a694c70e346e949658d7e3d12234c5df08d11ee622287b88f9f1abc3e7413b81ce04ea086c04902191a66358869880bb10ec019805e800b01740028224911704fc745479985e20b8c05743c387861e645ad80a78d66029a3e7c66f0d4a0b2c3e7479989e2222c31c8798911b00f4034488b8f3217ec5bb8b5309563b1c3148d331dcd1e6644583a516a61e645bc86651dce2c9c3ec874513c232340828ab49117222c3ccc53718c11bde37b87990c19222e359888b1da61a92445ced316ee12ac5bc83a516a6199434087df0da218cc16687d90f420f0c359888b12ca223459c496587ce1a4c765488d8ce62dc435982d514c63b3477b89e091130e4c444488b8d661aac3398b7116ee12ac5bc83a516a619944b286810fbe1b4431987d90f423c54097888d11163b4425e8ec516720df416a8a6307263b3434a4ed18d661aac3398b710cb612ac5bc83a516a6199434087df0ef61f643a28f15168e131476c8099012e100c5b681e11e6e3b4278ac525092e14345ad4f078ce61884353428d851a1aaa777c3930d293bae293854687870f0c763c4fd16f10f0e1e18ed3078a3b1c1cc8b39034e3b8a769c51f16b53b260e48ec48787198433a867316e219bc5bc8ed316ee0f0c5a986b30a7613ec3558b470bf6321c2dc8d1e991b32342dc8b6c964f1acc2fa8b270d2a) (ReplayFast.packedGroup 6 0x264638408b8192022a802c60f0a35400633986a88ddf1bbc3544f55833e0b1c1dd413d99be04f43958f63024902fe05f84851ea93a8601f817883a3024c04e81d09af3095c671436d86da08b41d6811e8b9b17346f2838290db17c4436421986163a846bc41918dba08647f1416581d206440b24ffb8d7620b27fcc6750d621a9a7fbc5211cd13ee66648e7f087639e260dc14b1f2120ee2fa820f10752d3630786a6942f010c432498b86362bca46bc3f311ae2a343318c350cce2d5c2d58c330c9a36b4579830b06ca357c0fa86fd1441235e1f9866716ae193c4788af30cc630d42d58c330c9a0c6c3a487a50b6a3a4c5fd43f38cca0fcc1d288d715ce199c5a686610d66198c60c86a50a4e08c41b28a170202262a50bc30b06ba04bc46cc0e7024d235e1f983a50cca198c60c8667169a16ac60b86610d661a9c35285270a4a0edc46c88d71b5a2a1c6f68a1682671a1c09986d30fc123c61c9820d1e850fce7fc8ffb0c263fdc4788c1b17f617ec1f98e769daf0e34185886506c63ee41ef4c1b9ff63fe43098ff711e219942798c1496b70ec40ab48f18d66187c31086650cce400447988f118362d6c29181571c0a0ee41cc8bd70d0e3b8c3f181a70ee2151c51383c11dae0b54549500387e618a2800c5fb0c9a1a1c3ec87df0f661b442e58ffd88da18a27fcc663186a198c3328ff89ff719943318619186a3fe62788c189fef307461c4ff5805200640844ff38d1e1a4c1ef4d11833a34427f8c19d1e693fbe11c83dc9fdb095c2088e5c8e631afc1c887309fd70bcc1ef4fe98abe15642e248778a9621da39bc73706313f9e2fe86289fc717dc2bf4fe18bf61b027efc5f10bc53f7632e865906b1063e243818f0f391dce06087729fb70e441f14fd1857e18fc17e472181861c827e6c5951b2102fe21c80be8ee70ab4378473b8ee61cea1a7c36d07b90186058806083d707ac1a782329f5f15642bf425f8b2a097c31185c507ee17bc2bf4eb5889a131270cc0d91f5d1036162840c853b13a414e45a38bb6051a2cfc59f0b46197a2cec59d1d69177634f85dd0cbd11162228e189f97139c2164faf857e3eba7e2c01900d13f061fa825e9f7f18fc264412d833e04b27ddc2cb04be129c01280ae9f6f03bc32f4fb183020aac3ce42b180e20ac437841a18342049a05fc0bf00c11d863b080a29ac70e5c26545918b261642685c0fb108d139e273865e9a0f341c13c82751a15341e68382771ac53e9e72987809f4b1ac47b14f759eea0a827cec00d08353e56760865e9f23034c446411182220f0236bc25705aa1b5a78ecee51e3a3b7a6edc07500f2376a7c6cdd511893e0603a80771e293dd600980231ee91b2e03a80790d953dd6177821a9e7f00bc8018f3e9edf0e3c40d415d8cda04540ae4ca5814202746ea84fd18cf13d429a4c6587761a9a631cc65194a318c13a8c66994b09dc13c8ca49e930bac40d4cbf813e027440d83ba9947095c4154415871e1052632cc65194609ec65f4ec1805600a418a46b78bea1ada64dc67319353af63328c8e9d0b01e403d80909c970a840658f5c9bfb0e4c106829a9a9714a4725499b9bde206a4ccc4a30a1925ee29889639d0a1a920efc1d703be0c62268c6530631003e268800e92873d242b648b98466094a02ec0bf00b920f60e38d4a82ab14c40aa481189de13cc79048058606095c1c446f78be2157c2f246c386e231da276c5fd117222b218ec55f0c321792005c5b3133e002c2d7899d0b5626643398581107a266c2af86190dee250c18e897b09da1a441c986a706fa0cf432f431d9336186400585b3133e0c742af85e504aa25bc33986b506ce0dc43538955073220447b744ed907a266c30c85810b5626642d7899d001616cc4cf831d0abe179412a86f7128625bc27683650d86258c3f3876a8d870d9410689630d8623aa37bc805101236b44aa836506e2258c4bd866705aa0e7e34187df0fc61b443b880591dc218ac1e08181018612241cf86f6907b16ac4cc85af133a16cc4cf800b107a1ad44bd84ed06ca258c3338683191e1f7c3688dfd128638a623b8ee09bfb20f434885ab133215342d9899f001613b41b289630cce3bb40fa831d0d6a25ec34187d90eb21f8c3b8896f11d70e6c76f83c104aa23aa276c5b309da267a41ec5ab133216cc4cf800b1bfa0d9c1b8883d12a937f62d9899f00160c746fe836509d9388e2a6880b0d0537f64bd899f12c60df433386830d2a1f641c987591286160c4b7400b801616cc4cf470586ae38247e943ed89c61ca2005c6730016266c2af83ed12aa1c144b1830b0cbd2636075802c8e0b0fb44aa831d0016266c30c855f0bca37f433382550d061f643ac8edf12dd0fb6005899b0c32157c18e85e504aa19cc1f689631ede0c043ec875912de0e0c76f83990e0a25ea1f6c00b133618642af831d0bca09544b783ed073235ec3ed875a87db08c430c855f07da0d5a41ec54d12c63dbc33383010fb21f5c32b87451975202e3ec80550fad002e00584ed92aa39bc4b743ed8ce6169435685b509da12940d0829c865b1ad41c783b10829002e40589430016258c18588888017202c4a1839312de16ac4cc854d063a160441e87a51d3215bc0fa8039065a002c786897a80170c1c333839b0d061f643eb87e30eb21f4c3a687711dbe0e141f68b531d7a))) (q (q (ReplayFast.packedGroup 6 0x144612b85cc81bb037428850b5800602ac746869c962f19dc58b501f8bf6407a859c0030ce6306c79350b18cb619741868b4d099618c2857c2711e5a0b0c35350ad8d623bba3e1c39b0f852c5e00183b1162d3b560018ed4a04719dc8114ed583863b5404b80ab0a4e3c9a84dc2571db51c7638e909b0c6142ae1c68d949617000c58183b520321e645854d95800619dc6ca50a99f260f9a752c0030d6a306c75281c31bf63a847a58ec511de0f8a40ec0030ce61acc4188c1b078a17ec165881d0d39203e2af86190462203a83bc0030d26406417a9076a14f157c30c85eaa14b19cc30c8ccf20d1428e15d80cb05f921fe001887f0059428628f86590a1a176c662509f938a07f4506509d8cbe0e060018380998b147c6624da78006369a3a8c7510b0e0cda3b7c7c505aa1dba84dc56511b53f8612a8fe0a133186475c4fcf86f20f727e1c5f10d29122633786af1cd21bba12dc55f0c3217943478eb883b306045628095057212240618fce806b00d413c81d900fe3f0c12d4cb5996a1a027dbcfb7024d1fbe2a987eea12f1afc0e383e0a12b04042844f898d7e0e447c45093886e381a848c5fd0f8923062fb839707b122462fb8ef690af17ec41847e588da1f923e8c39705350b0633185fd158901163598cf48007000c27d80448007000c08282c080071f448488857008a000c27888c109aa2242848c4fd00893bbe2fa8eeea11f157c30c880e9bf706fc6fd508d8a5a143a845c4a10946205a80ccec5160540361bc9018858b178c2f482c51da53fe61838303155d3e96808891110b13d5e2fe85cb8b9618a26d1c3b91f49360e8068ec51ff134860d18eb89a37346c69d80c51a61346e05b80b91cfd1d7e13a8d20895f205c1dd43a781d212ba1bfc06d00e6346a0c3c07100da01cc697415b830e0e9c1bf875f1eae056a6bacd83077e35f268ac6b31e0d344e68a8d751a2611e46d150898912189c25b50878f421ecc74c84711159421625f864a84bb025c04c851f03c21aaa0eec1dd055e0972841c5f10ace09942f250818c8e3d041ac41178946045a385c06f0e153cee05e8047055a124c79d507f812e02ac26445cb88d6172a4c6ce1f0d011076799841d19c5013e027803d131941f603882a70de141ee06c84c8a0f307f46ce50778d7e3fcc76483e69b2b38141d883631b2941d61088fe2a0e707d47d950718a963a4a75dc2650ace3aea837c6770a3e0f12836c1531a6541ae2518462a0bf0edc78341f38ace07ca6a9cd5309e2417a6a9d06b1cde354a835c4f1072e0e4c4e550698c320a5a833ce53005a159c7584d539aa613c45cd506589461182831c07505314186103820f0059417e27a83971469354e1cb905e99170e6c1c247bb9b7236ac6d98d530f76322a82fc6910a52352c82b9054a0bb14a41ea86750d52416e0cd86eea0b308e40f48298a0af30bc28650558a520f5433a86a9112a06ce0cd81b2a0a73a54125c4e50496143a828c5291a960f5433a850d049613bc74a86191169413e3078d4aa09b196c593504b8a6233f2096c0ef0259412630c8cfea06b153402a500b8cb6205c35680ab015a028472983ba81ff03d407f802c9f7f157c81a413d81ce04f2379c0710de518462f686109ce3009c7384cf7815233da7aac0d91f7d0d461a88f54969b1ac45a64fd181b23f42196c36706593b2e0598eca8ffb125c3fe46318bda18c260dc6b32015113e2278c1a82cb05ac0b241558cea05526bfc06d1afd05a60cc8168997b1af465e46718cca321a2d8c6710b6139c600a8e7099ef0ecc67b4cb18ab632c264fc311193d41160a88a249a23142c688476980861da20a7c14f07a604a27b0cf611d4d40fe08180f70665181616886050c5540862fa8ef6a0070e6c5774d3f99ca188a687c6a70732383a58bc36716052c5608a8132961f0e4417a8b0b837e0f9a581c6b520412be674984031a1d1ade1cb86b684d709ac5814aef860e383a570c22d0462188a135caf904d52b1669f868284d71acc1354ab5846221ba4adc113021e3d4a135d03f09f609ac5858b1509662b82135c26b156a19dc35285fb1616400c58a426b92b617ec3338b0b162a09ac340495b8d560e9475c8b0f1e661f5c3a68ac509fe256a562caef0732383c1838ac4961741145708b1708062c2a58bc4fd162e2be43848b0f02a22c2e2dc8b0aa08f0e441ec504589f62c0a821cb5320831ec476f503f89fa2c5a57cc51f15f140f6293852505d21a8c20481c907b93fae1c786bd1fd540ee331880b1e6540e60fe87d49f7f12747df50378a5639a281ac619052e17ac2f88646a06719dc74050318abe158c138502f8d7e1d926b0c5410dc134266b08d071a11155e2ab8c94a05b03540e9502b9d821faa63acc75117940a66ef8d6b026232ca813c253204b0b1c119502387623b5a810cd950d51407e1cc86aca033071480b4faf8bde3eba2d0c3070fa513460fe87a10e8a13442b7459d846216842ce81ed0629405e17a83e6a02711342604cd38206334a31ec17f035d18de31e86370d294046272812aa01f3fd42b48f1b002e042221fc303087d40367628fa50811402e33985251f2f187c3524d9d8cc63e5a6cac6b507c20f7c6ce86a69aeb34546ca4d6180fa341c6b0827b1ae9401e03e82771055329e0178035006e329a214c7eb08511b9616386e498e3) (ReplayFast.packedGroup 6 0x3c9c672861b0c3e1e6c78d87028f371e6c35448c7876232fc76248938a4e216e31186aa891319d42988f96852705841c886b50d2a122414985f901ee04140818893118e135433a83910d6a23a442d838102f222540df81b511a21aa435385310c3a02ba468c3b11d8a3b04298861b2015231e33a8103020a03dc1c886b50d2a01d40b680871eca23bc1c083d50132026c7ed83e7112a3b4c1d8872b1d8233fc82486a3102122ce1c88b1689ab1fc42ea8d4a8527122407d8d5d01f604140b083910d6a1a542f884890526375444985290fe2352c70284d520d5224e07d84890a110af63548cdb0d4d0a4e07d810509120584149850905d60af242dce891ec63cd215ec0f702c21ad415e8f1510a73a247ed42bd82c20cb40b081b5037e03dc07d83910d6a1c344498531057a2c2c42988d51cde216a15ec161036a06fc07b83910d6a1a542f88e0d015e33dc14c81f50ed20af476088950a9239ac6068e6f15b9224e35a84ef2096166c2738f2700460c52149c48902c20e4435a869500ea021c040829307c60f9c650872b12f63b123cdc50d1d1112260b084891dfa1e6a3d6cf351e291e6e08283910d6a1a542fc80f7020622cc3cd85271c2a0e041c886b50d2a3b0c0e18ed30cbe224c76080f107621eb2459c51f198a175428648939c2a0e040e1879b0a4a149c67f80f10d461eb678a88ef1c151e6e0e18965078a02247448f148edf171460d837120ed1c061d98dec8913058435a83910d2a1c0477e84888e0338541d88e051c1614942938798891304141c886b50d2a17c470a81c309123b5428f80a7198a143424e8c2f0d3b3e5423144899c2a0e440b68ea50b8905ee65d8c8882c30584282817b11262eea0bdc8931812058434e8893170e1224181817b14fe07f43ea85b31809181612b85fd19c61e6c3e24489820a224c56d417b82c216cc082869d1126058435784f515b63bdc2f8817b170e0cbc3468983060612222c4cc610f9e34fc2864489918e232c5f78c05180e19a42a587d50bfa421c0fa87010ed61eb43e382d90b1a162c3158605043a162420c82cd1f46094c3788057035204e20bdc1610b66058427a81050d3a224c5c38adb0cde1abc3b788b3091229fc77b85f102f6054c48185130cbe3b0467748b3820a224c5c38adb13023c3c3a1874d06062d041cd8e0f17dd1dbe181876e912713f40b0476f85aa07f43e187d516891a760b084fd180516761db8d1482f72e1c4c18b4117de0e6c6458dd915dd05860bd816111aa2334757810510b60e5c2ce416181f605822e9cb1b14ce31b455c416182f604140b085090a52174a0b0c0fb02f604142e981610a12040c2e28d8105fe302c34387d90e8a0c6c56d42cb85962b922e9cad9173639bc61d44d5820603dc76087eb194213bc6c090bf0e1a02a4055819f0c461ab215ecb89171e35245c5417b8d66041427884d5057a05ec28f85270a4a40642e28efd1a2a1a9c6f686190a3e13c434e854d17fd135644988d51186135442d42bda03205ec29385250a3e0af41db8ded0d461a8408285d28d3b2b6473581fd14ce2a1426a8a7a8ba713c42e28231207e197c2d28ed105fe1ca42f58ad906361d2c5ff87e31a461a1c54242bd82f61a84081852709fe04141be86e50776026415e806901ee171481f82530cbe3b043b4459d9b5a20e2165c1fd150905ee359817b200217120bdc6b302f605cc2a38efd0d4a0b2c24e809309890b2e359817b02e6151c0b7850f0d4a1274165810301ee17142ca90990666327c7c28cd282f71acc34a90c50732430c33b86a50bf616740bd88b311a21dbc41c417b8d661a542ce90c50206041486186770d4a0edc86385d30cba0c441a58e5304361a74251817a8d3b1a7405780d31fa2094a2e9c65f0ba617e2863c6b3218a431c861459d8b3a3874462459d8be21acc27884ff218a03dc08290c30cee1a941db9019164e431c2ce90330cba0c4486484a3094e334a864c69d015e3864040829903ea39ac326854d171609ac7988c108b3b16742e250c78cee0cf432f903f0b8939ae6af8b8f1cd62b92862c09d216b02a485a50c39dfa1bba165c6b30d3e0b2c85a86eea0332e24606810515ba3afe18184f117e219947974d9b8d6a149c1748ebf08110bee29686aa85d30bec35a82e88c7f18fc80d4d8382aa360a174c2e90812366a804c2f52011000e0019018a0cf000c833476980061da2830c00320c103fe00180fea017000c805503f800640fa81ec00320792c0e0018b0285f3000c17c4cd38006334a0c8c00303211a76001869c8667000c1994d818006360210cc0030431360e0018d829f77000c7dd4f6d80063db270cc0031c313e9e0018fa69ccf000c73346dd80061b72804c0032011227e001889e9e4f000c793435580060d523ccc0030f313b160018ec49d93000c76440f3800603ca204c003081139560018e549ca7000c7294ded800637b265ec003197935360018d4c8793000c1e441b7800606da34cc0030d310d1e001834685d3000c17440af800602ba774c0031dd100b6001802ca1831ecc3d650bf8aca225285ec7290b4942ee358882c8c8b000c1c8851f1c3a25941ec8645097e12ec7628e0aa173183c358901d0d4a196433b850f120a18c2829c67520a536660018677078a0ee46cc50b78c1e147c66290a1203a19dc31889051a65)) (q (ReplayFast.packedGroup 6 0x306c83b83d89a2b17e477a4041819a0102686cb0300063b2480b4cff84ae3c7267bc149029a0f8266dc67f0a11330e28f90571989329633b8361045a2eea64fc529191a09143544c8d8a523a5230bc3b70c2e3232644c5230a8d31b627f8ca0982308547a14c0d842e082c0164c058396151a290c5210a8d300e2ac8e4c823b0da41d7811d06ad2ff6020829e97db19dc1dc85270d512f1600a8f64971f143c25087789713403c78c4b4b836a0e440af8b439d423d9478a4b4191b20d720d2c12303492cfe1db80ae963700fc1514add9aa60a82542c10715092ae607c833295533814254851a950b03e40164a8383922a061b38a4785ea0f72509c4fb0275283628e850d12ca116422e88d29417188430f80ae940f010c75b49c581ce0d72497ce491d01238e0e490168eaf0de43ab46c3871a1b0a46ac1c71f9d231622f85e28f63054c28747a385d61d7635f81c31fb51d5e35f8e728c6f0b543d84297a17a0a5a2e9c1f104dd0b2e29788590336143a09dc13b0b7e0b2a2b9c5350ddd0b2e2e98a150ba623145428757171e30340ae813b0d620e444168c11020a2b9416585730c6e2d2a2b9c2570ae60c1c1c4815311aa30022b9c54d0eb61d743d187070f5e15cc29f84730ba123160ae857102751d5e2e98a150ba604ec0ae86451801174e2e9815d0eae18dc09d86b102ba19dc19683b11dae1d548028a111362283c84f88398cc635423abc13b02ba20e42e987570ae22d045c38a0b17f623140a988d587aa32823abc839020a282a31bc13b0a360ec435883910c6e1d5a462c30714fe2b6c0fe88c51cc63e6a462ca7f180a41e456d48398ba6057409d8839125e238c4e28e05118a23524e2c13b140e04ec4e2909f14120c0c6ce851f0e12283a503c4f11d8e15c47988a4691c704ec0ae85710d620e348118ffb11c62f141838a111412095c28f8d330a1a054c22a8389131337941f248e389e23b1c53e8a8314ae147c699850d02a6115434087d90eb21ecc1c288e31bc124be41c89e691ab381428d8367207920e609d815d0ae2174c322810510722cfc56c4839872238541d88e051b36146a2e9cc030ba62b7475f8b888ba70414506415d82ba174c605415d82ba174c27f89888ba7235441c85d30276281c4978b8715b6261427b85af15022fcc0fe8e1f1dcd281e09d892f0d62408450549858a9640ea497c4ff1071235641c84ff180520e62e9815d027620e449e86b1204224ba41cc94f1b5a26122e9c15d02020414497415d82ba282c0ae813b020a174c41c8c0a919b095c69e48398d62408453f8dad15b51c7609785088ba7300c0aec4f11686057450a8a071dce1f5c3ec8665138a283409d89e70b5e32220aec839065e233409d817509e2174c5428ae511aa2fe4591830102b9174e41c832f119a04ec0ba84f11dca174c3ec87d70eb21d3438e897b14e631b4564497ba0063b7c53d825717e91c7609d860f0bda42dc38e86590bca095476f8bb89073233409d817509e23e344bd86771b321c7428f8c01027605d441c84f102763e3450986b11b32147c5ff825715521f647738bec95531d643d98d3d0bf63c5c1cc8d7b15b1284e6d68ab8907320e46cc851f14f925ee5548a571636284c0fe8e1e919b23344bd4b4389e2041450a89f5140e3b9c3ec87d70f661d345a189d52006279a5a1c13b0d623bbc33b89b1141a04ec4f3871d1422095c69e85fb198a28224bdc4f102762ef46068bf11dce2ff43eb851f0e9a2e246cc900316851c76358860f216e135e5a686a51da21c7209dc13b141613f426b476f871a38146528d9489af04ec26b897b193e1dbc50a89c50cce0c043418dad0fb226c43a28f0d0be228442a68d268edf04ec50584d70d6a1d9409d881f0edd327e4bd84d7027627545e28a15138a0cb46d689b0918b147c4624bc5871a207c6ca89d48edf3bf43b7441586f210525ddcf3d0d4d284e5a58ee7167925ee09d8a0c89af135c09d8bc489af135c5dd47059f6e0d5a26bc13b09e213fc50686b312f6279c50a8a1313ea24bc5038ee70cca1f643ef87d70fc61d64368874d0ee2400c4ea84d7136223c44e28303100607d438282311913283c2a580548e0b19dc64483990e0a0f12644c3c11af60b3412a8d6c89af0b543e284d7078125ee4bd836f12f604ec4f38a150d0e1f643a283651e1e27124bdc13b12f62f1627e8a0a92f725ec5ddc13b14152c2e294905292f713fc1be813b103e0c8477e897a93030b8417680ae92f7041c07c84fd0cbe0ccc2e248d5971e2f141cd8b4a91a3010c10d47038ce6186435641cb813602ac0e542938a6202ba0b0cd0d1aca09e46bb413b82c20a4c1c8813b1ba2040c07b866f0d6a13d434a84fd11a23c5446a83e707c20ecc74487031a221a8c2968b0b0bf23b4c3cdc3810bd51c0e33786b518c21c0c3cd82f10baa17e246ac16106f60a4a468c2930276040c0b083910d6a1a544778da0827704ec0b081c309820a4c3378087037e0e44652837b00063394413c8d108df209c237846b1a69209e74e84791a7104ee0b081c309820a4c35a84f502763e4c0438167036a06fc1c8869518c221641e583cf1f763d3441385f90c36231a413c50f0f9e19bc1de827310da2c9c67382991afe08dc6898cc3031a209c468cd3b1d5a11cc74f48279c06209c15482a71c5d1c0e33786b518c2) (ReplayFast.packedGroup 6 0x41c449949c38f42283c6f48a36937726ec36887ab0bfa1fbc3e289b293771a043ec87591375270635986aa937f0c3c5a886810fb21e845088a3b20e228e2246c48d0b72274418789c1137e277c4ee898513a527064e8830f16a21a043eb874d157627040bd89339266286c4fe900313dd27064e389c3124e400c4e04abb8d021f643a28ad093a3123433f89d10a11075e4ee81d713a927462fa83930ed9123633f85090cfe2d741be8abb04220c3c5a886810fbe1eac24689d113be08744f149d18d021f643a28b671e4627425b3c2110d021f7c3d5821d1cb6273a10ec553083a17f416082550b1a0b3414c821d1ab12d7655d819181f2041c0c84ad19e4609aa55dc67f061e171255ccb6f16d62db43f78b4e921f2f9c3f78bca90af0da442b459b921e166a553c6b31911135634784d4935f1aec84249ad871e37ea062c0c5211126260598f7a8363030c0d845558cb615524bcc6b52045256e358904e921f19d482548b7805239c244fc6b317d90dfe037837e825b0d3409648798092256a36dc0470db5129e1c88cbc84bf129c12f48578d7a227a05fc439017d1c861669006818303047d845a383061c821fcc3f90b451cbe05e8ecc8363060c0d841918e5e06423f7c6690fdd0c3e2da830e903336b42a68a5914a6199402a46379276160c4a5430f8b5e16ac40c813b0c6e396c417830f0cfe14246d38b58905f1a1c3ec87a11bd120660a78ce1027618dc34387e10da61f5c3c7874d0fbe1b443ec87a110322b545688aa71596253474c8115026a19cc21b843b09c219543148515203d206609d8819029e1a1c3eb874d1562255c5758821a0062b0240cc6870fb21e846f486378b5604ec0a786368a9f0ffc2a7856c8c6f09ac34387d90e8a1e8472d831b16da194c749430f8b6a0c3a315c4b31dc105ee34387d90e8a15340bd448d84d6396c1e1430f861e396c73789d2861f053c34387d90f4216ac4e685ab029e0c3c1e2cde902750c3e43c826a829f04040a7830f0b6a0d761758371041a0e4c08281070c6e41640f48f5d019233cc6fe42e185460a841708270861f053c2468889061e0c3432e865b0b6a23c41068393020a041c1ae84f1103218dc17682e11ca24134150868f20ba0f14420859507f623a4542435d829e123408381051112196c2d585af11e216d440c8637059a0bb4170835c878b1a9c69083ba86bb19fc09d86870fbe1b4428483c518360d7451480af0c56149c42b481991e2083482c822f03d2165c11c8e511bfa025c3478c648c6f22241068253007601a441080992099123631b80f909e20c840838d81091a23a236ac8b509dd18de0a785ab11e216d433980f90cfe04ec28483c506420414083865f06ba0cca2c8c77908c602ac4238b8e8aab34fc699435d8aaa100c476414f8b5616bc0a741d793ae27842018ebc829f04040a7830b0cf60d94118835906ba067c0eb88d90616326c278890e829f20bc0eb814f0ce60f146248bd916ba2e7c67f8a948ac30ccc32f414f829e075c55d86810fae1d344ce8c2317c634345b3448d9baa36021e9cf53099e137a1cac5610ac62a120ebc3d309fe19cc0eb839506160d94244c23106ba039c81943d38b6a0e540808cda872b075c18583950b220e921cac1d7061638c464d41d7905e04041e985b50ce6336c1e281d716621acc1f98a5b08421a020ebc6730b6a0f4c66d83c502761acc2c08395091a199c34087d90f661f5c24489fd0a9a3544647844b080a199c5e38b7f12f222dc18385a1099e075a1e2c6b30a3e34cc82d83c4872b0e546a4448d9402199c34087e30ee21f5c3a68637084229ba244c6670d021f5c3a6848d135e10863f187710fbe1b4416a84210f890f4e27b814f0ce60dc4412838d16061ad424488c705ea0f9c0df8d95073234f455c83d505fe1974186830f150a109c65685a5043a0fec5cd8c3708aa1b544ee89ad04ae26241c1414f820a13c4339814f186e0f54294824b1b2a13bc2ca83d2829f13c440c84f1193619741878351145a276c21384f10ce6199c34087d90fae1ecc3a683fb08aa37842fd85a5043a053c277852913f22d4c5cd4351861a2a120a7c351029d20666ea881913f22e6c67f88449937325464d85611509195608a86551c1d18de333848d1e3a0e6c5a98637078103ce1ba8e5501e52ae63398f130cbe084c55c482f871a17e432bc6b50d291556476882f1b622062246ccff073626cc5778924867712342988ec4844b070c0748f1483af1d3408a8e0f0676075c15a82250e3e1b142aa84cd0cad32b658183b50d4632b26d3c6b30ce6147c699815f0ddd2d2e04b8b4a81e703cc0138da69a1b400c5d44a3f8052118a4f9c673183634324ddc9e3147e26ec501858313e5368628f850c9b3b0c1c1c4428d851a0f8a5c9c38f05d61d5a374c49b093a12ba0abc1570dd20e9258ec6650cce2d3a55dc6650cce2d5241dc6670cc62daa041c397010620ea534cb9314d22c8c58e4a4984d62b2c55d8a490b062aaa6cdc6a31b352d463318b509b2b066c423452183761482288c3070a212d46332866716a135b6209813a97fb2ff414d4cc38cb2330a6b2c0c9053d357645a87f09a7f147c69f4d4b84d6352c5284b77983a1a143ec875916ee299455b8b29100a41b45ae4d4b95aa33fc5634d498bf20f6269fc1b3078934f61b88d278ce6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c5b1830f16a21a043ec87a11d32377401c854d02f61ecc3a281ab03f2261465d8815060a112c43e840108e21b246f083e51fb218247e441ab82f6075c1878b510d021f7c36887d90f6617047ab8ab6835305ec0eb830f16a22cdc59c8d1f0d021f643d08b351d321f7c36887b3166e3d5c2e08b3a82f7075c2de81ab020a06a40ec81f717ba05ec56741d9835207dc5f041a983b207dc0d581d7061e2d44082821f08661a043f086d30fbe1eac3ec87b30f4208842a981ff043a123457f8ddd1d32112c01c81a912a90886475817b1601087e34088f70aa6123457441d9926e06ae0eb85bd03ae06ac27d89fa835706ac0ec81d7061e087c11081f7145908865a886810fbe1eac10e81ff08661f8436987d90f661e846ee8e99089600e427d81a91261087e27d8a18835707dc51841a9822a2c5409a81a90356122a10ec5530c0e10642c541ff8aa6182411041f789f6075a0ecc30f03ae13ec51741d783ae0c3c5a886810fbe1b443d5867f043e07645968b45168e04ec082837d03ee295c84885b9169107de1cb8211082608745a441d9843e075c1878b510d021f7c3d5892d03b20e840fb81ff165e1fbc2dc8b3a83ff0c3c0eb821f125a07641d081f70b72087c0ec83a1061e2d4434087df0f5619fc36881d7125a07dc0ff82230fde2ddc284422394b242442dc8b5483ff19fc1cb879483ef2d4434083d303ee07fc52a8dad166907fe2a98b510d021f7c3d581ff0822163c3ec87450fae19c4303860903be088c3918f470ec620644428a5f0ce2104434087d70f1e1f643a28cbb00aa3ca426f8eff07560b4c36741ff969e36b452c41f78aa61f7c3d587d90f422aac427884d1562291420886711bba153c0fb81ff0b1e182455282230e3e1b1426783090fa50f4e33f8b510d021f7c3d587d90f420f4c0ba850887a737a455c43a18cfe087c1e1850883b3087c49681d7061e2d4434087d90f422acc59b83a107a629840ec85b916e5076644381c10d021f8c3b887d90e8a016416a83c11e1e07621e9c3970bee0f645b143a196e237a45b5421f83ae0c3c5a886810fb21ecc1d0821f020a0f4c5648bc114e62efc0bd8bbd0b722f0c6bc8b7a87a70c3c0eb83a1043e04145a88681138e0f4c09d85830b721f7c36884048b071f5c3a687d90eb233fc4bd893c880b299c8488b8c87a72d4434087d70e9a1f643ac898712f62e2a10fc3a103ae0c3c5a88681043e25f408289bf07a610142dc85530d021f7c3d5848d126510164be855316a2321c20886810fbe1eac3eb84050b06154c5a8848d0d01160e2fd878f0e9a253408a865513721382202c93302f6243a1e9c7d90f661d6453a89c117962df42dc8d79179d087e10f85b9125a26c431583a1061e2d4434087d90e8a0f4c79187df0f561fbc6a543d396a21a043ec875913862a2c2c18b96843f24b44d8862b0aa60e841878b510d021f5c3a687df0f561f643a289d1082219c42c786070c12012c10f83d31e4620844ab43d38d021f5c3c787d90f661d643d08e990896153c0bd8637080a2c5408a81a903560f4a4e8c7d90eb21d144e08a8915d6160c53449c182f62922496c10503ad18ae4d883a103ae0c3c5a88105125a16e43408e5b0fbe1b44588862b149d24b634087d70e9a1f643ac88f711d605ec31b9003158523ae72d8b088743075c1878b510d021f7c3d5867f072e0e844758bc1177e04141be89c10bea24b24e0c13b1786084410e48eb8742075c1cb830f16a21a044e08d6d072e1f8c3b887df0f561f643ac8b510cfe04ec10885f7020a23ac1be89c7043a2e324e3cfad15bd27061cb813b0bee0f6460343a183ae26ec1d049bf9cb62b4a1d0c30f16a21a043ef87ab03ae0e844be81051cb624ca4becb510d021f5c3c7874d0cfe25f46f58bcd17d2104432a84df09c20e643288515190e17ec4df86aa8743075c1d089bb8d624082496c67f0eda142247bcaed02f6309a1d0c67f061e2d4434087d90fbe1eac0eb89b1020a0df41cb874513760e8449688f702f607d410e89a30f2b271c28443a193760c3c0eb89b1020a2d442a9839704e61a043eb878f0e9a1f7c3d589c108220454801858f0caa138410f83a10aa619c430486070fbe1dec3ec87b30a321e547c58fc90ba211b42388ed893831a043ef86d113862bc40bd89c11846271e2fb83d8938717f465a49bb861e19fc5a8868103ae26c4082837d1f5a26ec58849bf8d6614224ddcb510d021f643d08de9072e1f5c3a687df0da212cc31982cd137e08442fb89ba938330a42fe8e76937f26846139003175926ee14d82a30e4a35624d8c1d7126f0c3c5a886810fb21d140828ad092672b2c56987ef15a924b64ae87ef12a112363ec87450fae32ec63d41d7891a075c1878b510d021f7c3d589e113aa16e44df448d8cfe1424499848d061e2d4434087d90eb224b44fa89b10b06279a499ca11126628c2496c933061e2d4434087d70f1e1d343ef87ab126e27fc4fb892d0aa61fbc2088c87022a280c32a84e10bf626e61cc8515203524de24681d712660c3c5a88681126e16e434089bb0fbd24de3ec87591372160c4f84933861e2d4434087d70f1e1d3449b8a3b143a045420884e109be195428a8651073219c42fd89c083af24cc0eb49bf93c6275c3f789de92670c3c4df8b510d021f644e1813b0d021f5c3a687d90f42) (ReplayFast.packedGroup 6 0xa32031c101071a018c20282f5019e0f141b9850880c70e3403181370109046e259899c810b018c0428fe902363ebc2e2838d1e220c344328825150a196c0808509205e17c40b282531d1e1b241fd85d50b4905961e286bf047208bc0dd83e68237021408082150aee17141c68209042620945428029020208542848723064a14cc1ae408580c60e342d985bb010a2194788865d061a13f480986d510da3a3c1ae87290c6d02162dd85b30202090c1b984fd20263c24217835c80c7076c0318f110cb60864432881b071a0f140b280850946000a042c1db0432018c432881b071a3c441868a85078a021412982e50236059412f865b08ca205a12fc6bf0a4211640574165810a018c12982e503b63c448178643043213f4432881b061a2a1432e865b07f617e412f85ab122e205a08dc08500c6094c0ed902f0c8613f408d8f2b0b560eac09d408583b6018c788838d061a196c43286bf04720f9c1ef846d037614ec1638597095d018e10a813b0e5a076c53185410ce21cb417b897904121b0c10c881b04260e340ed83c5010a298c2a082370eda18d429d8a8507d209bc31283bd0a1a059446384811a363ee41998063091a0aa416f873d08af1dfc22b448d9c7611be2358e40866711bc199432999021234194472d8432076c10a8dc88aef171411b85768e471afc2a08f3886bb0ea409d43298652320a0edc1010a1216fc0ed421982020d720edc1010a1219fc1de81db0431162e2c583dc845f08bc057845b1f7d1b5635c85b308d91b2639485950bd519c639483a88cd7131424e8f6d01421e6a31bcd910bd518ae2f285e700f60e021b9c38d06e61ae41f34607839210222e6cf11061a11b22d0ce111a4a09e471745999cf639e421b8cc888531664214458b813202a40e645839a5a350c2e48d46800b02f415482db0e7e3e7c7d18004802317e40084577861619ec1ac83af061619ec5a045338b321fac78284288a23332c21a8ccc898f330467885c919d5123621d84371b3d11b681383de888b340c67d85c9198d10160838068878b1afc47143aba12a1afc1c683ab049e42a21d5d0950d7e1d941d5811b1e56111424c8599004a41da08dc6bf071a150429b83e707c2090c788811b0cba0c340d98825150a143c7bf83fa8757425435f876502020d741d485f91e6e16ac32d89171b22205a1d4cf61078a3e1c66e43339d663ab42e48e6083b713f420c848d02020dcc3b78c79071a1ae433785b306ba209426f8b03076636547a0833303b630842fe85111cca26cc12b89e883b719bc5818f41076616cc35c83ab080a045423686230d463c2424e83e7049e076c1d484d902623362236ceab1cca1044592825714c110166c38d8f0822188c8468c34875716cc2fe83ab022a277a1d5c5fb0cde2c0c35c8d770b92362467284051d8a0bd41d54333871a19bc1b9876f104a2c0c1cc85b302020d742dd848d08da0ccc2a684c71256249412b85cd060e24a2288c62319ca3c241f38243020e3c4472a865d07f5131e2fe8934891b04041b9876f18f219bc1c685b30b760d744128b0307323d0424684df098e2d545cb8c2918562a2c183854d0cd6095c2e683831cba1d443ad44c78a2204546bb8d870822131a288cb2916e63fb453244df922e364463044c797662a7a246c99112ce25d44a389a5060e095c2a984110b9a39742fd891718c1122e2598af888db263c49f896112d6154c2fe851086670ccc4a289a112e243046bc44198b7604ea202d07b101a0f9a1e2cf5b1ed108661e2821887cb035c26343d3857e188a1e2c501148108660808a01078a0dc449183d318ae219450b80f9043240bc2be85c487a70d7455189a912460e345bc86b518ae13c46188c7907b204541e989f30b890f4e2be85771e220c341378107123a05821e2c4fd14610eae6c78d8b0c4e35f21d1c89f0cee147c66280dd0946118c699802902c50e8633b8cc48667268c3f789a0861f32441998e668613199464c41ff83ea0a02007c1ff001d0b4e16486a684b307d4748400f84b2003c07d89da854301e403a82a0856717d403c80751eea0a7a149c44b1bc20f94159872c84b30964080800e84b307fc72d800f01f6272a111c6730443155432f421f8a3e20c20ffc4ff001d07de2a6894283af39f4287417b873233d2072c51f103900e608180f70db9003e01c800f13b600e4007817b01c62d5a01cc4f102f5003e0bd84f1001e00e451840bf87d602fa01cc17b001e13c40718c36801f199c01c86810fbe1b44007814f01ca05ec2788a33145e103c2368fe681cb0414007c00f0b56199c34087d90e8a05ec27984f103fe3c8c57940e38cea22dc81b87f10a52049436a40398b72003e0bd84f102f607dc0a781d7020a28b43338c8f09e6354401c8ee50fb21ecc225854d0f42134c09d81ff0a9e2e6c77287d70e9a1f643ac8667060e322c78e82590b42038c072800e83ff19d46468e8b07a9075e0bd810503ad07de0bd81f703fe199c34087d90e8a13c47918afe83ff199c34087d90f420f120fbc4f302f50766299829283af13c44fd41a987462bba0bdc17b0b7a075a0bdc17b0352075c27d8b64835306a40bd81d709f6276a0d4c10503ae13ec0d441ab8bfa3ff445641a9835205ec0eb830f16a21a043ef86d10fb21f5c5b081ab10322acc52285c121222ada0d5c27302f6)) (q (ReplayFast.packedGroup 6 0x1941c6800e804b053c2d7802483bb227c20440258b9a0b9c082863709e200940fa8a23146220e461a402583ba07842e682e7020a053c18588bf0c6e13c47588da302aa19dc84080250ad2008c17c40258c6e13c40aa802505f30be44da89eb194628c22e6c1e103ba0c2c1738101020a03e433585cd09f604ec1f98a230d021f643d08de9144d1736080814f0cfe1732315c67720663c6c49743d78d2208e4325432b8c5601e41c088c500590b9e0a786fb03c20c2c08380f90b190786032800f029e0784358832b10590786080814f00ca003c37d85ed0c1e077485886fd020e03e431583810c8e178c13386470bda1ac430785c107ae0b9c747802b03c10f5e3258f9104a5099e2f6860f0df6041c07c83810bc618ac358806506e642e422e8a850a5e099c17c80af0c96034c12941e18d62236c230901b01560782104cee10c52212c2fe884882b319dc1db822d06b1053e0ac830b041219ec0a7855f0cbd08260ac8677020a0c2c1eb86c303ea0824338865f11ca1de2361c3d703ba0564185810501f204043358f4300ca1a4433b8a2913f226d421086868cd719dc31b865f0ef240cc11588e487af05641eb866b03ea041433b830b0ce3197c2a48d5f14450f5e33581f502b219dc082830b0cbe0f5c2a48d5f145919ae0ac8677020a0c2c0328f43020e03e434984d70b1a01e431585fb0d0e1f7c36889b514521f144fc458d8cee427226bcdd5213912be2a5858c87af12bc837889f0a3e0e841db83d701b912be33b830b2142197a0acc4d702b10b0e33986190abe20c402284af074a149c2d283bb0b6a1ca416190a6895f157c30c86730c8e096c2f286e5199d05660828a21020a05621a8ced10d4d0566032800f02b20dcc6ea86730abe0d4432f415980ca05620eec06506ca003c0ee84af0c870c9c7fd44af80ca0d9400781dd0cfe12bc32180650c2317b4358860f090219642e0824d0c96184467c84c30a6a02640f0901a8c870dd44ad85cd8b8214220eec10506ca019400785cd03ba0564339855f0642197a0d9c3d50a5206cc3814159801e18dc4fd8b510d0a171c3eb874d0fb21d6451989db02b227b231bc4f31615077600781dd0ce618642af823b0b4a3bec83490a5214e1a3c69083bb04ce132a0eec1dd0cc630d22e6c36509af019408284f1001e19fc26b8577a142088c299c4fb0b8914ae42381671d1a029a26bc6b3001e135c33986190abe4264022852707761b9416185a51df6429a26bcb5103bb27e44da8a2913d607744ec44af8d62183c33a895b09ad1206358860f09ad07761cd8ce882b3199c42e83071e3a0e6c6458b53067233a40be80df02b23f1c0ee401b8036062e0c5843b2125119e0b68e5088b313ec61d442589f628d2211cff7015d10164fd89db1e3a2e6a1edc91b1e56301421743ab9d16404428742fd8fd63c14682425f992e097c6f840f385fa03cc1648252872b19ac1d4438d842a3eba17ec2bf05f90dc622f83fa8667392c14d42df8966302a163cdd506e62a12146c4c50751097e21b8df2842713d451a40fd880a00ec0688099043103ce17e88b880cf13041d440658d6a408c1468065058e03cc03180670d6a0e342de80fd041a340207ec6b5071a084c1758d0080cb01940798063071a085410686b50b823402079c8250d6a0e341b882df01fa403407983330cb622241ca802b04bd0e5635a8cf68667159401580030666186c22d8fde86672c0c00184cb06650b7e08282de84bf1a7c265825f1d890b7e16f80650412018c41285c3150a0dcc61d42df80ca0b7c10a8209104a2a141b986730cc207d434087d90f42288c45e8c3486e7117c3bc43338c36097e22d825e85bf20940328209150a1594192865e858f1704031418d831a373a146c4fb00c5084e1c68f4300c60dc42da821284df0b942c5425f8aca17aa117c3db1e29019603185c106e20e34788865b061a2194412825f00c601942de822f0d6a2c0c1d9800307ce09bc0b887650432132c16385f8845f04141b88f11061a0b941758269071a196c32e8865104a097c027806300ca2c0c1da80030366108c1638b8f07f63504117425f80c60dc47888865061a0a3412985b5020a097a146c10705190b1e32e865b0c36205c25085ea851b0bd41b88f110cba196c4328825071a018c72a80030846422c1fd422f8942205a031c37100c5086614c82a30be22c9a031c063071a3e4c1178063007a03440a5806883b701ec03a882680c704140ed84f100c5084e1c685cc83b725e40ed84f500c5076e10c824300c6076c10c82f5104a0dc41c68f11020e196c72a84250005076e1b88219051a084c031810105ea0b9441282430b8a3c44083865b0cba3ebc72a83fb03b6116412580af0a5613ba146c82500c60a34213839506a23252146c371042613042d5835c84df3c24117c6b507cd0866080821306e20864186832504a608bc12fd0250b1608ca117c21304320dc408388251caa018c26085ab084e0d7210cc0f9020e20940318f371b021712109c2f702020e3435e837107be0f9c0ca81cd012642ac031838d0d7a0dc41ef8675042607b42d790248427018c1b8838d0d7a0f7c1f381950cea07340498f090dc216e4129813b1e062a141d483250fd5076e420802908cd055e1d2849d02ad05962af8c9480c704141b88062819f045468440859d8a) (ReplayFast.packedGroup 6 0x3ebc1944323804a3ebc1d185b909f60fcc19144258c6e103e2788a20865328c41948a3288130d34277438d8d6a0e321b8cfaf004a0dc435a83b10cee146c15f82f70b563cf21edcbc504490e560e1839116850e3633b8bba86e316ac1b84377805a109c2774323864628a21b8c3711f5e00942dc86b5076219dc28d8bbb1fe60b247ee857e86eb38240d0835686e30d9c012426f8762146c1378f3c844b070c11287ac82b30d9c32c865d076205645dd434f838e0d3a198c3b10cee2c0a0abce8d02c5009600d8157004a2abc7378b20804b055c00d8025155a39bc58f4025804a006c0ab8faf09e20f0c28f850d08aa16ac2078b5115663cc45924025803600940ab8faf001e0e442098ab7183a3cc4594415782ae0dc400d866706622bca1b8c0251f5e055c33f80fb0b7a0d96071850885f30e4432b4157804a230472d80250b72199c34087df0da23ebc00781c31c2a0d940ab82f90f56006c13584fb00362b9c56c87ef0b562bda0abc523154e20740ab436585f2199c34087d90b72006c7d58afa85f300947d7800f1c2a070c2dc86670d021f7c36887d90036029c25582f901ca34cc0a98e5b0fbe1b443ec875904d63f9c5618f5f1b390be63ac87451e4629441358ac704ae41b417c435980723f8a068c0d105450cd630786c0864b12cc56d42e98d7e0ba477585270c7d088e1118537097618e425f8ec52035088e35f82d706423bac11143218376181a183cff50b2100962dc802514660c1c0128faf064a16ac2de832116a21a043ec87df0da21ecc5188329835628ba192ca21004b0c947d783070b560094514432589f616ac2788faf060e00945a88322804b00946994323941232d451285fd144d0c8635a9050837306e40e282c2861b396c4ed43079f5e003a17cc54507120c1c55b42238c76088a173c67701520ee45dd42d38cee3edc05783b719490b1e30c86c085873a1410942978fea3c842f34267893a126c35542238c72036c20442158abe0a5a109c61d0c3602ba0f0c1f1215d072e35a83b31e0d041e661822281f3041c00740258d6a211c19a802480cb1ad405480ab076a224a012c0a901560ed442d401b803613d410a801b803616cc0828025146a13fc032801b0cf60c2c07c848883170d64639819f11b101960828064820f1acc30c86f721320114131818a80cb009407c8065111215545154065820a0094032801b0b5e072a07cc1050642006c012867301f2041c419856083971acc33982c30396147c699905b2001072e4fc8a2913b226d44f586d71481069605781d9077206920c8c09300d1006e082801a8203211c287401b8202006c0128212820313c400d40fd86e200b200dc01b09fe141417c40f38bd2178c30e8d66803703cc080801b061619dc2c88ef90ef1006e08080f3003606442dd85bf0b861abc3378dd50b221de40158ce51df2072c19183250d2a17e407e81e104a506460c882f883c326041e9852f0d49064608080f300ca0644053851f09f6143c2958847033618e480d410181e6006c133810106160ca42dd85bf0b86137c3159013047a0d72080c06504ce006c08381e10b7616fc2e186af0cde137c809813b05ce0402133c02509fa28aa079c267061a0b1c133830b061a196c00d806505a616fc2e186af09fa072c192810706461a542f882e700d203cc1298c6f0c910b9e04b809b0ae50b4e133832305a60094133838d216210942e2426786ca006c01283731baa0e3407c81071a9a135c2c683810cde0b9c318872504cd0d9600d8889004a03e4083838d06ca19dc0ac858d2066120401180790126027417e88330b8608f41ca813a86cb041c07c801b11120ca433784fd0cbe0e0404e8cbf1a390ca60128a2a864f07644b142d3804a17c419941e1804a30ea0e5c233204a0b4a0c8c51f039634cc286813d947e1bb200dc105003642b41bb8025146a13ec09e418b8a4e0eea09ec01b06ee06442e2401b820a006c1b283290b72170401281e106ee0c841938251049a091c1ba8065117e19d409d86b1027a13c40e78895072626f449c8c631a121ac4098859b05ba062a194c36500361704358813d004a0ddc193824d048e0dd403281050a120b7449c8a05117e0ca41a8cd3302ce029a194c9bd13b227ac1cd8c1f022a2bbc68387e70e9d006e00d8377042b009408280cf89e228d200dc02506ee0784082806506ca337c45f832706ea091c1268251003617e410a401b8b7a1424359835107b628544de8a43019e09b404c80ad18e2281426282d50652006c66881310a2112c62788c3a819f27944de80cf143d101635888990fed0e4e7788f410d4d0d464bb89ab129225a44bf86d71351078608281e086670f6461d41e183c20e4c2f883d906ee0be60128a3483c3041419390bb071a0784012837705cf15dc51a41e1820a078210ac3d9146907861bb81e109020e3410a85c4851b175c1a8421586ee08520f0c1050cea07840128377051a1acc51a428d804a0ddc25885ef08b2171210ac025084908362f285e70aca11820f0c0650c861842012c1050049053e2978e68804b00944788065001e17c46ed839307b20834083833304ca2a141b982550809046e08d8982820301a41d440258202009410a814f06ca304418585b90d2615742bf85bd0dfa156c08380f9150a32c47828093103e01a4146414f804a))) (q (q (ReplayFast.packedGroup 6 0x7740ac80ae859f0ec4554889f20122352146c3b120dd09661b683b115521ad47b19009051a02ba111c07920c507a6013831104563a020d5c29b03d2094a0c6c01b0009062622485a482f719d4193410d9e061da418a8ef881cb03940c68d5481cb06140c48d8c801714b430f8eb8800b03940028365020e0be42f886870fb21e843a287d70e9a04340bd830103563c3c3eb874d0fbe1b443ec87b30f421ad42b58ba70a9a3a646f484ed0b9604ec5d285fb09e6140c339800b1a1e2e420d5c6671752388c62a417b8e8a3c3c590410d85d6041c2b58b930eba0e6478784f11b2e13ec09d8e931bd2194c4b983c31c1e2e52072c6870fb2001426880e51cb62972072c3650ad6041c00282f90bf203ec0728a130cce13c42e386870fb213443eb874d0fbe1b443bd87a1077a100c8388d4f021a12cc73b8575012a110424982ad0e5e016c306873b05b504361808947151609640d58e0e81cb041c70a83650d0e1f6426887df0da229940838a53130a296c0728a60800b0d9434387d90f42041c17c80050be209ac2b58de90276140c27984fb155e1a1c3ec87a11d3215343eb874d0fbe1b443d986b5160a13b42e58abf0bf625545748b0102f62bba05ec3990e6209343ae400586ca1a1c0028aaf020e1f5c3a682f901f615ac2fc8abf10361ad45798b4b09aa25545748aef073202f417a822304260bea05ec95505f2135457486b507220f8c0d38b14800b041c1b28687091213c46708e1505f215ac2fc85c7096a1f5c3a687df0da21dec3ec87a1077a129c27d813b0a9e100c7499071096639dc21e84411a9e194c2a88095092602f401882cd0eba0e6419c8337059e0ab40868004859f1f643c182cf088e183423f84570f79129e3ef86d10fb21e842b58aad01ca13ec2538ab289130be42b584890bf1129e838813a89132adc2788af101f625743eb874d158e2bec5778b4b09120e64111875c87b7067485a4395872a0f6c79a43658b8215ac0838391137604dc253890b0cfe04ec1b285af16ae199c34087d90f42135c57944a7820e0e442b585c1027626ec85d85af094e1a043ec87a1098e135e2688de920e22a72263cde904d50c866a990ba83570e640d541078036041c4e584d7007207d463e89ce861b010c655810884b336b454f410784b200e600d803900aa041c516415d8d620572083c30d007201545118677020d0c3602a8039139a00e402a8e5b13b908563598214844308c42b44215913e19dc10986a51e2e149459f415d8bda372a06dc677042900e600d803901b619dc737815c842b186411885b5042905764f589ed020f330c11040f98abe399a06dc9cb01b605444e48107139d036e06d80550cfe100c27d815c8073036c00780390036272c4ed89fb0cce171c6d686830fb21f5c3ac874d13da2d4c4c2904080730c3406d8321098e199c34186b30ce6041c01c80db01f1131e08389d8861b036c00780550b8204ec20185af216e411206dc0db00aa28b428e84c7065a036c186451d898e036c34387d909a226da288c7d90fbe1ecc36885ca898f006c4e580db89fe131c06d83b10cee38145ad81a1064313ec1904159876219dc70281a10a360d9c30e822d02b21c120d0c36704622ad470481a0898f036c1b382f70762381429d83dc836f006c4e440db80aa131c0db80da898f036c26385111b2e041c51383f30a9a1a0c40589ea8a2336b408389b489af041c4e444c78036272408380da894f13c45a8432180aa19fc2e2422385ea0b947a480ae81b713ec02a867f0b8a16bc17b86bf01b637bc1c78223064218e46cd8546844737bc2fa86bf0fda26bc25d8ec50d5614f440340db8b82036c17b86bf0c6a18e43b68f6f0642151c35183dd04a222fc11140db85ee036c41e88d50d260b5a06dc05502760bdc00d86bf094e149429b853b18d61a4c4cd83e30dd63b1412888bf01b5129e1d286bf20360b5c320854707963e4c7fa842d07510b5e4d782d70976231a24dc6b31dd50f5e34983d6843b19a410e432989ee0ca2211c6bf0a410fe625183f8881319b432a43a781ee334a1d0c615094d0ca62828c6c864739d443f42d3833a0e9a12ec6b304b90a360e283dc84eb19d4298881684c3188c25184a90a190826834828d214d06de0838a228357186402240a59c2a283421140779d823be202ac5ab003900e64fc89b5084228a2012c4091d6100762de83231f5e007400d867f004a1a1c71887d90e8a00e42bf868f00aa2e6c61a8c3715e60c0c65d881480ab19dc64f8ca0803b13ec01283231f5e16e40db86b3113e13c427f801d013e0264056803905a63e14217849a803b0dc47d783230d6622442dc8025113e13c427f801b036e1a1c33b81ab0fbe1b443eb87d907262eec1cc8ee3014a069c130852508ca1a8c1d080770026008403a8093065201a40938f4b098a15fc2a48275003a015423b820880ab2bec02a8b9e803b01d42c184c7194e007468941ab8fbe1b443ec87b317b22f5c0d58bd4874319dc2788039036e098448b84650742126e188831319a50e8633b865e84eb1f643ac874504d60e841818fb3070609d454943a194de10845cf42618d661a941308546836f37541d0906f0a3e126c28683b7094606da24dc3a120de029c1db8260891314741d1c45d0a190ca6332866311c10c8e2dc83230d0e1f7c36887d90f66) (ReplayFast.packedGroup 6 0x349406c8e330162025c04784570d4606b471c408f8db21dd47cf806d018202dc71c8e2f053a134c3518e43011e35ac09f88d8853b106c1f783e9022e38fa030c0d319660334692802f01ae025c097902911b2134c27484e51c7a115c14e80610db21dd41028e3a853b034c06b9029012e04bc46c84e9114d0a0e0698cb3019a349401780d701620a74721834f114e0a0c02f835b825e3f5c8144283869e38f4249829d1c86036471982ad01a632cc02380cd1a4a01b406b8ddf01621b64141879d02fa36d21a7c29d1c8638ec0668d2509c6110c19bc72905a711cc71f429d81b238cc15685fb01a632cc02380cd1a4a00bc03680d71bbe02c404b849503061f043bb8f9f089a0b4c4538f7301a6035c04d8097025e0a7481442d399663b2c097902911b2134c27483371c790a0e36c8e3b01b238cc15680d31966011c0668d2500da035c6ef80b105061e740bf8d6b08e638fc28581688507124c2478e3d0e4e38fa13ec70d2051044613e8e270e6902f672987dc80b32ed402c8a3d18a60d3c35988910a65016600d8b13017a2fac550811118b6378c7d987490e8a1c1c368876b06b6317c16a8edb00b209f414187c3078209540d38c5d00fa2dd41cc8a3d05a617ec6b7862e85a719dc78b86ad0d1e1a442f382d302f10d6e00d811118b6378c58985c1181e100c21f4111822216e462f41119542006c58980bd17d60b546298c470a3e143c0a98111017a2fac1cc839b20de2dd21a7c6bb0bea3bdc51e40bd817a0d3c2fb838f07b2314a1a7c34f0a66314a1a7c571017b28f41ad834f083e30b462d838316ea0c046298aa109fe269c59187430e9a02f4707441f89e2314a1a7cc5315420db41a78c5c8707314c51e810516261afc0e1802118ba0e0c550836711510e0e51e834f976a3c3c792834e86b7006c589434f8606095c402838302a60e640e183910eba05e40658ea119390bd605584c302ea3a3212cc5f50fa108ae5678b0505aa29320dcc0171e3d04ce57284fb160d042e19685ef0ab23a1400d8133094e19f4601810b058904ce0998e8500420d9c28d822b03720bd2099ce8506ce0962085ce850b7a16ac3fa8faf181a116c11b801b1d0a129c1b383b106b640241ab8367004216ec00d85b91f5e07d426085590216091412483a907ba069c605813310e6253a19bc205083e3a8c2c38e3a859f1afc1e3854680430ec41b384f10042425c1a78693059e01e403d85e904723f72010c3670036129c03c802100f6027409383368a57090c01c45238cea205a13fc27f1826006c5718b8d0606148c0fa88028a4709fc09d80551825135e4098f0e86d70dac198427f89fa3022137c52b11860c5c26b8bf104fe2edc2918b3d0a760d9c25382cf04dd148e26b8bf10a4616ec5fc452389ae2fc4290c51d1cbd0b0612b8e591e1d09fe29d827f17ea148c5f98bf70a6229ec16a82c10a422fe213fc53b17ee148c5f9852117f209fc33186830fbe1b443e28a7b09ae2fc423dc21100a909fe26b8bf10a462fcc2fd86c104aa14ec5fb853114f60b5413f8bf90c920e641e0876b0eb235ec5c1427f85aa198c34180950fb21ccc23d827e8a63135c5f885bb042214c229dc4d70b722fc2298c05517f114ae00d8ad68a4716ac09d452189fa2fba28ec1f500a9135e2b5813a898f015409d44b59836227c2ce80ae8323004c0c8437d867a0df2256c18d001d11862dc8043076f078c00d821a86eb026404b83ba816f02dc83e408f8df21dd426c84911f3a023a157c03300be017405d8de683d306540cb8858830b14ec376850e82c33be423040e581321c4206fc42f085a026c7e240679a6e31a421b8d3480a33fd4216404b809616cc284404b8276131c26b85090cee07a409d84c7065e16fc35784df06ea0ee41db810301ee2364016805107f6339405780b100ce00ec7c88f93049e092402582df215e162414c851d1a2212d42d0816110563c046d7871f030a037c3f4404b865e3a2429a817901ca0e5c6b18d7f0a3a12d42d0882b00963c041578fa3095a1bc228ec32f1c8239fc74f8d3b1cc200dc3e6406780ce04ea26bc6770a12135426f8043007a094c1d483559eaa0d521bac67706ea216226acff50212394c4e244c7898e16fc28444d1922e364435244c7846208f42e2813b09be019a25ac4b31531129e0ac85bd02b20dcc2dd850882b3129c27d8158894f05641b38677065a0cc42e18a07091300e451a415986ce19dc1d88e0506ea08e41b38677076238141ba822d03422aa4217813b066205641ee8197068e3dac1d44481804e005410d44579c7a12447214235846a0a7a223cd6517f90f0e8308298875f09242bf437389fe05621b6c5ef208d0cc61c8833084df08ac33b88b315521ad41d8851b0b560db4570826f027e0d5a12dd08f04b6429c21388de8413036c347820886db17bc2ac865f06e63bcc729418b8cf6062a1b2c38f06610d6e1d7812306ad0cde1ad8357066e17a219cc123032e1e3217ac51b07620bd45408212866f08e47f9422b9c0a2aa41d8851b0f2608ac29a43278d1e1a4c1f342fb955214d470242f58a5e3812103c311040d08ae7f78e2a83e70c441158f0303e207ca16fc10301ee0e0407e4209846219dc06d908f0b6a17c4394820885b70b7c62c4207840e3aea0eec6770901056635f8b5b0a360ec4554889f1506)) (q (ReplayFast.packedGroup 6 0x1f643ac8cc31a6641bc33b81530732197c6eb8ac680c300fc074816d0211017e007867700bb254c662895480af1a0c3ec87b304d6153449d80570ba2095c4a5405784d611c4647404d8056006410d4047832a3daa01bce8b0256143a01ac503065100ce19d8522805f006c084400d9c76003401b8d24801b0024728802f001a00240238d2502e205b46ef8db502fa38ec0198e41018606bc3898f9f00ba00d465940339c76011c69281711bbe05b46da817d02ee0034004844f196600cc05d81af0e263e7c02f8433114e0b746b840479c7600de01b80b9016639042278cb2806f00bc0238d6b006e113c0264037806e00340048cb308f239042a08ddf02fe18f412087131f3e3b2c45384991f7a1ee40308e32808f00bc006800901ce04fc7e98e43006a32cc23c8e410a82377c0c181af0e263e7c0608eca806b13ec0a5888c805f00bc72084771c7500be004844d079a13042618e4f1c7a1274721844f114e055413784d918c235ac09f8508801b00bc6928047196600d4720800d1bbe04bc004854100ae07347c781931c8635ac03f8433088638f422b8e3b09b202da03fc00d1bbe002409780351c82150402b8cf903990186139827704f638bc2308e1080af00346ef80351c8215040b98e3b05ba11340178d25006a390400484c9092e0b4a023c035089e390201ac061005f00340438dde801b04bc0068cb3007a0024642400d834e04bc02b902901ce00bc00684e90286049c0c580ab086210bc71d8e3f088611ba006c02f00ae069c1ad9029025e00d403f819f01520274721818301ce02ec00690330251003602b88a71c7638e46da84571c7a039c02384d309d602dc692803f001a4274593407f80ae069c1ad84571c7a40a407380bb025e049c2698e3b114e00cc1a48204806b015c0d3835b08ae390c0c19029017604bc00484671a4a38f401a8e3f08e638ea01ac06d01da134c0cc80470012030471d82050eee1bc423c82a51eda3902017c057034e0d6c7218183205202ec023812f0012196c32e808f1a4a01b405f832f069a0c4471c8e3b018200d471e845700fe00bc6da8169033214347b6804c805f390c0c180bb08e600bc71f407f81520a947db86f109a61ddc102402f9c7200bc02380bd00da09a420682731c8a01fc15c8f82806b039c274812701da02746da84731c7e0fd421887290ed20624708840d006a38ba060ce3b00ae10cc45384e9066d02fe0478d2500ae069c1ad902901ce04bc63c814309a638f422b88a71c7602de1f58f3f0835023e02b81a706b6390c0c1902901ce02ec023812f011e067c0cc8db5016e31e40a184571c7a134c0378e39007e01d400681ef005a0fa4453841b0eee1bc41558da51c65003671e8e2f0f7e0ac40068777114e106a05bc1991b6a067c71c80a9065e0c4405b80bd82b638ba05bc28904d1023e01f80750cba196c1ad902901ce04bc13e8fb7069a0c4418580bd09a613a471c860b02120fa471e84571b6a0e9c03788a708361ddc15886f11c5e0ae42068e4480c30a0c6924009811e018472080b71c86121c00481ad0162025c06380cb019232cc7198ddf008e060c05f80c51c720f741df82ab03621c3c0ea80c1031e1c2c28b88bb1b6a134c28380ec818b03bc0c1812d069a134c0928517025e1e5c38b81ae817f03246ef80c7016235ac814863d0e263e7c06240b79c76018472080d71c76002405f80b71bbe06040d68061016232cc08b8db7055d06060c0817f1c7204b46b54117816e02fc004865d0cb6025c0978fb7205102de71d80970132026c1e480b6817f02fc71d80c7016f02dc69240bf89a638ec0308e411966138c71e8033017d031665981ad1fc902de030804d88f23902004c08f001202dc06380c906b6013471d40c187320efc06083dd116101360648ddf019638cc0638cb300c2390471e8485009a06b4058809b013200cc14a805f0b021b8c7cf878b018a18943138e450d46188c71c8181056211ac71785df1c7d03160308e41090a06b405884b6816f002404d84e3089210a448b40098012023e14e8d248013023c71e8e4300120d3c71f40098192377c0c180cb1c6601340308e41090e06b40588009096e03143128e45022e38bc83e82a70eee02da08bc11707e2164c77c42a787d638ea05bc1ad00c239040658e33018a391424380b1096e18940648ddf0306031c65987b70b020fc471786f30e2a1462004c0c91bbe031c659804d00c2390424381ad01621e243c38777016e168c1c1870b001204bc8148db50836134c07640b7819638cc04d82ad054e391471785df08c600ac206408f816e0d3c71f83f5053a34940658e33055a0a9c0478e44869f018424640b780c23904721829d1a4a031c06580c91c660fbc1a780b687df32cc0238ddf00c2390424381ad01621e1c1c1870b025e40a46da84e901d90e0e02387890f0e3e7c2d1800100bd0d3e0d680611c8203147228595185e2254218429d80c23904141c4791c7506b671d80611c8210ec65980d7818e11e469240b79c7611ac71f408f822e38ba030c0cd01a6349465980610e360a0c72280d3019a34940478433114e38ec2ca87f505a5023e04781ad1c7d023e06b8ddf0506391405b808f08863f020d6c0cd08ea349205bc1830302390c3518e38811f38f436f86cd00c20a0c72280d31966011c06b8ddf019a) (ReplayFast.packedGroup 6 0x9ac0088257083a16e458240c5811e063205ed07115b5029e2d780a715fe02f40c68acf095a171c5578667149a16044318867160a08ac1cf40bd818a16bc05e40c5846221a48478209084e096c06284cb002e009c83340c5846216d4847870307da429205ecb05014e2bfc033826a814f029c2f7831d04aa169c5828a4d1396015417c81f50179029e2d38b05149a21a413580a71396004412b805503ea22cc05ecacf1db61f6c39a40a793962934008800f072212b457f826b04ae029c580841d08262c12053c4ad014b16ac57f409d821609aa047c8691166272a033c0670bfa2c042d985fd1602153458385b501072b6c0708e9280cf15344648adb00ce2c1c041866509e62ba2041c54d0b8e023a033c54d11923512029cec1217d00460338bab00222c8400d8e5b157d004633b801b157e00442808bab013a2e8c05287d91f421d1418d830505fe194c053801100a614045d5801b157e36b453682ef040207d405287d90f661e8444e88a30072020c12c856d1736100423884f3052607c407b8ba705fa0b7a053c5af00a5029602980111e6616b45d2409d802216dc029c0531756019e280801080a72ea40338b8100362afc04e8ba300a6015204ec01109e6006c55f8e91040207e44f680fb12de03dc08180110866227445088a3172219947738f2f0fb21f7c3f087e30ca60bfc18287a10da21b4c3b8856d061e0b642008477174a1b1c36d86290c6604d409c860302261dca033c9ed06ce228c198401180222eac00580671642006c2908abe80cf002c2d5800b174a019c2dc8ba880cf00445d5866300162e1c02a84b3196a084404a85fb14da146c16a8b80802316ec005c0111756006c451800b06de141427a804a801700440058baa80232e1c00d801113da2afc5d184031b5a05445368ba50d0e1f644dd87a117523a4c6f484b30c9a2e9c2ba8407101d002e282801b157e13d4346800a80232afc72d8b20801725bc0088b91164204bc08a88590256002c32440119c0225bc5908b91022a0e644888e0f0ea61e440088b9118c2002e2808b871f9a002c6c3401196422e4433685150a0213845c3800b882216cc5d24009802216ac00480110a3e1acc80086730016416c69940098a3e1acc0089099043e188444f8e1d06a23ba409d8cc3096a03340698541013a02c419784fd003640043398581001613fc278850d0cbe02f4593872906fa0d2c12f80090b32019c6fc82a900da060c11387410e3e12443738cd91312397204ec0d501b2029a008c51f0022029c7a2809d0016029485c84fb02ae143a052c09d0022029c28f850d0036234c27f8ff4813b0044053851f0d661434699849702de1a5404e84fb014a0044053851f0a1a125c7fb8e1d0d323ffc13040a5801609747d4409d814e125c005851f2172175412e8eb4802300440b58d328023147c7a281848017387428f86b3001600440e181bb1d92072406e80af0d56187409e8d3280230274008851f012e040204ec51f0192002c463801b0022029c27d84ff098a40741834011814e147c35980110eba1aac15f80d9014900463228391014e002c064851f1c0a1acc1cc88c7076612f406c80cd00c63e240bc872b029a054c04e8c61043e0e9434a80d704da0044123805500b203143b08a7101da3422062cb19018a09aa076cb9912ee045459540d78bde171204ecda10016147c05380c9118e12f40318cc31c0a1a7c17c865f0baa03b2005c0c90a3e02b404d80ab0016029c24b809d01b9002e359800b0156032428f8e050386037424b84a30d56006c0c283d1059e0f2c1e78027002a03bc0a280d681df114c01380d788da0054013857d0435032628f80c90a1a035c24b845d014e006c0e3830681af1acc0648e1d071e3f0c06b40c99a661acc1c78f4f0a3e3874322896502be03241d98ee91dfa147c2868e1d12ca34cc0af80c9076638145068ee900c6330c6cb869c81db3b0423140d78a3e1acc699850d071e118c01481630dda025c21190b301090326359875d04ce1e62062c0c50bfa154c28f850d08aa1ffa062c4b30265030e28084588183233462540bf871e3f0a02fc1f500710176287804310c1015e4aa84fd12be015c4ab805d017e257202ec9550b72255c02b84fd12bd015e02e867f031a015a02ec9550cfe254c146805780ae256402f895480af255433980570c32017202fc0c3129a160483887a10f8e017c4ae895312aa42dc27e805680bf12cc77080c11275015e4af805712b2017c309895d0bf6031433284f112a10316135854d011f023c288868280af257c79987df0da21f643d9826b0a9a198c77681f5011e015c276895d137600e2061c4fb129d03064ac80c112be3ed423d89568183256433784b30b76255c20188770bf6017205fc927017e253c27d8954817f1a1c3ef86d11cee17ec25980550c6603044a680bf04d617f44ac867300b9030616a8211127502fe1b68954817b1aa4096865e81731f643a2831f139102de2ad857e813b02941ca4005800a2c12047cc8f04d501fe010826a800b01fc002805515f62adc60e86b309e2330c28f84fb09fe0eac578850d15c6257439481150d021f5c3a6878f011e0e64707840905fe104432f86731621023e8008b110822091c6c34005961a01fc55b800515aa3b943eb874d09fe25742788af120062b1a03fcafb0d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x72020c4ad09e2003c0df81b51202010400740698d6a22444dd84f305d6088c00e81bf036a01060198a0b0b8900be00980cf09ee038c258401d8d6a354c7ed83e70e561ad47ed80f7003a26b476280ad02f500962fa82f3088e1ce200ecea910a500662f8856704ca04ca009c4f3003a006400984f513761712009c01909ee007400980791d62006c80740198032083c0098c910cfa006478184f71aa613c401287691e0a024c261802f00ea335a012c013192213c403c80e901ee009200cc4f709e60062012c1d71441006602080190bea007400984f109820094758868f09ea19f46a9813b20be01a41d4824d044640fc2444069807a01a401d82ed0431010600c85f5003a13d42e2402d8fd607b42cf8568804b004c00c8eb10d1e166a00cc0791aa6006400b80248033007400980790cfa3ac4020801903da088200cc0410032354c150802d01ee13c427a8488803300640098eb10082007427a8563085605542e24019803219f400983611aa60ff4277404180263ac400c8d530cfa0fdc277869500821a6c1b040418026006433e8eb107ee13bc015807900363fd46a9822d05420b8404081d88033354c020810301a2021c12681210082040c6a982a1003a13d400980790cfa0a6c1878019164d021e0908d530542007427a801300f20c3c2e282ef03550106278824b144100760098557042200746a985f7054213d41ac80ce804b00fc17040138cba41d427a84f300f20c2c00984f105fe357409e401386260c4432e80790cfa004c1a0833f049a091c26d8223004a17d42e285a51e5a0a6401f802d07f614a423240258cfa0cfc188865d00f2354c14d8b271e5a21ec00cc6170b89004e27b84f106260c2c32e80790cfa354c00985f505de006401d81ab0076354c159906107f60d74072804080330bbc2fa829f0c2e2c9a009c4f10622197403c867d0982171411885a51e5a02a4009831100f2197433e85c50462169479684f7010e0c4c1858d53021237440bc83a7025a142c2519037004a260414f868f0d51004e18980130032083c1e1824f0752040c05340a989e2130427b803b06b9029e01c8a14810f021c27880790032040c2c88a20810f13c407f84f70fe6021c07f81230bea02a427b8e1300f2049c18983110cba19f435286a90c4609140534127862202a407f84f7039e384c32e80790a523e1476e83a6824703fc0438ef709ee073a07fc0a906ce0d92054cd5309e2028407f8def07ca01d603d807506ce209a043c4f10d1e3c3427b81350d1e01e46a981cf010e05c409380a902460654826823506ad049e0e9902d0132049a043c3110d1e01e46a98086826b1a3c18880791aa6091c043c08705c103fe75781d080f3006c07f8311062604d403c807b005a13c422f84f5027204d407f831300360c4403c807b005a0fd427b81090be23bdc22f812d08b613c432e81430bca098c6a98145027e0a8a0a2cd53050a05e411783392059050e03d85f11aa6177c7238add057604fe0438081034901e609a80ff06220c4c2f8865d0bd201e401683fb09e2006c17f84f509c6143409ecc3b0d0e1f643a2898a827307d40948c3a826b03fc081840f09e606cc58541338bca41942f4412d86263fc47128f3481a300ec068806881ff3ac42b28567003619f409680ff09e613d41778fe8825700b466b810881ff354c36580ff213a040c095412d9aa613cc7e181330d363ac42b281650be21fe409682968267048433e878104760d82096ceb10bc203dc3bc840e825717c43658ff50ed22c6c084412990e62bca093d04d053d04960da8fda822f02647ea40b981721a1a089c01b00090406787801081f3091c7d740ef83d23dda076cd730b0e367a070c1e9093d03567d9801081930e5c7e140c599ca118a055c011001225b2052c0ab014900160028b18817b066c07840a78cf20dda042c6b50109009633e8024814b02b437440418082033417a8f6c811f01f4041cb0700ce029c041818d15fe08441b84083811e019a03ec0bd0b662c02033c0bd160201f413580c5160a019c052407d939602f458080a5014e17c477b80c900fa1abc56d8403018a2c1419280a7072e2c1c041840b0c9a0b343b38d4e80fb032456d8403018a2c1419280a70be202f4580807d01aa2c1c834868708aa1f643c1847e81ab029c2f886af1ded03262808acf014e21a42f880bd16022c1c18e906904aa004478e8aaf15e6040c22f80f8818b02f42d78b00817b031405e85bf160903165838663017a2c1405389bb0b722bfc2a58f79007102f60628aff019202f2062c0c515b6029c2a5907111921e942fe89cb0fbe09ac1cb8fc30d5e3ccc58340c988f6029a062c501160e029c06281511e6631f43ec87df03ea1b4401c8477210e2bcc314826b020617ec2f8908301ee0caa062c5bd15fd029e0538b071a8a03540628433014e2c1c43480c906de16ec02540c9814e2c1c3578433019219bc2688b0115d2104402b8aaf1f4a04543468d8681ab029c2828b068193029c2d98b06818b029c27a8b06817b16ec58340a79396029c58080c915fe3ccc3ec87a1018a2b3c52680d50b8202f206acb0115fe3ccc3ef86d102a238a458240c9814e2c043318a4d019217bc02a82f903ea2b3c06a8b0501bb1a0c3ec87df0e661b4406bcedb1fc21f1206ac461066903260538b01149a) (ReplayFast.packedGroup 6 0x1b4038818d0896014c011853f00fd017600f867f115e150c08940058fb2001445786bd0be63c2c00f8055106e1ccc036807103fd001600d87d90eb2150c00f867f0b72001201bc029006e1f6402e806b003e063403a89191b2e23fa03ac01f08f60172035c7b300e601c42e88ce30b9e194c0e085fb0eb201bc03886b50ce61a9c1cc838b11360024008406980da01c4140405d80ba20fc004884280bb01a400d805c80d31f64399807100da0a040fa87590a86007c0c680551149017600f818d0fb21ccc036807110d607fc02a801e806f007c3ec87b3005200dc225805d004636b400d807e80bb1f6401480370eb2014c3ec87a1006e01743d9844b0eb2018403485431b2e0042034c7d90eb21ecc01b844b0f42017403087d90f4200dc02e8d9710cd0186135854311550176185886503ea22f42b781c10a92247a029c56b00de01b403888370a8620d450b836310ca0edc6958dbb0c1605b43e5403780361f6401b8053013a1f6401b87590a86042c4554053803e01c420e85ab038100de3ac802f803600ae2ec886a8053009c3ec8759003600a2013c687003f007c0138822805321542a1888e804f007c0048828803f007c01b8913003f00ac27e8027003619bc357802919ca00bc00f885918c21f3c1fc805d00a601dc0a38d7f00de01c42ea860f214636e445d884305aa2432029c3b900a501762ef839280a701ac057832f00de01c46bf8dbb0792031c065834506861eea00fc02f0052009c357866f00de01c4029805d0c92007c0308068803f01c40378dbd1afe17545a685db003e428c6d58db9077e22ea034c01b00ee33ba030c36f1b750176014805d00c214a46734061805e009c014805300ba1a8c0d18ce50cde006c29a890300de01c432f8061067a36ea030c07100de371c76086e51b6616c40e084310b0e370202ec029004e00bc02986a300e201bc6e381a31afe3394337806b09ea14d422f805d0cbe040c7b28e5306e9017603780710abe07042188dc10b0e36cc11d8dba80a71abc3378052805f00a4357866f004e00bc029c3930bbe3b44324402f805e1abc0b78694805f00a40b6802f09ea3442017c66f00da01c442c8c610f9e066c2ea83bb1a560cf477c80c48053009c014816d00e601bc3468dcc80531abc337807300da01c469783930052192472b86f5058900a6036807300e234bc1bf80611209009e039806d00e2014c02e8029005e34bc1bf885918c21f3c74480bd004e1774138402f99ca00a402e8053005e35fc3378859017a0582017c02900ba11a4630402980a60e5c014819d032e05e2014c05d0cde014c037806d00e201a4250846511b614d40148ef9005e3fc468b8d1908d20cf432440698cde0dfc078865f18ce01b403980711a5e02b425484a5206207041488d29047634e2030c36f1a710176029839709ea01b4038866f0d5e0b2c7e181e11afe061c68880c50d521bbc77c833d1a55014e1cb806f00e601c40b686af0d2a1adc1458dc30ffa371423b8dbe8083322c427402b805613f40158037801223e2015c8e7122620a4337801b00fa1ad4035839106d61a5444084f50a0a140446e80371012232c08a802b108601042f7813711fe281c48684c103fa12cc6b4404180e2174c1bd8d7680571404465889111fe100c6c2400b804a19fc005802b020d002e011818d095a00942e3856b14f2297453f866708061a0c0a887d90fae1d643a69043001500ae00a8ca0804b13cc0128b91004a13cc0838105011e26142da8c20804b00443328107020a3fe4797808e8047006c6d6808e803b0bdc00e815d004a170409784bf111a0bdc00e85ed0b5e00942e0812f0c7212ec015802304a6358429b86eb07ba0a1c02e820c8057008439285e50ace40946b083dc804b0094015402d875a162a015c0230b7e28d2012c023003a16fc012810b0b821af405f871d0cfa07cc4688038804b04bc17b801d004617042dc80250b5e1af405f802b013206e446888b8805704bc2df85c11336360c2844025911a034c0ae4023882e0076097801d008216bc2dc86bd004600b41e38025161e16e42e0813b005a0f1c4cd85af05ee1af41e882dd0bea014c236802b0752360c2164053809a23440f381e51f960ea2012c2f70d7a06e42368e83004a2342016c5af0b8216e417b8c771fd60e440dc88d104a608cc05682c91ac20f5a011c5af0b8216e417b86bd00463fac7f98ef503723fd480788d104a608b471684a70cfa13c47588f0903d618b4277834706b9008e2dc802d07a217d4468802303ce079475884a6805b0bdc129834b06a60f1c2e085b905ba197c016835c808300742d785b905ee1af409786eb11520f741c881b9201e2344129902506a60d2c32f401d8b5e17042dc82f70d7a04bc00e86eb064e0f741c8900f1f2200f478c869f0c9500762e08f928033015c78780aa802f04040474015802e354c00a84f709e200742f882f919ae004c01786750036040c07b806102561da41328adc802f354c00a84f709e200742f882f9002600bc00d810307aa03dc00c812a802b13cc00e84f506423fa400a8675003613dc78c4015803a004c00d8017002a0c540b28424805f006c029401d89ea13cc009802f001e1ad400e9051081e0076009802f001e13dc0718069002600bc00786b5112226ec27b80e305f213cc14780411f02)) (q (ReplayFast.packedGroup 6 0x70c02990b3072203240ba808509723bf2013c3b50f45006600e81c31c2a1ad400c83b5024a149c1748026803300740e18021031a0e4400186b5003600a41cc8225072a03348068aa7163a1a043ec87d70e8a1d3444180191562027456040298386385435a875d014614940144021803a0ec41c8832d06ce2c5c398807e803b00ac00e80030042288200ec039015a013401c8035003a000c35a82e705f613e401a804d1552146c1e986b50cee0ec45dd803906ce00b2026c5c1003900e627d801c806b16d400e402f80422eea015c0030069007600e8673005600bc1d88e050a36165c43784e5034100be0c68a2d003600ac00e80390b5e0c341c78c1b0d6a091c10788a91a4e0f147ae901500f6209a015c02b031a13fc516402b803a000c1d8851b06d2165c08e811f05f614ac46a401d8cfe171417b801d06f200bc015851b10ae18e40ed402b831a2e8c00d8003031a20ec57a805f13190076015801b0cfe171400e805701561a1c3ec874500be3eca01ac18d144500be17b87571726071c46a869305ae1a7c038402b848e00e2001c02f005614bc29680350012006c01c8dd52012026c001804d0902029c05482130a3602b60c68a2c81530de40e283dd0d421da2053c02f0056006c01a80390a5a375404d80030902374c02681d680070de435a838f082a40343508002813700ac29480350012006c0ac809a805f006c1c88dd5005614a401a8b17031a2c74004802e81470e447ed83e11c1a402204dc18d163a00be34287d90e8a005a015c01b1c0a063401a802b014e0e8c01781bf012e002473a86b5213220ec8048fdb07322e8c287815301521a12017c3a31cea1ad476286ab029e084a015c7b1017a02b401a8e05031a002405f86610ce61a043ec8a2d0f661d6435a8e750a1e14342b884550136028c1cc802b005e059c7ed40bf817a1ad4354839900121d8400840bd9c0a063401a800900362bfa056c0350d6a029c68a80a7006a38140c6801b0a1a206c287815f0e1220ec0568c2f09460e84231869f1f2902b601a8e050a1e054c00d818d00121ad435583990d022e8c054c7d90eb2028c1c28ab0814f38140c68035001228b201ac0550cfe00d400486b50afa15e477a9055195d00d66ea801b00aa00d40a6814901ea1de405383b50762342c28786a10219029e12183dc813b2bbc575409b97622eb44568bae8133035404740939842002460c40878cca138203fc8450046240202ec1f500fe1f2439a827301ae01740f186770ab23a1410b80870123394c32f4087821619dc2ac85ef1d0a0b14134845f013208545e8405d83ea01fc3e486c10bf618a4255809104e60b1c33b85591d0a082c10b85bd0fea091c1248e49075203f402e407f8e8e355a03ac075023100060008f3a80fb000443c407980023d4a03ac0010d8901ce6548af680e31a8c202406f8a0a01bc27e899280df04bc01284330d1a13f427a88e900de3e942d984df182a2d5c6498c3480df04bc012856b0866006c0254025804a01bc13f84fb187101be2e085b90275010657d8a951b5a3102012c05d008211ec02e8041027613ec01240538132026c6f6402598662e6c09d802500a6235c34187d90fae00544c28c35041240d461b4041808201ae0618c0080c31cdc76d405d80c20172034c2d511ae2b1202ec04100a601ac02e85bd152e310c5d081fd060601a202ec05300d616f402e8dad09f630ca02ec05d151d01ae0208053180204ec53e8bb9170a0b5403581f502222ffc036c8d701b901ae02084c718010186029804100c230045c28303027601540fa83190e961f8c46b868280c316f40308c4311da01ac4598a2280d7396c5ac406180c206345af8301152e07f4034c7d50b6a0162030c51b0bf6018454b8ba103fa0c0c7d987d50e9201643d78f71018101866d6805d94d616d44c28a9080a7006c56c801b09f6023a020c50109fa2fea01bc82b0e4209e470d402f8d6a0b8c1788623015e14bc355402b8a5a266435540298d5638642a3402792ca1afc0e18fdb01b213ec13384c4803f0024627400783861afc78a83db044900164cb8009133d000600f880100361d64002806f000e000402088508003001c0008759003e150c7728874800f00ac0008759003e1a0c33280070a86005444b4007804e01e442f4001803600ac0148759004e0014037807110a2322c1c4884f05fe19dc000802f0ab2197a000c06f00e21d64002838719160e2432786530052213c00f8399004e19dc77680150be209cc3ef87ab000e000406d820303821c647ac835f095e17ec35386b3011d00ae01487590e66009c002806f00da01c400d883510a21bfc645838710e2213c1cc8677169900a63ac8543003e0c5c0148837006e3a4423d802a806f1d642a18029106e007c0fa80391136009c064801f020603dc72d88750022081c29c832280530c5c3ac8733003e01b4038853f00d214740154027804e1f643c187a100a600a401b807300da13ec46790710806070423f84b30b5e2482029c909006f00a400f844b0fb61ed2014c0290382009c3ec87b30eb2006c039807100c2154c2e84029804e1f643ac801b003e00141de800f005633b400f80270fb21d6400d806f00e20bfc015805503ea200c1c48850800b007c34380290fb21d6401b800500ba006c3ac857100561ecc3ac8733003e) (ReplayFast.packedGroup 6 0x14b40014073816a1142038c4fd01c100862ac80208013000c004808e807301740048038804b16fc01285b9003e006c2d7805900161704017808f20e21ea43a5805b03fa0262037c403005d01b63468df280a70c0c180805280d714a4001402580161ac4810805c803f009400f4005804a001202cc02500b101a601282da80cf009448a4065804a309202fc02517c901760128a3480b7009454d4057804a316202ac02516d1014e0128b2a809b01dc2314045808a00940048c4a808b009462b404185ee0b9408580410b520e32020c02506ce0cbc17582f705b6130474b85ab049e08e4121804119ba00347108509056a04bc0a080bb016637dc69d81bd0115010608582f705ca19f435a8bba806f117c00140318a1a000a014c50f0005009e6ea8002804b006c40087450006002400b401f803e310a011c00300122f22007c3031a45002e0048002800f0ea40174003800601bc0038c330b76000a003c4fd000700dc003800b004a006c2dc89bb001e000c331802315ea23b45ac8a8f0d0e185c3ec87df0fae1d143d5878f03ba30fc2a98c33113e13fc2788d990a4a265460b8515015e10441848f29043a1334058858f1efa021c30481df063207ec03e4023804a001c7da8003806e002c00389bb0036000c2d78a911b5a2bda001c0370016001c4dd85b90036000c57a8bd3151e30f434387550fb21f8c1cc87450eb21dc41e08e171739003e0078023006e002c00389bb003616bc0398e5f15ed008e00380251f6a003e00580070cce16e400d8af51e622e72005c007004611ec0038025006e008c001800b001e1a1c3ec87a1004e30fc4799071186e00c46224027800e009c0058023006e00540128003001e1a1c3ef87ab005223b460b87ef187a30cc018c89f00a612d2014c007105e0092013c0070016009434387d90f4231246f48c408047002c0138023005200c454980070d0e1f643d08a8f0a9a3a4c0124031800e000c34387e30ee21f7c3688dad17a630fc66a909100d20e6461e85fb008a30ca014c023005221cc00340298a3a001a011c007005207d402a8027000e000c00586870fc61dc43ef86d100362b341358a4b0046335484887c507322bdc2fd80448053009c003800300161a1c3ec873300362b341358a4b21362af2013c02700362bea013c007062e010428e80070d0e1f643a280308017001c00d8029001601040058037072e17c41ec8c388017001c014801b000600940058acd004e292c01182d507e612cc04a40278006006c01b83970be20f64033400b806e001c01380031b5a013453b83970be200541ec8b7f0016261406d8bd4809b001c0138dad004a10cc01b804d040207e402b8a8d004a001c1f984ff0d6613c43418941150e1f643ef87d70fc632d425984030f421dec368878f0ee218cc7b3856d087a153c16c82d115221944249807d09ba426202bc3970be200541ec8ca0804f001c014801b000600dc5e98af5173a009c1cb85f107b230ca013ca8f05aa009c5ac866707361b3a013c677004e30ca026c00700523a4434387d90e8a3ecc5ce40298036000c003847b00522f645668a77009a07d402e8e5f166100a60038055000e00a434387d90e8a006c57d81f500633ecc5cf40298052001c2ac847b006201340fa805714b61a1c33b87d9196e197a02bc06d000d013602a8006806311ec00d8a4b0d0e1f643ef87330da2147406b4029800e11ec00d866700aa07d401480dd1cbe292a014c0070a422bea001c003000f00dc0268015183e00a45af866d072e006c57e8ba1060630ec0038c4311ea00944dd83d9080631342f884ff189600140fb854d1d32133426788c909161e7c21f86010bfe016c018874d03f206a403c4029809a30ec0038c4311f600dc01289bb0052227c6268c4b00a6153425a88c90bfa0162026c06b000e310c201801b15fa2a5c0fe843f1741001e00385f7006e0e5c199400780362bf454b8ba10b7231340038bdb060600942598ee11c6e1f1a003c025086616e447d803718760db4003804d1d1a03341ca404d952e2e846258257006e070c00d8afd09360e54065875d0732135a021c4b3005d00de01b8039945606dc46b805f0ff500de27e8a208047292c0118af4806b006c253402f883200bc0048024805f04ec01786870fb21d1401a805520e62e1a01ac01b15b500be6058009180100b615480748057023c6bd80108053227c00480530429009e001800907e61a0c3598dad08422f4a00ec0ed1b51006641580370ebe34c2001c01908f6009c00c8055003a000c781802880070064001802700aa07d400d89c91cbe2762013c019004e16ac1d885b9003a1ad4017809f06e5009e0018a21003a006402a820b004e0ec4014c01b05f215ec0758e34804f006402a820b0722007400186b50d521a9c11f81b5037e0af41618465004e282c17c84f30af6246c1d340279c1a090c1ef401d804e00a400c8055003a16e4339800307220db41ec804300ca3b3c04488ef12ca1a843ae4027804e0062014c019003a070c013c00300aa07d400d80b8804317bc1d7401d8032000c00d805503ea04a200cc021031a00640018c32803300741c880030d6a38540e18019004e00a44b285250f321c041f14029803a008400c80271c2a000c35a853700a600a435480a51e4d00a600e8e15003214dc01380030d6a))) (q (q (ReplayFast.packedGroup 5 0x224097800104520e7423f85c90055005e0028045004a004c0328015003e153400b86290ffe1f1c2388d92803b17f484387c71fce005e23b87e4802b16f42d5806900b217f42a9866900f616147f3400f800a0114008801b002a002c02f805b001e007c2d5860500b1005600a80170b56016200bc00500160114008805b0036023c2fe855305810056008801b000a0114012801f0bf2022c007c08f001e016a002c011002a17c400b801d00be00e4064801300ca019c00d808f020603dc07d8f0f070200143a1874d2006015404880370bc61a5c018401d8d6600540648038802f37d400ac0110036005435a80170606002c02d801d003e40e40fe80591f6619cc30c855f1d723dc43a186a700aa1d347cc8399005609542f5831d00ee23f4250869300ca231c577900d0009007600a800b0d6a17bc77a805c802b005400bc01b0011005600883030016016c02f82d5002a007c0fe903900c21f0c02c825500aa08c412d8208802b016c16a8faf0bde1564033801103ea03cc3e18055006e3bcc048401180160042009c01b09e2004c27a8015003e025400984f5003e13cc0374013804a13d427984f100d2130400b80f7020a0074009802103b615e41248c0d01363b042734021848e007627a80391f5e13d42798015002613c400e802500d2041404180530e92015c368805b1dc2017a00ec4f101ee040c27a84f709e6009408280150052004c40d86dd098201a42bf868f003a2c3c046888d004100762bf868f004a0054009881b0b5619d444a83931d8219d427a805909e613dc11d825100d213040228005003a01ac408401d84ea23f4019842b088a06fc00e81311bfe021470340298026039c27b888b1fa600a200bc4f50071004e27a84f7002e004c00d867d00820d9c01f8e2d046e135201fc099002e004c01f80b706ce010400d81091c5a04841d88fa6807f004c27880990d2600fa020c013072213c404c803f86ce0ec435a804107bd005e27980990026042c00b84f1007e00f400984c100d20d9c010c09b116a209a00bc5b90131004e00981030071004e00980f70071004e04c84f3004a19f400980171d0a15642f79067058a13c407c802107ea404c034809b9d3e33740428ea6802f00942788045002613cc00d867d098201a402b805f00b6005c00885d30e92095c736870708fa1bfa04cc01b09ea13cc009801f09e201bc04ac05b0906023a048c677012102360468b0f1ec9014e029831a8117411c01c404d8ce6205c018861f009900be21e802e811311040174087886a00ba042c437005d01fe21c802e80fb0ffc017407b882200ba001c513000501e6297800280eb) (ReplayFast.packedGroup 4 0xc5ef40238006008a010c0030775007e34680008033000c599401780021404000850500021a2434580170b66246c67e8013085d005e74f8007007611f469d40158a0a0002007c00109be01ec03640098b860002001c00100121404031850509fa004c34686890b6600540c8803b049e092406f8017071e007411e85bf19723fd40dc8f931f2200f404b8a47009e132c5c488470b8e000c2ed80190042003400782b7003d00860218a98803f37dc69d8e2100e6398200ec5bb0001005e0008505002a093c346800909fa1ae41f3804707bd0056000850109fa16fc26080010b661a34004850100c614140098051000d00461aa80008013000435c868d0a0a2c3c65c8008801f3a8c75980871d55002600085bf0a0213f426080010012004c280868d0b661a240318007205610b2004c0010d1a16fc280850509fa004c01a80a11f0220340ed40058b66000600080250016015a000c001001e3d440028045001e000400d80090022007c005838f00ce2c5c00a81cb0ce60bac18186b5009a078403c8075015e005c14c81f51d0d005e0408038802b0014022801f003a0162000c00b00260194008801b011e0c0c02f800f04e600140228025002a007c00e8059002e3a1c10085b500d201bc74c879f0f4e1e847cc877d0f0a1f1c3198509005e)) (q (ReplayFast.packedGroup 3 0x6009801518f20074004800b004a000401880430026009461140018052002400284d30056000c03d800b0036361c024810f022a00040078131011e2d8466c8c75047a093c74d820103f2003473d807d00590006097802f0002001a001c00900160044012800280230064002800b16c6004c049802b004a002c08a8d870046356c62889070086005c83f8117002200846ba4023825e00bc0008c7f00fe005a00cc0190026008a00cc0190053009400580028033002c00c84d3000a002c08a80090056361c03d80288063130400b4003802a0024260811b002d000600180ef000100be0018071000100ae26f80008053) (ReplayFast.packedGroup 0 0x1f0012005400980270016000400d801d0095))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29102 : (runProg 6 (evenMask 217) (s29102,get4 s29102 0) p29102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h74 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4014,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z4987 u14 14),Z884,Z884⟩,⟨(R u38 Z1718 38),(R Z5685 u45 45),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2829,(R Z7465 u98 98),Z2829,Z2829⟩⟩,⟨⟨Z287,(R Z4343 u48 48),Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),Z5253,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z6756 u98 98),Z1977,Z1977⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7694 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4652 u48 48),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u57 Z1239 57),(R Z5398 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6875,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3433⟩,⟨⟨(R u7 Z713 7),(R Z4841 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,(R (R Z5514 u48 48) u93 93),Z1464,Z1464⟩,⟨Z2613,Z7242,Z2613,Z2613⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4088 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z5029 u14 14) u45 45) u48 48),Z935,Z935⟩,⟨Z1791,(R Z5797 u48 48),Z1791,Z1791⟩,⟨(R u127 Z2869 127),(R Z7526 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4395 u48 48) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z6790,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3256 127),(R (R Z7745 u28 28) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z535,Z4711,Z535,Z535⟩,⟨(R u74 Z1317 74),(R (R Z5424 u48 48) u93 93),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2431,(R Z6949 u28 28),Z2431,Z2431⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z4889,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1559,(R (R Z5564 u45 45) u93 93),Z1559,Z1559⟩,⟨Z2657,Z7275,Z2657,Z2657⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4226 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5052 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5825 u45 45),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2916 116),(R Z7592 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4478,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5334 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u102 102),(R Z6821 u98 98),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3317,(R Z7798 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z577,(R Z4776 u45 45),Z577,Z577⟩,⟨Z1370,(R Z5447 u48 48),Z1370,Z1370⟩,⟨(R u108 Z2498 108),(R Z7009 u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3550⟩,⟨⟨Z799,(R (R Z4938 u14 14) u93 93),Z799,Z799⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5594,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7336,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4282 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,Z5217,Z1049,Z1049⟩,⟨(R Z1919 u102 102),Z6714,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,(R Z7647 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),Z4604,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),Z5359,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2214 u44 44),(R Z6847 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357⟩,⟨⟨Z632,Z4804,Z632,Z632⟩,⟨Z1393,(R Z5488 u48 48),Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z7203,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u1 Z827 1),(R Z4962 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1655,(R Z5634 u48 48),Z1655,Z1655⟩,⟨Z2764,(R Z7415 u98 98),Z2764,Z2764⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4023 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R (R Z4994 u14 14) u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1766,(R Z5690 u48 48),Z1766,Z1766⟩,⟨Z2838,Z7471,Z2838,Z2838⟩⟩,⟨⟨(R Z296 u102 102),Z4351,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,Z5279,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7707 u98 98),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u74 Z487 74),(R Z4659 u48 48),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u57 Z1254 57),Z5403,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2293 108),Z6905,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3445⟩,⟨⟨(R u7 Z720 7),Z4847,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5526 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2633,(R Z7251 u28 28),Z2633,Z2633⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u14 14) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5033 u14 14) u45 45),Z943,Z943⟩,⟨Z1813,Z5804,Z1813,Z1813⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7541 u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4403 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5315,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7751 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z543,(R Z4736 u14 14),Z543,Z543⟩,⟨(R u74 Z1328 74),(R Z5428 u93 93),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u127 Z2439 127),Z6965,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3517⟩,⟨⟨Z764,Z4899,Z764,Z764⟩,⟨(R Z1578 u63 63),(R (R Z5569 u48 48) u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2695 116),Z7286,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5199,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5832 u45 45),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2923 116),(R Z7605 u98 98),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4486 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5340,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,(R Z6829 u28 28),Z2081,Z2081⟩,⟨Z3325,(R Z7811 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u74 Z585 74) 108),Z4782,(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨Z1377,Z5451,Z1377,Z1377⟩,⟨Z2507,Z7016,Z2507,Z2507⟩,Z3568⟩,⟨⟨Z804,(R (R Z4944 u14 14) u45 45),Z804,Z804⟩,⟨Z1637,(R Z5618 u48 48),Z1637,Z1637⟩,⟨Z2735,Z7346,Z2735,Z2735⟩,Z3828⟩⟩,⟨⟨⟨Z189,(R Z4288 u48 48),Z189,Z189⟩,⟨(R Z1070 u93 93),(R Z5226 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1923,(R Z6721 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R Z7660 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4624 u45 45) u48 48),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1217,(R Z5383 u48 48),Z1217,Z1217⟩,⟨(R u108 Z2224 108),(R Z6856 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3375⟩,⟨⟨(R Z651 u93 93),Z4811,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1426,(R Z5492 u48 48),Z1426,Z1426⟩,⟨Z2556,Z7210,Z2556,Z2556⟩,Z3614⟩,⟨⟨(R u65 Z849 65),(R (R Z4970 u14 14) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨(R Z2770 u125 125),Z7427,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R Z4998 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5703,Z1773,Z1773⟩,⟨Z2854,(R Z7491 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z317 7),(R Z4374 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5287 u45 45),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z6773,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),Z7718,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,(R Z4666 u48 48),Z499,Z499⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6910,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u71 Z733 71),Z4873,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),(R (R Z5552 u48 48) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2640 116),Z7259,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4114 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R Z5038 u14 14) u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,Z5812,Z1817,Z1817⟩,⟨(R (R Z2903 u52 52) u64 64),Z7572,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4423,Z334,Z334⟩,⟨(R u7 Z1143 7),Z5321,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,Z6807,Z2036,Z2036⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7758 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z551,(R (R Z4744 u14 14) u48 48),Z551,Z551⟩,⟨Z1355,(R Z5435 u45 45),Z1355,Z1355⟩,⟨(R u127 Z2444 127),(R Z6982 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3524⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4925 u14 14),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u127 Z1586 127),(R Z5574 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 Z2700 116),Z7314,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4259 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5205,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1863 116),(R Z5844 u48 48),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2945 57),Z7612,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4504,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,Z5346,Z1191,Z1191⟩,⟨(R (R Z2105 u42 42) u45 45),Z6834,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3335,Z7824,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z591 108),Z4790,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨(R u57 Z2516 57),Z7026,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3575⟩,⟨⟨Z808,(R Z4949 u14 14),Z808,Z808⟩,⟨Z1642,(R (R Z5625 u45 45) u48 48),Z1642,Z1642⟩,⟨(R (R Z2744 u54 54) u61 61),Z7364,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4303,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5233 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6726,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u121 Z3046 121),Z7668,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4634 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5387,Z1222,Z1222⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6862 u98 98),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3385⟩,⟨⟨(R u74 Z689 74),(R Z4820 u93 93),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u84 Z1431 84),Z5499,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7221,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3619⟩,⟨⟨(R u65 Z856 65),(R (R Z4974 u14 14) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),Z5674,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2807 126),(R (R Z7445 u28 28) u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5022 u14 14) u48 48),Z908,Z908⟩,⟨Z1782,(R Z5791 u45 45),Z1782,Z1782⟩,⟨(R u127 Z2862 127),Z7506,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4390 u45 45) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z5295 u48 48),Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R Z6785 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z3246 127),(R Z7738 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z515,Z4679,Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5415,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R Z6922 u28 28),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3488⟩,⟨⟨(R u71 Z742 71),(R Z4883 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z5557 u93 93),Z1553,Z1553⟩,⟨(R u116 Z2647 116),(R Z7269 u98 98),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4208,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5043 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R (R Z5820 u45 45) u48 48),Z1825,Z1825⟩,⟨(R u116 Z2910 116),(R Z7588 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4442 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5328 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z6812,Z2061,Z2061⟩,⟨(R u126 Z3303 126),Z7776,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4749 u14 14),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z5439,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2486 108),(R Z6995 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3534⟩,⟨⟨Z790,(R Z4932 u14 14),Z790,Z790⟩,⟨(R u127 Z1598 127),(R Z5590 u45 45),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7332,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3809⟩⟩,⟨⟨⟨Z156,Z4267,Z156,Z156⟩,⟨Z1041,Z5213,Z1041,Z1041⟩,⟨Z1908,(R Z5850 u48 48),Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z7633 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4592 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R Z5355 u45 45),Z1202,Z1202⟩,⟨Z2207,(R Z6841 u28 28),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4794,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1389,(R Z5482 u45 45),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z7189,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3591⟩,⟨⟨(R u1 Z817 1),(R (R Z4958 u14 14) u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R Z5629 u45 45),Z1651,Z1651⟩,⟨Z2755,Z7385,Z2755,Z2755⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5240 u48 48),Z1082,Z1082⟩,⟨(R u38 Z1937 38),Z6751,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3058 121),(R (R Z7689 u28 28) u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4643 u45 45),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u84 Z1227 84),(R Z5393 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2277 108),Z6868,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3422⟩,⟨⟨(R Z702 u110 110),(R Z4830 u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1437 84),Z5504,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2590 116),Z7231,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3651⟩,⟨⟨Z873,(R (R Z4983 u14 14) u45 45),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2821 u102 102),(R Z7450 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4988 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1724 38),(R Z5687 u48 48),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2831,(R Z7467 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z290,(R Z4344 u48 48),Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z5254,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6757,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7699,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4654 u48 48),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R u57 Z1242 57),(R Z5399 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6877,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3437⟩,⟨⟨(R u7 Z714 7),(R Z4842 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5523 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2626,(R Z7248 u28 28),Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4091 u14 14) u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5030 u14 14) u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,(R Z5799 u48 48),Z1792,Z1792⟩,⟨Z2874,Z7533,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4396 u48 48) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,Z5308,Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z6794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3257 127),(R (R Z7747 u28 28) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z538,Z4716,Z538,Z538⟩,⟨(R u74 Z1320 74),(R Z5425 u93 93),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u127 Z2433 127),Z6953,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),Z4891,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1565,(R (R Z5566 u48 48) u93 93),Z1565,Z1565⟩,⟨Z2659,Z7278,Z2659,Z2659⟩,Z3778⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4227 u48 48),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5054 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1849 108),(R Z5826 u45 45),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2917 116),(R Z7594 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4480,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5335 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u102 102),Z6822,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3318,(R Z7800 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z578,(R Z4777 u48 48),Z578,Z578⟩,⟨Z1372,Z5448,Z1372,Z1372⟩,⟨(R u108 Z2499 108),(R Z7010 u98 98),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3563⟩,⟨⟨Z800,(R Z4939 u14 14),Z800,Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5595,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7337,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3825⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4285 u48 48),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R Z1920 u102 102),Z6717,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3020 57),(R Z7649 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4610,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,Z5360,Z1210,Z1210⟩,⟨(R u108 Z2220 108),(R Z6848 u98 98),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3359⟩,⟨⟨(R Z646 u93 93),(R Z4806 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1421,(R Z5489 u48 48),Z1421,Z1421⟩,⟨(R u121 Z2548 121),Z7204,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u65 Z843 65),(R Z4963 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,(R Z5635 u48 48),Z1656,Z1656⟩,⟨(R Z2766 u125 125),Z7416,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4024 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R (R Z4995 u14 14) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,(R Z5691 u48 48),Z1768,Z1768⟩,⟨Z2848,Z7474,Z2848,Z2848⟩⟩,⟨⟨(R Z297 u102 102),Z4354,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1112,Z5282,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z6767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7709 u98 98),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z493,(R Z4662 u48 48),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5404,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R Z4868 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1473 u61 61),(R Z5528 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2634 u52 52),(R Z7252 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4096 u14 14) u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5034 u14 14) u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1814,Z5808,Z1814,Z1814⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7547,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4407 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5318,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6800,Z2030,Z2030⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7753 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z544,(R (R Z4737 u14 14) u93 93),Z544,Z544⟩,⟨(R u74 Z1331 74),(R Z5429 u93 93),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2440,(R Z6972 u28 28),Z2440,Z2440⟩,Z3519⟩,⟨⟨Z775,Z4901,Z775,Z775⟩,⟨(R Z1579 u63 63),(R (R Z5570 u48 48) u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7295,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4240,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5200 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),(R Z5833 u45 45),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2928,(R Z7606 u98 98),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z363 71),(R Z4487 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5343,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u102 102),(R Z6831 u98 98),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3326,Z7818,Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u74 Z587 74) 108),(R Z4785 u93 93),(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨Z1378,Z5452,Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z7017,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨Z805,(R (R Z4945 u14 14) u48 48),Z805,Z805⟩,⟨Z1638,Z5619,Z1638,Z1638⟩,⟨(R (R Z2740 u54 54) u61 61),Z7347,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨Z194,Z4291,Z194,Z194⟩,⟨Z1072,(R (R Z5227 u45 45) u93 93),Z1072,Z1072⟩,⟨(R u38 Z1925 38),(R Z6723 u98 98),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3033 57),(R Z7661 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4626 u45 45),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1219 84),Z5384,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2225 108),(R Z6857 u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3378⟩,⟨⟨(R u74 Z679 74),(R Z4817 u93 93),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩,Z3615⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2771 u125 125),Z7428,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4038,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R Z4999 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1776,Z5705,Z1776,Z1776⟩,⟨(R u127 Z2856 127),Z7494,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4376 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5288 u45 45),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z7720,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z500,(R Z4667 u48 48),Z500,Z500⟩,⟨(R u121 Z1277 121),Z5410,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6911,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u71 Z736 71),(R (R Z4876 u45 45) u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),(R Z5553 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2644 116),(R Z7265 u98 98),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5039 u14 14) u48 48),Z969,Z969⟩,⟨Z1818,(R (R Z5817 u45 45) u48 48),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7578 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4424,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5322,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z2042 38),(R Z6808 u28 28),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7762 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4745 u14 14),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1358,(R Z5436 u48 48),Z1358,Z1358⟩,⟨(R u127 Z2446 127),Z6986,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3528⟩,⟨⟨(R Z783 u48 48),(R Z4928 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u127 Z1588 127),(R Z5578 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7320,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5208 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5845 u48 48),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4506,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1196,Z5347,Z1196,Z1196⟩,⟨Z2189,Z6836,Z2189,Z2189⟩,⟨Z3337,Z7826,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4791 u45 45),Z599,Z599⟩,⟨Z1385,Z5477,Z1385,Z1385⟩,⟨(R u57 Z2518 57),Z7176,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3578⟩,⟨⟨Z809,(R (R Z4952 u14 14) u93 93),Z809,Z809⟩,⟨Z1646,(R Z5626 u45 45),Z1646,Z1646⟩,⟨Z2746,(R Z7370 u98 98),Z2746,Z2746⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R u38 Z1931 38),Z6728,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7673,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4636 u45 45),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1223,(R (R Z5390 u45 45) u48 48),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6863,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3386⟩,⟨⟨(R u74 Z690 74),(R Z4822 u93 93),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1433,Z5500,Z1433,Z1433⟩,⟨(R (R Z2585 u54 54) u58 58),Z7222,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩,⟨⟨Z859,(R (R Z4976 u14 14) u93 93),Z859,Z859⟩,⟨(R u1 Z1675 1),Z5675,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2809 126),(R Z7446 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4068 u14 14) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R Z5023 u14 14),Z915,Z915⟩,⟨Z1787,(R Z5792 u45 45),Z1787,Z1787⟩,⟨(R u127 Z2865 127),(R Z7512 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4391 u45 45) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z5296 u48 48),Z1124,Z1124⟩,⟨(R u71 Z2012 71),Z6786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3247 127),(R (R Z7741 u28 28) u98 98),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z519,Z4695,Z519,Z519⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6926,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3491⟩,⟨⟨(R u71 Z745 71),(R Z4885 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1554,Z1554⟩,⟨Z2651,(R Z7271 u98 98),Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4218,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5047 u14 14),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1831,(R (R Z5821 u45 45) u48 48),Z1831,Z1831⟩,⟨(R u116 Z2911 116),(R (R Z7589 u28 28) u98 98),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4443 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5331 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z6813,Z2064,Z2064⟩,⟨(R u126 Z3304 126),Z7782,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u74 Z573 74),Z4768,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1365 u28 28),Z5440,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2487 108),(R Z6996 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3545⟩,⟨⟨Z794,(R Z4934 u14 14),Z794,Z794⟩,⟨(R Z1600 u93 93),(R Z5591 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7333 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3818⟩⟩,⟨⟨⟨Z159,Z4268,Z159,Z159⟩,⟨Z1044,(R Z5214 u45 45),Z1044,Z1044⟩,⟨Z1909,Z5855,Z1909,Z1909⟩,⟨(R u121 Z2957 121),Z7637,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,(R Z4594 u48 48),Z386,Z386⟩,⟨(R Z1203 u20 20),(R Z5356 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u44 44),(R Z6842 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3352⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4795,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1390,(R Z5484 u45 45),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R Z7192 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩,⟨⟨(R u1 Z819 1),(R (R Z4959 u14 14) u48 48),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1652,(R Z5630 u45 45),Z1652,Z1652⟩,⟨Z2757,Z7387,Z2757,Z2757⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z5249,Z1088,Z1088⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6752,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u121 Z3059 121),(R Z7690 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4644 u45 45),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1228,(R Z5394 u45 45),Z1228,Z1228⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6869,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3425⟩,⟨⟨Z705,(R Z4831 u48 48),Z705,Z705⟩,⟨(R u84 Z1438 84),(R Z5509 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2593,Z7232,Z2593,Z2593⟩,Z3656⟩,⟨⟨Z881,(R (R Z4984 u14 14) u48 48),Z881,Z881⟩,⟨(R (R Z1706 u98 98) u105 105),(R (R Z5680 u45 45) u48 48),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨Z2825,Z7455,Z2825,Z2825⟩,(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4021 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4989 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1728,(R Z5688 u48 48),Z1728,Z1728⟩,⟨Z2832,Z7468,Z2832,Z2832⟩⟩,⟨⟨Z294,Z4347,Z294,Z294⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6758,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7705 u98 98),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4655 u48 48),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u57 Z1245 57),(R Z5400 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6882,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),Z4843,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5524 u45 45) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2629,(R (R Z7249 u28 28) u98 98),Z2629,Z2629⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4092 u14 14) u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R Z5031 u14 14) u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1802,(R Z5800 u48 48),Z1802,Z1802⟩,⟨Z2878,(R Z7539 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R Z4399 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5313 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6795,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7748 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z540,(R Z4734 u14 14),Z540,Z540⟩,⟨(R u74 Z1322 74),(R Z5426 u93 93),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u127 Z2435 127),(R Z6961 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3505⟩,⟨⟨Z754,Z4895,Z754,Z754⟩,⟨Z1574,(R (R Z5567 u48 48) u93 93),Z1574,Z1574⟩,⟨Z2665,Z7280,Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨Z88,(R Z4228 u48 48),Z88,Z88⟩,⟨(R u84 Z1010 84),Z5193,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1850 116),(R Z5828 u45 45),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2920,(R Z7596 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),(R Z4484 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5336 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u102 102),Z6823,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3319,(R Z7802 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z583 74),Z4778,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1373,Z5449,Z1373,Z1373⟩,⟨Z2500,(R Z7011 u98 98),Z2500,Z2500⟩,Z3564⟩,⟨⟨Z801,(R Z4940 u14 14),Z801,Z801⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5596,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2713 116),Z7338,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4286 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1056,Z5219,Z1056,Z1056⟩,⟨(R Z1921 u102 102),Z6719,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3021 57),(R Z7651 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4614,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1213 84),Z5361,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2222 108),Z6849,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3372⟩,⟨⟨Z647,Z4809,Z647,Z647⟩,⟨(R u84 Z1422 84),(R Z5490 u48 48),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2550 121),(R Z7205 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3611⟩,⟨⟨(R u65 Z845 65),(R Z4964 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1657,(R Z5636 u48 48),Z1657,Z1657⟩,⟨(R Z2767 u125 125),Z7417,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z4996 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨(R Z2851 u63 63),Z7476,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4356,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1114,(R (R Z5285 u45 45) u48 48),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6771 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7712,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z496,(R Z4663 u48 48),Z496,Z496⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z6907 u28 28),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z723 7),(R Z4869 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R Z5529 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2635 u52 52),(R Z7254 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4103 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R (R Z5036 u14 14) u48 48),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,Z5809,Z1815,Z1815⟩,⟨(R (R Z2901 u52 52) u54 54),Z7552,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5319 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2031 38),Z6801,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7754 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z545,(R Z4738 u14 14),Z545,Z545⟩,⟨(R Z1336 u122 122),Z5431,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u127 Z2441 127),(R Z6974 u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3521⟩,⟨⟨(R Z779 u14 14),(R Z4922 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1584,(R Z5572 u93 93),Z1584,Z1584⟩,⟨(R u116 Z2698 116),Z7301,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4253,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5201 u48 48),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5835 u45 45),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2939 57),(R Z7607 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4492,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5344 u45 45),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6832,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3327,Z7820,Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u74 Z588 74) 108),Z4786,(R u108 (R u74 Z588 74) 108),(R u108 (R u74 Z588 74) 108)⟩,⟨Z1379,(R Z5473 u45 45),Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z7022,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨Z806,(R Z4946 u14 14),Z806,Z806⟩,⟨Z1639,Z5621,Z1639,Z1639⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7356 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4295,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u93 93),(R (R Z5228 u48 48) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6724,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u57 Z3034 57),(R Z7662 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4628 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5385,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,(R Z6858 u98 98),Z2233,Z2233⟩,Z3382⟩,⟨⟨(R u74 Z683 74),(R (R Z4818 u45 45) u93 93),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1428 84),Z5495,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7219 u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3616⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1668 1),(R Z5672 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2800 126),Z7437,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),(R Z5000 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1777,(R (R Z5789 u45 45) u48 48),Z1777,Z1777⟩,⟨(R u127 Z2859 127),Z7495,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4386 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z5289 u45 45),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7735 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z503,(R Z4668 u48 48),Z503,Z503⟩,⟨(R Z1282 u93 93),Z5412,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2401,Z6912,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u71 Z739 71),(R Z4877 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1545 126),(R Z5555 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2645 116),(R Z7266 u98 98),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4191,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5040 u14 14) u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R (R Z5818 u45 45) u48 48),Z1819,Z1819⟩,⟨(R u116 Z2905 116),Z7581,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4434,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5323,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2049,(R Z6810 u98 98),Z2049,Z2049⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7769 u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4746 u14 14),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨Z2449,(R (R Z6993 u28 28) u98 98),Z2449,Z2449⟩,Z3530⟩,⟨⟨Z787,(R (R Z4929 u14 14) u45 45),Z787,Z787⟩,⟨(R u127 Z1589 127),(R Z5579 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7322 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4263,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1871,(R Z5847 u48 48),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7618,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4508,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z5349,Z1197,Z1197⟩,⟨Z2200,Z6838,Z2200,Z2200⟩,⟨Z3339,Z7834,Z3339,Z3339⟩⟩,⟨⟨Z611,(R Z4792 u48 48),Z611,Z611⟩,⟨Z1386,Z5478,Z1386,Z1386⟩,⟨(R u57 Z2524 57),(R Z7178 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩,⟨⟨Z810,(R Z4954 u14 14),Z810,Z810⟩,⟨Z1649,(R Z5627 u45 45),Z1649,Z1649⟩,⟨Z2748,Z7377,Z2748,Z2748⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6749,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7675,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4641 u45 45),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u84 Z1225 84),(R Z5391 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6864,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3388⟩,⟨⟨Z692,(R Z4823 u93 93),Z692,Z692⟩,⟨(R u84 Z1434 84),Z5501,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7227,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3642⟩,⟨⟨Z864,(R Z4979 u14 14),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5676,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),(R Z7447 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5025 u14 14),Z917,Z917⟩,⟨Z1788,(R Z5793 u45 45),Z1788,Z1788⟩,⟨(R u127 Z2866 127),Z7516,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4393 u48 48) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,Z5303,Z1125,Z1125⟩,⟨(R u71 Z2013 71),Z6787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3254 127),(R (R Z7742 u28 28) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z525,Z4699,Z525,Z525⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5422 u93 93),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2429,Z6939,Z2429,Z2429⟩,Z3498⟩,⟨⟨(R u71 Z746 71),(R Z4886 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R (R Z5560 u45 45) u93 93),Z1556,Z1556⟩,⟨Z2652,Z7272,Z2652,Z2652⟩,Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4220,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5049 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5823 u45 45),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2913,(R Z7590 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z340 7),Z4451,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5332 u45 45) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z6815,Z2074,Z2074⟩,⟨(R u126 Z3305 126),Z7784,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u74 Z575 74),Z4772,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1368,Z5445,Z1368,Z1368⟩,⟨Z2489,(R Z6998 u28 28),Z2489,Z2489⟩,Z3546⟩,⟨⟨Z796,(R Z4935 u14 14),Z796,Z796⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7334,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3820⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4278,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R Z5215 u48 48),Z1046,Z1046⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R Z7645 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4595 u48 48),Z387,Z387⟩,⟨(R Z1205 u20 20),Z5357,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u44 44),(R Z6843 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3353⟩,⟨⟨(R Z625 u45 45),Z4796,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1391,(R Z5485 u45 45),Z1391,Z1391⟩,⟨(R u121 Z2542 121),(R Z7194 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3594⟩,⟨⟨(R u1 Z823 1),(R Z4960 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,(R Z5632 u48 48),Z1653,Z1653⟩,⟨Z2758,Z7405,Z2758,Z2758⟩,Z3861⟩⟩,⟨⟨⟨Z247,(R Z4341 u48 48),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5250 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6753,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u121 Z3060 121),(R Z7691 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4650 u48 48),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1232,(R Z5395 u45 45),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6871,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),Z4834,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1443,(R Z5512 u93 93),Z1443,Z1443⟩,⟨(R u116 Z2599 116),(R Z7238 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3658⟩,⟨⟨Z882,(R Z4985 u14 14),Z882,Z882⟩,⟨(R u38 Z1713 38),(R Z5681 u45 45),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2826,(R Z7461 u98 98),Z2826,Z2826⟩,(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4022 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z4993 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,(R Z5689 u48 48),Z1765,Z1765⟩,⟨Z2837,Z7469,Z2837,Z2837⟩⟩,⟨⟨(R Z295 u102 102),Z4349,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1107,(R Z5277 u45 45),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z6759,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7706 u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z4656 u48 48),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u57 Z1248 57),(R Z5401 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2286 108),Z6903,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),Z4845,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5525 u48 48) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2632,(R Z7250 u28 28),Z2632,Z2632⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u14 14) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5032 u14 14) u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨Z2888,(R Z7540 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),(R Z4400 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z6798 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7749 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z541,(R Z4735 u14 14),Z541,Z541⟩,⟨(R u74 Z1326 74),(R Z5427 u93 93),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u127 Z2437 127),Z6964,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3506⟩,⟨⟨Z758,Z4896,Z758,Z758⟩,⟨(R Z1577 u63 63),(R (R Z5568 u48 48) u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2693 116),Z7282,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5196,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1851,(R Z5830 u45 45),Z1851,Z1851⟩,⟨(R u116 Z2921 116),Z7599,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4485 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5337 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u102 102),Z6824,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3321,(R Z7809 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z584 74),Z4781,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1374,Z5450,Z1374,Z1374⟩,⟨(R Z2504 u110 110),(R Z7015 u98 98),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3566⟩,⟨⟨Z803,(R Z4943 u14 14),Z803,Z803⟩,⟨Z1635,(R Z5617 u45 45),Z1635,Z1635⟩,⟨Z2719,Z7342,Z2719,Z2719⟩,Z3827⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4287 u48 48),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1062,(R Z5223 u93 93),Z1062,Z1062⟩,⟨(R Z1922 u102 102),Z6720,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3022 57),Z7654,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4623 u45 45) u48 48),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1215 84),(R Z5382 u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2223 108),Z6850,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3373⟩,⟨⟨(R Z649 u93 93),Z4810,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1425 84),(R Z5491 u48 48),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2551 121),Z7209,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩,⟨⟨(R u65 Z847 65),(R (R Z4967 u14 14) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1658,Z5640,Z1658,Z1658⟩,⟨(R Z2769 u125 125),Z7418,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z4997 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z5700,Z1771,Z1771⟩,⟨(R u127 Z2853 127),Z7478,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4371 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1115,(R Z5286 u45 45),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z6772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),Z7713,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z497,(R Z4664 u48 48),Z497,Z497⟩,⟨(R u121 Z1271 121),Z5408,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z6909 u98 98),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),Z4871,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5530 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2637 u52 52),(R Z7256 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R Z5037 u14 14) u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1816,Z5811,Z1816,Z1816⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7568 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4411 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5320 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2033 38),Z6805,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7756 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z546,(R Z4739 u14 14),Z546,Z546⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨(R u127 Z2443 127),Z6976,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3522⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4923 u14 14) u93 93),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1585,(R Z5573 u93 93),Z1585,Z1585⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7310 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4255,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5203,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u108 Z1862 108),(R Z5841 u48 48),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2941 57),(R Z7609 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4499,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1186,(R Z5345 u48 48),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z6833,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,Z7822,Z3333,Z3333⟩⟩,⟨⟨Z589,Z4787,Z589,Z589⟩,⟨Z1381,Z5475,Z1381,Z1381⟩,⟨(R u57 Z2515 57),Z7024,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3574⟩,⟨⟨Z807,(R Z4947 u14 14),Z807,Z807⟩,⟨Z1640,Z5622,Z1640,Z1640⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7359 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4299,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5231 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u38 Z1928 38),Z6725,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7667,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4631 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5386,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2241 u105 105),(R Z6860 u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3384⟩,⟨⟨(R u74 Z684 74),(R (R Z4819 u48 48) u93 93),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u84 Z1429 84),Z5496,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7220,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3617⟩,⟨⟨(R u65 Z854 65),(R (R Z4973 u14 14) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5673 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2803 126),Z7438,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4059 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R (R Z5021 u14 14) u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1779,(R Z5790 u45 45),Z1779,Z1779⟩,⟨(R u127 Z2860 127),(R Z7502 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4387 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5290 u45 45),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z6783 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z3245 127),(R Z7736 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z514,Z4675,Z514,Z514⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨(R (R Z2423 u45 45) u48 48),Z6920,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3475⟩,⟨⟨(R u71 Z740 71),(R Z4881 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1546 126),(R Z5556 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2646 116),(R Z7267 u98 98),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4199 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5042 u14 14),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,(R (R Z5819 u45 45) u48 48),Z1822,Z1822⟩,⟨Z2908,Z7582,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z337 7),(R Z4437 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5324,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u48 48),Z6811,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3301 126),(R Z7770 u98 98),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4747 u14 14),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),Z5438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2485 108),(R Z6994 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3531⟩,⟨⟨Z788,(R (R Z4930 u14 14) u48 48),Z788,Z788⟩,⟨(R u127 Z1597 127),Z5589,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2704 116),Z7326,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4266,Z141,Z141⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R Z1897 u45 45),(R Z5848 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4590 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,Z5354,Z1198,Z1198⟩,⟨Z2204,(R (R Z6840 u28 28) u98 98),Z2204,Z2204⟩,⟨Z3341,Z7841,Z3341,Z3341⟩⟩,⟨⟨(R Z620 u14 14),Z4793,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1388,(R (R Z5481 u45 45) u48 48),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z7182,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R Z4957 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R Z5628 u45 45),Z1650,Z1650⟩,⟨Z2749,Z7383,Z2749,Z2749⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5239 u45 45),Z1079,Z1079⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6750,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7677,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4642 u45 45),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u84 Z1226 84),(R Z5392 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6866,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3390⟩,⟨⟨(R u74 Z695 74),(R Z4824 u93 93),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u84 Z1435 84),Z5503,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2587 116),(R Z7228 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3645⟩,⟨⟨Z871,(R Z4982 u14 14),Z871,Z871⟩,⟨(R u65 Z1701 65),Z5677,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),(R Z7448 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5027 u14 14),Z932,Z932⟩,⟨Z1790,(R Z5794 u45 45),Z1790,Z1790⟩,⟨(R u127 Z2868 127),(R Z7525 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4394 u48 48) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z5304,Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z6788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3255 127),(R (R Z7743 u28 28) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z529,Z4703,Z529,Z529⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5423 u45 45) u93 93),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),Z6940,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R Z4887 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R (R Z5563 u45 45) u93 93),Z1558,Z1558⟩,⟨Z2655,Z7273,Z2655,Z2655⟩,Z3775⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4223 u45 45),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1007 84),(R Z5051 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5824 u45 45),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2914,(R Z7591 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4456,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5333 u48 48) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z6818,Z2076,Z2076⟩,⟨(R u126 Z3306 126),(R Z7797 u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u74 Z576 74) 108),Z4775,(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨Z1369,(R Z5446 u45 45),Z1369,Z1369⟩,⟨(R u108 Z2497 108),Z7003,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3547⟩,⟨⟨Z798,(R Z4937 u14 14),Z798,Z798⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7335 u98 98),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3823⟩⟩,⟨⟨⟨Z163,Z4279,Z163,Z163⟩,⟨Z1047,Z5216,Z1047,Z1047⟩,⟨Z1914,Z5866,Z1914,Z1914⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7646 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5358,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2213 u44 44),(R Z6845 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3355⟩,⟨⟨Z629,Z4797,Z629,Z629⟩,⟨Z1392,(R Z5486 u45 45),Z1392,Z1392⟩,⟨(R u121 Z2544 121),Z7196,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3608⟩,⟨⟨(R u1 Z825 1),(R Z4961 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,(R Z5633 u48 48),Z1654,Z1654⟩,⟨Z2761,(R Z7413 u28 28),Z2761,Z2761⟩,Z3862⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4342 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5251 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u38 Z1947 38) u54 54),(R Z6754 u28 28),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨Z3071,(R Z7692 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4651 u48 48),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1235,(R Z5397 u48 48),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6873,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),Z4836,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R (R Z5513 u45 45) u93 93),Z1461,Z1461⟩,⟨(R (R Z2611 u98 98) u122 122),Z7241,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3663⟩,⟨⟨Z883,(R Z4986 u14 14),Z883,Z883⟩,⟨Z1715,(R Z5683 u45 45),Z1715,Z1715⟩,⟨Z2828,(R Z7463 u98 98),Z2828,Z2828⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29102 ok29102)
