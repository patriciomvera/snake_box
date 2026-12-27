import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 7305793448880598712356) (lf 57349)) (node (lf 15235063971) (lf 8855256896282189807644) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1026938369496236104) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 8560172030501967134728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79174032212100) (lf 864776894657298443) (lf 8781541999571487998020) (lf 79174032212100)) (node (lf 129204227498147) (lf 8855301941074556616748) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493627121710) (lf 8560081960708442816524) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 96766755176584) (lf 864791188308672523) (lf 96766755176584) (lf 96766755176584)) (node (lf 132504104607917) (lf 8043744285419708792884) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (node (lf 16376365244) (lf 891795194289324054) (lf 16376365244) (lf 16376365244))) (node (node (lf 972878684649324680) (lf 1053954472319729740) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8120639541) (lf 7822338323837052616762) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 7969876230037792391194) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204357) (lf 3342687) (lf 8781478932684030279718) (lf 1204357)) (node (lf 125905692565667) (lf 918820090991411228) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128323) (lf 8855401037858544992332) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638225063) (lf 7231790286609372577804) (lf 15638225063) (lf 15638225063))) (node (node (lf 95117487743109) (lf 1116978478555529244) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 8634031084182186917932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5167996997) (lf 1103503963892465676) (lf 5167996997) (lf 5167996997)) (node (lf 7584211049) (lf 6493929535256949604372) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 864793392365174842) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 7822284278442500816950) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1103509464403476536) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7231916392896497319958) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 1117010364661170262) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 172627285393450) (lf 954868679756546112) (lf 172627285393450) (lf 172627285393450)) (node (lf 1810651) (lf 792708304429383688) (lf 1810651) (lf 1810651)) (node (lf 3424565) (lf 792726996127137824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7453313364872084783152) (lf 1409359877)) (node (lf 12282355879) (lf 9150566931048665137180) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964839618) (lf 9150611997831264501844) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584161893) (lf 6272586616372495335436) (lf 7584161893) (lf 7584161893))) (node (node (lf 647199) (lf 1053936880133685292) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 8043600170231632674868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 647239) (lf 1103483073842315286) (lf 647239) (lf 647239)) (node (lf 811091) (lf 882786895388737556) (lf 811091) (lf 811091))) (node (node (lf 14295670933) (lf 918839886428602432) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740197) (lf 8855355989767643299894) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 6051162634893771505672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 8781541974282720559126) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 1117021359509012586) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 8412670166292385923136) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 8781388844198808289288) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 1071964470836232224) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 7046897701) (lf 7822239236948668891180) (lf 7046897701) (lf 7046897701)) (node (lf 5973286983) (lf 8855491123045232099428) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545428901930) (lf 6493992581253686394892) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695919) (lf 918833289358835764) (lf 1695919) (lf 1695919)) (node (lf 1433767) (lf 8412580087702768582708) (lf 1433767) (lf 1433767)) (node (lf 7583932489) (lf 1103475378200330276) (lf 7583932489) (lf 7583932489)) (node (lf 8121147447) (lf 7969786154746709934100) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 112155286896647) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639127) (lf 9150666024534118629430) (lf 12416639127) (lf 12416639127)) (node (lf 66526426882121) (lf 6493920521460625080328) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 8560027925209495666714) (lf 3391773) (lf 3391773))) (node (node (lf 1302679) (lf 7084360458003596869660) (lf 1302679) (lf 1302679)) (node (lf 1532087) (lf 8855491103254022799424) (lf 1532087) (lf 1532087)) (node (lf 7181475939) (lf 7231916385199915925512) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 6789167521225479897124) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 6494019617145101828134) (lf 548869)) (node (lf 12013887651) (lf 8633913981795782049820) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1026940568519524424) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8191246156226359771144) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 918820095219302428) (lf 8191264204709729747014) (lf 352267)) (node (lf 6862972516324592599178) (lf 963864884029227052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1103464381473275916) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 7453313345080875483148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880044) (lf 9150566944242804670516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569923) (lf 1103500667370799146) (lf 14698569923) (lf 14698569923)) (node (lf 991297) (lf 6125057705276382412822) (lf 991297) (lf 991297))) (node (node (lf 50031738724379) (lf 1117004867103031372) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 7896161328929044070458) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 8781325793804024987656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 8560199061995336056858) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3424613) (lf 6789194546121779052586) (lf 1204359)) (node (lf 125905692565637) (lf 1053928081825792028) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878279) (lf 8191020978444014092300) (lf 16040878279) (lf 16040878279))) (node (node (lf 95118293049477) (lf 819749699241558060) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 9150548925446248644652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495237412451287052) (lf 134700106776596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 925801) (lf 6125012668180596998164) (lf 925801) (lf 925801))) (node (node (lf 10182836931262867980292) (lf 954865384912748602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 8633941017687197483062) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1103500669115629636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 8781442895090918227990) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 1080983764853276683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107371) (lf 1053947873035092032) (lf 12685107371) (lf 12685107371)) (node (lf 1810645) (lf 999873890375434248) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 891809487940616224) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 2617548809) (lf 9150638988642703196188) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 8855419057754612645974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 7305604284502109274124) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1103472078994309146) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 47830836371475) (lf 981890277923356683) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996881045) (lf 9150539923744552026166) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 6789032397843495747592) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227925) (lf 747682203089240090) (lf 3227925) (lf 3227925))) (node (node (lf 8117414155484147122316) (lf 1117024658312331376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 8043744292016778559552) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 7231871349203642138632) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 1071965570347876384) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3342721) (lf 8560181064089500958776) (lf 73735)) (node (lf 7046832137) (lf 7084387488397454164012) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 1103458883646619656) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 8560027917512914272268) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 1026919677798285323) (lf 2214731789) (lf 2214731789)) (node (lf 3288719405) (lf 954862082686779444) (lf 3288719405) (lf 3288719405)) (node (lf 1513271052682756112) (lf 1103490771363348516) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8121032793) (lf 7453313349478921994260) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416376981) (lf 117653516124167) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 8412580091001303466042) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486494280) (lf 7453151213295266594824) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845))) (node (node (lf 1297054836638056464) (lf 7896017197248293535772) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1499295) (lf 981896874993221704) (lf 1499295) (lf 1499295)) (node (lf 1876195) (lf 8560081958509419560968) (lf 1876195) (lf 1876195)) (node (lf 3260753) (lf 7231916400593078714404) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 7969786164642314584102) (lf 286731)) (node (lf 6778298403) (lf 7527136358968959959068) (lf 6778298403) (lf 6778298403)) (node (lf 14161600707) (lf 1053967664244621384) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1400971) (lf 963856091493089308) (lf 8781650087062056714310) (lf 1400971)) (node (lf 8633913991695749628042) (lf 1116987273641525292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1103473177566429196) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 8560172032700990390284) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863632) (lf 9150639001836842729524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 6272640665065582018582) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1053958868151468043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 9150548933142830039098) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 6272586614173472079880) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 891802890870751264) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7969786166841337839658) (lf 1335435)) (node (lf 1026915284114751620) (lf 8633995046589074866204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904068) (lf 9150666036628746534988) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130857454813382) (lf 675616912067182604) (lf 130857454813382) (lf 130857454813382))) (node (node (lf 7526974222789667537028) (lf 864785695783780396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 9150638997438796218412) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1103483073708097556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175186152) (lf 7231817312605183361044) (lf 16175186152) (lf 16175186152))) (node (node (lf 12147925139) (lf 1080966172666970123) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 954863182198407222) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1103509465343000646) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 8560117995003019984918) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1117012563684425818) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 7896125303430559924288) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 6272631650169745866760) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 882806686598234144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8781532981377116962864) (lf 4630814725)) (node (lf 7046832167) (lf 7084360466799689891884) (lf 7046832167) (lf 7046832167)) (node (lf 98530627489893313900199942) (lf 8855491115348650704982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145189) (lf 765688905285763084) (lf 16175145189) (lf 16175145189))) (node (node (lf 1302667) (lf 819754097556504628) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 7896044232040197341236) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1103490770692259866) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8560027921910960783380) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238822162438) (lf 1053947873035026443) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857884217955877012) (lf 8634058111277509328950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 8190984947447971807240) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 891797393312579610) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 12953542815) (lf 9150548936441364922432) (lf 12953542815) (lf 12953542815)) (node (lf 14967038159) (lf 8191102041038283653128) (lf 14967038159) (lf 14967038159)) (node (lf 3342663) (lf 6789149506826970382372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 8560262128882793775160) (lf 1122439)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 134699301470216) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857655943338) (lf 6789167508031340363788) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473609) (lf 1080962874132037639) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 1080962874132201524) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1103509463061299236) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 8781532965983954173972) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 128651921014856) (lf 14564139159) (lf 14564139159)) (node (lf 35737953558581) (lf 918836583665827898) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 5682272789415183171592) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 8560054946807259938842) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879269613584) (lf 9150395794262824747036) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 4362543137) (lf 1117004865827602504) (lf 4362543137) (lf 4362543137)) (node (lf 1925347) (lf 7969822176946659196936) (lf 1925347) (lf 1925347)) (node (lf 3391829) (lf 8560081973902582349860) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 7453313359374526644262) (lf 548899)) (node (lf 6778429477) (lf 8412580074508629049372) (lf 6778429477) (lf 6778429477)) (node (lf 8338874188302428700867) (lf 1117021358502264904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 6124985642184786214924) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 80999653353768227677749252) (lf 1053928084040663068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 1103489670241091596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 7969903243938975268876) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 1080963973643681803) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 8855274924974350483510) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522401300) (lf 1103490772705525816) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3285391) (lf 8781397859094644441110) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 8855491099955487916090) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 7453178234893030866952) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 882796790993436704) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3506539) (lf 7453367404769078444074) (lf 1597603)) (node (lf 3691307043) (lf 8855392004271011168284) (lf 3691307043) (lf 3691307043)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857051930790) (lf 7453160222693544607756) (lf 130857051930790) (lf 130857051930790))) (node (node (lf 253969) (lf 954857688331354156) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 819754093060210740) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1103509461987557396) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175136944) (lf 738671705165398036) (lf 16175136944) (lf 16175136944))) (node (node (lf 12147990677) (lf 1116994971498381370) (lf 12147990677) (lf 12147990677)) (node (lf 11363446580124630417428) (lf 1053942375476953142) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 47834326425623) (lf 5460866824533992112136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 7969876227838769135638) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1117018059967332363) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 8855355995265201438784) (lf 12685107381) (lf 12685107381)) (node (lf 12913148743045081579550) (lf 7305649318299359805448) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 891820483057057824) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 8560199074089963962416) (lf 13221568645)) (node (lf 3825606693) (lf 8855247897879028072492) (lf 3825606693) (lf 3825606693)) (node (lf 963883583311200390) (lf 9150612001129799385178) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 891789696731185164) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 864790088797028363) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 7527136372163099492404) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 134703328296992) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 7305676346494193844244) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 1080969473014235200) (lf 12282159251) (lf 12282159251)) (node (lf 11437512781245968695334) (lf 8855464076158700388406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 999917878962077846) (lf 5682263782215928414216) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3195163) (lf 6493992588950267789338) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 8855211860285916020764) (lf 6375596055) (lf 6375596055)) (node (lf 1581231) (lf 9150566950839874437184) (lf 1581231) (lf 1581231)) (node (lf 1818844) (lf 6789167505832317108232) (lf 1818844) (lf 1818844)) (node (lf 3244363) (lf 8191102056431446442020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 7453376426261984362564) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 7896071249239915102252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028745) (lf 1103478674856214536) (lf 7047028745) (lf 7047028745)) (node (lf 62129856929839) (lf 8781415867995595816972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 401425) (lf 1116991671687872523) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 7896161325630509187124) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 1103483074916057126) (lf 5839151123) (lf 5839151123)) (node (lf 1121530463204868280) (lf 8781541973183208931348) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139145) (lf 136348502523976) (lf 14564139145) (lf 14564139145)) (node (lf 66524816023607) (lf 1026922976333332538) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777877) (lf 6272568599774962565128) (lf 1777877) (lf 1777877)) (node (lf 3260711) (lf 7453313352777456877594) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 12953526449) (lf 1053958868151468104) (lf 12953526449) (lf 12953526449)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 7453313358275015016484) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 7969876235535350530084) (lf 90117)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1053959967663112264) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 8781532959386884407304) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1138699) (lf 864776899690758172) (lf 7969903274725300846660) (lf 1138699)) (node (lf 129205167038635) (lf 9150449846254446313516) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 1103509461182251016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 8781442889593360089100) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 100064618414134) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 8855401024664405458996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 1103483075184492586) (lf 14698602707) (lf 14698602707)) (node (lf 1958111) (lf 972859988789952534) (lf 1958111) (lf 1958111))) (node (node (lf 118759605059720) (lf 1080976068271767563) (lf 118759605059720) (lf 118759605059720)) (node (lf 8120705081) (lf 7896125300132025040954) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224275530) (lf 7453160220494521352200) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7453376403172240179226) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3514795) (lf 7305793449980110340134) (lf 1335429)) (node (lf 125906229436579) (lf 954848888547246108) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 9150548943038434689100) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927431) (lf 7305577262904345001996) (lf 16040927431) (lf 16040927431))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8855392013067104190508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5167996941) (lf 1103509461450686476) (lf 5167996941) (lf 5167996941)) (node (lf 925807) (lf 7305586274501646270484) (lf 925807) (lf 925807))) (node (node (lf 46732801122323) (lf 102263910105146) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 1103512762938409016) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 1026940568519524363) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 172627285393434) (lf 963875879145504832) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832853205) (lf 828737101985218568) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 891806189405683744) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 7969822198936891752496) (lf 2483101701)) (node (lf 819750800901554310) (lf 8855464061865049227292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284410613892) (lf 8855491114249139077204) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738633) (lf 6493947545257412608012) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 1080958476085461003) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 8412535051706494795828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 778319) (lf 1103489670912180246) (lf 778319) (lf 778319)) (node (lf 811059) (lf 891794094777696276) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 954868679756480523) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 9150503894947532996662) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 6124949611188743929864) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326223) (lf 8781559988681230073878) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 1117021358502264843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 8634031095177303195712) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 6272640657369000624136) (lf 1827035) (lf 1827035)) (node (lf 3227973) (lf 972886377069330464) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8781532985775163473976) (lf 13221666949)) (node (lf 7046733833) (lf 7896026213243641315372) (lf 7046733833) (lf 7046733833)) (node (lf 7047028807) (lf 9150639028225121796196) (lf 7047028807) (lf 7047028807)) (node (lf 1630361895557480490) (lf 6789140486433576091660) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7600842271574581133446) (lf 954862082686615563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 8633941016587685855284) (lf 16040452263) (lf 16040452263)) (node (lf 7583899665) (lf 1103478676735262756) (lf 7583899665) (lf 7583899665)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 112159246352456) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 864793387868880954) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 6789068426640514777096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 6789149501329412243482) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 810733699665920028) (lf 14966579351) (lf 14966579351)) (node (lf 1532079) (lf 9150639008433912496192) (lf 1532079) (lf 1532079)) (node (lf 6778806339) (lf 7305703361494888349704) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 7231889378995314442276) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 6789167522324991524902) (lf 155655)) (node (lf 15235113123) (lf 8855274910680699322396) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 1053962166686400584) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 8560181037701221892104) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 614411) (lf 954848891969896476) (lf 8781560015069509140550) (lf 614411)) (node (lf 8633859947400709554314) (lf 981879282807144492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 1103466580496564236) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974511) (lf 8560117989505461846028) (lf 1974511) (lf 1974511))) (node (node (lf 3422740499) (lf 954863182198259723) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 8855464075059188760628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569875) (lf 1103512761998884906) (lf 14698569875) (lf 14698569875)) (node (lf 925761) (lf 6493992586751244533782) (lf 925761) (lf 925761))) (node (node (lf 50031738740763) (lf 963886874261880843) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 8855392020763685584954) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350219) (lf 693629111553441800) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 8781650062872800903194) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3457381) (lf 7231916403891613597738) (lf 1335431)) (node (lf 125906229436549) (lf 1080949679992668188) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 9150611993433217990732) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040878247) (lf 8559955859918876213260) (lf 16040878247) (lf 16040878247))) (node (node (lf 112710479093893) (lf 819749699509993516) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 9150566939844758159404) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 1103472078591655956) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161841) (lf 6272586620770541846548) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981046450943836164) (lf 1026922976333217803) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 8855301946572114755638) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1103509465208782916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 7231952421693516349462) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1080983766665396314) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 1080969471201968192) (lf 12685107355) (lf 12685107355)) (node (lf 1810637) (lf 1044909887320227848) (lf 1810637) (lf 1810637)) (node (lf 3424567) (lf 972874282441244704) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 7453367408067613327408) (lf 4630618117)) (node (lf 7046750245) (lf 9150666010240467468316) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276964839556) (lf 9150566962934502342742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121098345) (lf 7969687071156861091852) (lf 8121098345) (lf 8121098345))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 7084387492795500675124) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103473178505953306) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 981890281211904064) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 8634040096878999814198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 7231754255613330292744) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 765696601867157530) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651824268) (lf 6641602571436743295004) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7084401006900703232156) (lf 8412679173491640680512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1827023) (lf 7305658325498614562824) (lf 1827023) (lf 1827023)) (node (lf 3227975) (lf 1071975465952673824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 102263909990407) (lf 8781541992974418231352) (lf 188423)) (node (lf 7046897673) (lf 837764093523214380) (lf 7046897673) (lf 7046897673)) (node (lf 5973286981) (lf 1103463281693196296) (lf 5973286981) (lf 5973286981)) (node (lf 129207851638955) (lf 6789149493632830849036) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 1026919680415924276) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 963869282075738164) (lf 4362477615) (lf 4362477615)) (node (lf 1513271052682723344) (lf 1103492970386636836) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8121032761) (lf 8560117993903508357140) (lf 8121032761) (lf 8121032761))) (node (node (lf 14563860629) (lf 117656804573256) (lf 14563860629) (lf 14563860629)) (node (lf 12282290327) (lf 8633941019886220738618) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 8191020976244990836744) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 6494019610548032061466) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879269629980) (lf 8043591149838238384156) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 864793395251757214) (lf 1026932871938015304) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15772459235) (lf 7231952413996934955016) (lf 15772459235) (lf 15772459235)) (node (lf 3293521) (lf 7305703376888051138596) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 8560081975002093977638) (lf 548875)) (node (lf 55528357404707) (lf 7822284264148849655836) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 1080989262411497544) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867797004484) (lf 5682263784414951669772) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1663115) (lf 981870486713761803) (lf 8781623067663315697738) (lf 1663115)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1103475376589717516) (lf 129206509461699) (lf 129206509461699)) (node (lf 1958123) (lf 8781532961585907662860) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 1053942377423388726) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9150666023434607001652) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 1103500667773452336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 6789149499130388987926) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 1080980466318344203) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 9150566947541339553850) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 6789095448238279049224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 1044925280483049504) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3391851) (lf 8560081977201117233194) (lf 1597579)) (node (lf 1026919682161262724) (lf 8855355975473992138780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289283) (lf 8412679184486756958292) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857454813350) (lf 6493929530858903093260) (lf 130857454813350) (lf 130857454813350))) (node (node (lf 7527046280383705464964) (lf 94567060275244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 9150666019036560490540) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027460) (lf 1103489670777962516) (lf 120960038027460) (lf 120960038027460)) (node (lf 132507124957360) (lf 7305604288900155785236) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14295408787) (lf 1080966174479351866) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 963870381587365942) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1103512763877933126) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 8781478923887937257494) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1053967666459263076) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8043699256020504772672) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 6493992579054663139336) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 891813885987192864) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 7969885249331675054128) (lf 9463472261)) (node (lf 3825524745) (lf 7822230229749414133804) (lf 3825524745) (lf 3825524745)) (node (lf 12027628456416746422278) (lf 9150639020528540401750) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712016101) (lf 792710503452639244) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433739) (lf 837768490630152203) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 8855274923874838855732) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 134701180551200) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 6789149498030877360148) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 1053947875249963072) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 8855419040162426601526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 8559919828922833928200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 972862187813208090) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 7822194192156302082076) (lf 6375612447) (lf 6375612447)) (node (lf 1581243) (lf 8412697187890150195264) (lf 1581243) (lf 1581243)) (node (lf 14967087321) (lf 8560036922513145774088) (lf 14967087321) (lf 14967087321)) (node (lf 3408201) (lf 7231871364596804927524) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 8781623057767711047736) (lf 1237127)) (node (lf 58827831877675) (lf 864785691287486508) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 1103472077786349576) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207784521898) (lf 7305676342096147333132) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139273) (lf 1080962874132037643) (lf 139273) (lf 139273)) (node (lf 62126769446957) (lf 1116991671688036404) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 1103512761596231716) (lf 6107603027) (lf 6107603027)) (node (lf 136905574121688) (lf 7453376399873705295892) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12416360585) (lf 128652189450312) (lf 12416360585) (lf 12416360585)) (node (lf 3825655861) (lf 954865381221662778) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 675614713043927048) (lf 1777879) (lf 1777879)) (node (lf 3293473) (lf 7305703371390492999706) (lf 3293473) (lf 3293473))) (node (node (lf 1335331) (lf 6863008536317934354460) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 963886874261880904) (lf 4362477601) (lf 4362477601)) (node (lf 1859779) (lf 8191183105831576469512) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 8781442902787499622436) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 7969822193439333613606) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 8633941003393546321948) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1117024657037197384) (lf 1613893) (lf 1613893)) (node (lf 1099005867796758692) (lf 6272559594774731063308) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 81000833945388945089052676) (lf 1080949679992307723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 1103490769752735756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 8781559983183671934988) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 1103492971728814136) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1117009265149542484) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780468) (lf 9150639005135377612858) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999920078253801626) (lf 8781343808202534502408) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309873) (lf 891803990382395424) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7969885246033140170794) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 9150539909450900865052) (lf 3691372583) (lf 3691372583)) (node (lf 117111747289221) (lf 8855419056655101018196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 8781325796003048243212) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 963864887586111532) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 7527091336166825705524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960037978252) (lf 134700240994326) (lf 120960037978252) (lf 120960037978252)) (node (lf 974947) (lf 747678904554356756) (lf 974947) (lf 974947))) (node (node (lf 14295474325) (lf 105562176553024) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 1080963973643829302) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 5534653800828964536328) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 8781532967083465801750) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 1117018061242564708) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 9150503900445091135552) (lf 12685107373) (lf 12685107373)) (node (lf 1576312102422429726) (lf 7453223270889304653832) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 8781623053369664536624) (lf 10000375941)) (node (lf 3288637449) (lf 9150395803058917769260) (lf 3288637449) (lf 3288637449)) (node (lf 4899528773) (lf 8855491117547673960538) (lf 4899528773) (lf 4899528773)) (node (lf 61030076604459) (lf 972854491231813644) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 864790093830291508) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 7822284277342989189172) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 134703462531104) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 8781415872393642328084) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 1116998269764829248) (lf 12282224791) (lf 12282224791)) (node (lf 11437512781245968695318) (lf 9150611981338590085174) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777753) (lf 666607513789169672) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 6789140494130157486106) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 1581215) (lf 8634103152771341254720) (lf 1581215) (lf 1581215)) (node (lf 1818840) (lf 7231889363602151653384) (lf 1818840) (lf 1818840)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086345) (lf 819740897712504843) (lf 7969885260326791331908) (lf 4899086345)) (node (lf 102816082665643) (lf 8043645201829859950636) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527523827993837576) (lf 1103483072902791176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1648379043718709326) (lf 7231916387398939181068) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 8043735278220454035508) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 1103489671985922086) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 6125012669280108625942) (lf 2007261) (lf 2007261))) (node (node (lf 101165137297544) (lf 136347495497739) (lf 101165137297544) (lf 101165137297544)) (node (lf 8120639543) (lf 1053944574500208698) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 6493929528659879837704) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 8560117997202043240474) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 1080980466318344264) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 7453367386077380771848) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7969822192339821985828) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 7969885242734605287460) (lf 155653)) (node (lf 12013854883) (lf 7084387479601361141788) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1080981565829988424) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 7453376393276635529224) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 106507) (lf 85770967253020) (lf 8560262135479863541828) (lf 106507)) (node (lf 129205167055019) (lf 918828887084433452) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385855918090) (lf 1103512759717183496) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194347) (lf 7231952416195958210572) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 918834388602028086) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 9150548929844295155764) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1103489672254357546) (lf 14430134467) (lf 14430134467)) (node (lf 1949918) (lf 1044917583901622294) (lf 1949918) (lf 1949918))) (node (node (lf 118759605043336) (lf 1080976070084001868) (lf 118759605043336) (lf 118759605043336)) (node (lf 11511308769138242404404) (lf 8855355991966666555450) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1558297154224275482) (lf 8191029983444245594120) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 7969885237237047148570) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3375461) (lf 7453367402570055188518) (lf 1597573)) (node (lf 99517413499013) (lf 981870486714122268) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505183301) (lf 8855419052257054507084) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040927399) (lf 7453151215494289850380) (lf 16040927399) (lf 16040927399))) (node (node (lf 112710479126669) (lf 1116978478823964700) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 9150539918246993887276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1103512759985618956) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 8781325800401094754324) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 918836587893719098) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 8043645207327418089526) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 1103490773510832196) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 1026940571136852058) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 172627285327898) (lf 981890277923422272) (lf 172627285327898) (lf 172627285327898)) (node (lf 14832853197) (lf 882780298318970888) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 1071950177184858144) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8560118009296671146032) (lf 4630585349)) (node (lf 3288653861) (lf 9150611967044938924060) (lf 3288653861) (lf 3288653861)) (node (lf 1026932878448541828) (lf 9150639019429028773972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032805) (lf 6789095450437302304780) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044590002182) (lf 1080958477897957420) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8633895980591412068404) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 1103490770423824406) (lf 909391) (lf 909391)) (node (lf 679987) (lf 972858889278324756) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 954868683447631936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 8634031089679745056822) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 6272523563778688778248) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178773) (lf 8781623039076013375510) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651873428) (lf 1117021359777448042) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 8855392024062220468288) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 6494001586253917896712) (lf 14967038159) (lf 14967038159)) (node (lf 3342661) (lf 999907975236206624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7453376419664914595896) (lf 13221798021)) (node (lf 3825606665) (lf 8855256905078282829868) (lf 3825606665) (lf 3825606665)) (node (lf 4899528713) (lf 9150666049822886068324) (lf 4899528713) (lf 4899528713)) (node (lf 13355938164155175485482) (lf 7231862344203410636812) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187857) (lf 981883680853491723) (lf 1187857) (lf 1187857)) (node (lf 1958063) (lf 8855301945472603127860) (lf 1958063) (lf 1958063)) (node (lf 1513252360850833424) (lf 1103483074781839396) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2039929) (lf 8781442893991406600212) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 112159514787912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388647) (lf 7822284280641524072506) (lf 12282388647) (lf 12282388647)) (node (lf 1549287205854937160) (lf 7231790284410349322248) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3473693) (lf 7231871359099246788634) (lf 3473693) (lf 3473693))) (node (node (lf 1826975) (lf 7527082315773431414812) (lf 1826975) (lf 1826975)) (node (lf 1532063) (lf 9150666030031676768320) (lf 1532063) (lf 1532063)) (node (lf 6778806307) (lf 7453277314084833198088) (lf 6778806307) (lf 6778806307)) (node (lf 3211601) (lf 8560054952304818077732) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 6789194543922755797030) (lf 548871)) (node (lf 8338730055520019054755) (lf 9150422815860589019164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 1080983764853276744) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 8781541966586139164680) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1155211) (lf 954848888546885643) (lf 8560262136579375169606) (lf 1155211)) (node (lf 8633913991695816810634) (lf 1053936877918814252) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509478091) (lf 134699569905676) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 7305793435686459179020) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 9150611980239078457396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8043744303020015894674) (lf 1103483075587145776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 211114286514240) (lf 6789140491931134230550) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 85231410240267290920763402) (lf 981901273039798283) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 9150539925943575281722) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 6051225685288554807304) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 747687700647411744) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3506533) (lf 7305703380186586021930) (lf 1597575)) (node (lf 810742502000967812) (lf 1116978477548503068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 8855491109851092566092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15235342503) (lf 8781316788803793485836) (lf 15235342503) (lf 15235342503))) (node (node (lf 112711552966797) (lf 837764098019508268) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 925745) (lf 6493947549655459119124) (lf 925745) (lf 925745))) (node (node (lf 10182981059645083369476) (lf 1026922978950807610) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1103512763743715396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 7305739397988488773654) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 1117012563415990362) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824107) (lf 1116998268757803072) (lf 12550824107) (lf 12550824107)) (node (lf 1810589) (lf 1071931485487104008) (lf 1810589) (lf 1810589)) (node (lf 3326265) (lf 1044931877552914464) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 7969876242132420296752) (lf 2483200005)) (node (lf 3825606695) (lf 6715425585324827770924) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 8855464093750886432854) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 738667307118886924) (lf 7584161865) (lf 7584161865))) (node (node (lf 1433745) (lf 819754097288069172) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 837768491569725492) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1103483074110750746) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7305649324896429572116) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 1026926274868150283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759956) (lf 8855401025763917086774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 7305541231908302716936) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 828746997589868570) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 12953542839) (lf 8634040102376557953088) (lf 12953542839) (lf 12953542839)) (node (lf 1826975) (lf 7453232278088559411208) (lf 1826975) (lf 1826975)) (node (lf 3260743) (lf 6272640672762163413028) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 105562176487435) (lf 8560199078488010473528) (lf 319495)) (node (lf 10920940896786848202788) (lf 7822257251347178405932) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 7047028805) (lf 1103464381204840456) (lf 7047028805) (lf 7047028805)) (node (lf 130857656139978) (lf 7231871351402665394188) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139277) (lf 1053941277911760948) (lf 139277) (lf 139277)) (node (lf 62126769446959) (lf 981883680853655604) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052548505616) (lf 1103500666968145956) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 8120901689) (lf 7305793440084505690132) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416376969) (lf 119856096297032) (lf 12416376969) (lf 12416376969)) (node (lf 828762948696850582) (lf 8855301948771138011194) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903762043093) (lf 8559955857719852957704) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 6789167515727921758234) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808796176) (lf 8412526031313100505116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 1053954470104891464) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 7305739390291907379208) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 7453277329477995986980) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7231952430489609371686) (lf 286739)) (node (lf 3557138469) (lf 7896071240443822080028) (lf 3557138469) (lf 3557138469)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004452) (lf 666609712812425228) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1155085) (lf 981870490002604060) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7896125292435443646508) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 1103478675124649996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 7969885229540465754124) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 7822257256844736544822) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 1103509463866605616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 1080980468130512980) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184565) (lf 8855464078357723643962) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410684874907) (lf 7231817306008113594376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 765703198936973344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3441003) (lf 7453313361573549899818) (lf 1335443)) (node (lf 1026919682631049348) (lf 9150503880653881835548) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311491) (lf 8634040113371674230868) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558517047462) (lf 7231799293808627335180) (lf 127558517047462) (lf 127558517047462))) (node (node (lf 7527046286980976582794) (lf 94567328710700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 6863008549512073887796) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 1103490770289606676) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186096) (lf 7453178241490100633620) (lf 16175186096) (lf 16175186096))) (node (node (lf 117110136283283) (lf 1116994971229945914) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 981884780365283382) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 1103509465611436106) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 1080989262411497483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 846779546229620890) (lf 8412634137495366893632) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 909828284765110304) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 8560181059691454447664) (lf 10000343173)) (node (lf 7046897703) (lf 7896017206044386557996) (lf 7046897703) (lf 7046897703)) (node (lf 12027664488512367419398) (lf 9150666042126304673878) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712081641) (lf 828739301008474124) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695883) (lf 837768496066019380) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 134701314785312) (lf 14966972619) (lf 14966972619)) (node (lf 134155586912434) (lf 7305658332095684329492) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 84023517546408279781031942) (lf 1080969472745799744) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 999917878962176198) (lf 8781280757807751200776) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326231) (lf 6125057707475405668378) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 2080595991) (lf 2080595991)) (node (lf 12953510047) (lf 8634058116775067467840) (lf 12953510047) (lf 12953510047)) (node (lf 14899970264) (lf 8781397851398063046664) (lf 14899970264) (lf 14899970264)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 810733698323546123) (lf 8560289150480558047288) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7527136367765052981292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159881) (lf 1103473177297993736) (lf 7047159881) (lf 7047159881)) (node (lf 1071985919098699946) (lf 7453250294686092181516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 1080962875944468532) (lf 3288604689) (lf 3288604689)) (node (lf 7583834161) (lf 8855355988668131672116) (lf 7583834161) (lf 7583834161)) (node (lf 6107619411) (lf 1103475378334548006) (lf 6107619411) (lf 6107619411)) (node (lf 136905574121656) (lf 7969885233938512265236) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14563844233) (lf 131950455947336) (lf 14563844233) (lf 14563844233)) (node (lf 66524279136309) (lf 963872580610621498) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 6051207670890045292552) (lf 16711885015) (lf 16711885015)) (node (lf 3326241) (lf 7231952423892539605018) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 7084369465202851627036) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 981901273039798344) (lf 12953559225) (lf 12953559225)) (node (lf 1859747) (lf 8560117987306438590472) (lf 1859747) (lf 1859747)) (node (lf 3473749) (lf 7231952429390097743908) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8191183122324250886182) (lf 1106053)) (node (lf 55528357404677) (lf 8855301932278463594524) (lf 55528357404677) (lf 55528357404677)) (node (lf 42336097181763) (lf 8855392030659290234956) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040927459) (lf 6493920523659648335884) (lf 16040927459) (lf 16040927459))) (node (node (lf 81000834017446539126980612) (lf 1080949681804935196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 9150503889449974857772) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058124478159274122) (lf 1103492968776024076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958095) (lf 8560262104693537964044) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 864791188845625398) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1103500668310323256) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 7305676347593705472022) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 1117010364392734806) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 9150666026733141884986) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 738665108095631368) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375413) (lf 909818389160312864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3162479) (lf 8781541985277836836906) (lf 1089541)) (node (lf 10846928735012479320070) (lf 9150548916650155622428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311429) (lf 9150566961834990714964) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 6051225687487578062860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 981879286095626284) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1103472078725873686) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 765693303332274196) (lf 974931) (lf 974931))) (node (node (lf 12147925125) (lf 105562444988480) (lf 12147925125) (lf 12147925125)) (node (lf 1387139475112755220) (lf 1116992771199664182) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 65426780905495) (lf 5682227753418909384712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 7453376400973216923670) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 1080992562758418538) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 7896161332227578953792) (lf 12685107357) (lf 12685107357)) (node (lf 1576312102153994270) (lf 8191093033839028895752) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3547567) (lf 999906875724562464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 7046832165) (lf 7084369473998944649260) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 1071933684510359564) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433759) (lf 98965106786356) (lf 1433759) (lf 1433759)) (node (lf 1433771) (lf 7896071253637961613364) (lf 1433771) (lf 1433771)) (node (lf 16040845519) (lf 134704670638112) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 7231916391796985692180) (lf 2007221) (lf 2007221))) (node (node (lf 14429708439) (lf 1116998268757737483) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957927) (lf 8855491097756464660534) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 6051198663690790535176) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 7231862351899992031258) (lf 3326235) (lf 3326235))) (node (node (lf 1302683) (lf 6715425576528734748700) (lf 1302683) (lf 1302683)) (node (lf 12550856879) (lf 8855464081656258527296) (lf 12550856879) (lf 12550856879)) (node (lf 1802456) (lf 8781415865796572561416) (lf 1802456) (lf 1802456)) (node (lf 3391821) (lf 8781397866791225835556) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 8191246189211708604484) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 8412580083304722071596) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 7305703363693911605260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 8855392017465150701620) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 1103500667102363686) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 747680004065984534) (lf 2007229) (lf 2007229))) (node (node (lf 118757323341960) (lf 136348770959432) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362543157) (lf 1080966172667084858) (lf 4362543157) (lf 4362543157)) (node (lf 2040025) (lf 6789077433839769534472) (lf 2040025) (lf 2040025)) (node (lf 3408169) (lf 8781478926086960513050) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 7896026204447548293148) (lf 11476967587) (lf 11476967587)) (node (lf 106115490054320) (lf 1117009263874179144) (lf 106115490054320) (lf 106115490054320)) (node (lf 57731139264581) (lf 7969876220142187741192) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408215) (lf 8560118002699601379364) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 8560199067492894195748) (lf 286725)) (node (lf 15235080355) (lf 837755297430192156) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 1117010363385823304) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 7969885227341442498568) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 221195) (lf 85771235688476) (lf 8781623064364780814404) (lf 221195)) (node (lf 129205167022243) (lf 954857684640268332) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 7305739392490930634764) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 8855419039062914973748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 1103490771766001706) (lf 14430134419) (lf 14430134419)) (node (lf 991345) (lf 1071939182068498454) (lf 991345) (lf 991345))) (node (node (lf 1269787) (lf 1117004865827602443) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 9150503897146556252218) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224209946) (lf 8559964864919107715080) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 8781541976481743814682) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3391845) (lf 8560181054193896308774) (lf 1138823)) (node (lf 125906229502117) (lf 1026906483658915868) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 9150566957436944203852) (lf 55531042054213) (lf 55531042054213)) (node (lf 15637995687) (lf 7969660049559096819724) (lf 15637995687) (lf 15637995687))) (node (node (lf 112711552868493) (lf 810742500255236140) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 8855401020266358947884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5167947789) (lf 1103466581033435156) (lf 5167947789) (lf 5167947789)) (node (lf 7584210993) (lf 6051225691885624573972) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801122309) (lf 954865381221548043) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1103492972534120516) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 8560081966206000955414) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 1053962168901124186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 1026926274868215872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 891787497707929608) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 882802288551657504) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 8781478938181588418608) (lf 1409392645)) (node (lf 3825524773) (lf 8855491083462813499420) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276495052932) (lf 9150666041026793046100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258185) (lf 7231817308207136849932) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187979) (lf 1116987274648551468) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 8855256909476329340980) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 134700509429786) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1071938082556870676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 963875882702389312) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8855392018564662329398) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 6493884492663606050824) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 738675003700281370) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873420) (lf 1117024657037197323) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 9150539929242110165056) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 6789149491433807593480) (lf 1827031) (lf 1827031)) (node (lf 3162439) (lf 1044943972181000224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7969885253729721565240) (lf 1105927)) (node (lf 7046897713) (lf 9150404810258172526636) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 9150666053121420951658) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7453223273088327909388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 981883684142137396) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 9150449850652492824628) (lf 1450033) (lf 1450033)) (node (lf 12396716463577138528272) (lf 1103489671851704356) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147449) (lf 7305739396888977145876) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659209) (lf 116557292929096) (lf 10134659209) (lf 10134659209)) (node (lf 12282388631) (lf 7896071256936496496698) (lf 12282388631) (lf 12282388631)) (node (lf 1549304248486510664) (lf 7305577260705321746440) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3490077) (lf 7305658335394219212826) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808796176) (lf 7822230220953321111580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1499311) (lf 954875276826345544) (lf 1499311) (lf 1499311)) (node (lf 7181459491) (lf 7969786148149640167432) (lf 7181459491) (lf 7181459491)) (node (lf 3244369) (lf 6789194542823244169252) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 7305703377987562766374) (lf 155659)) (node (lf 1351717) (lf 864776895194464284) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1117012562409111624) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 8781650052977196253192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 963856091224653852) (lf 8781623065464292442182) (lf 1269899)) (node (lf 8633913990596238000266) (lf 1080958476085690412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1103472078054785036) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194319) (lf 7969876222341210996748) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880016) (lf 8855491096656953032756) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1744981) (lf 1103489672657010736) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1026937269984591883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8855401027962940342330) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 6125012661583527231496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 882795691481792544) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3539301) (lf 7453277332776530870314) (lf 1204363)) (node (lf 1026919682631049378) (lf 8412634117704157593628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 9150639015030982262860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040648871) (lf 5682272791614206427148) (lf 16040648871) (lf 16040648871))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1103475377126588436) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 6789095454835348815892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 1053944576715079738) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 918834384642572342) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834291348) (lf 1103500669249847366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 7969822184643240591382) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550824091) (lf 7822338327135587500096) (lf 12550824091) (lf 12550824091)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 1071953475719790624) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 3288653833) (lf 6862999537914772619308) (lf 3288653833) (lf 3288653833)) (node (lf 47834058006599) (lf 9150611998930776129622) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032777) (lf 747674506507845644) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695889) (lf 819754091852234763) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 7822257255745224917044) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1103489671180615706) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7969732111551181389844) (lf 1859795) (lf 1859795))) (node (node (lf 10256777031044682629126) (lf 1026926277485690944) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002839869819446395028) (lf 9150548930943806783542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 882790193923620890) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 7084324429206577840156) (lf 2214846491) (lf 2214846491)) (node (lf 12953542831) (lf 8855401031261475225664) (lf 12953542831) (lf 12953542831)) (node (lf 14967070935) (lf 7969741112153366380552) (lf 14967070935) (lf 14967070935)) (node (lf 3293511) (lf 6494001601647080685604) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 112159246352395) (lf 8781560007372927746104) (lf 581639)) (node (lf 10920940896786848186376) (lf 8855274919476792344620) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 4899512329) (lf 1103466580228128776) (lf 4899512329) (lf 4899512329)) (node (lf 130857656139946) (lf 6494019602851450667020) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731785) (lf 1053941278180196404) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 1026919677798449204) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1103503965503078436) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 8560172037099036901396) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563860617) (lf 125353386082376) (lf 14563860617) (lf 14563860617)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 8781316786604770230280) (lf 14564384981) (lf 14564384981)) (node (lf 3244321) (lf 7305676349792728727578) (lf 3244321) (lf 3244321))) (node (node (lf 1297071879269629968) (lf 8855247889082935050268) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35737953509409) (lf 1080976068271767624) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 7453313342881852227592) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 7969786163542802956324) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 7305739406784581795878) (lf 548883)) (node (lf 6778363941) (lf 8043645193033766928412) (lf 6778363941) (lf 6778363941)) (node (lf 15235375299) (lf 1080992560946430024) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42334217805837) (lf 1026906483658555403) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 1103483073171226636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 8781541968785162420236) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 8633913996089433210934) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 1103489673193881656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 7453232285785140805654) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 1117009264881107028) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 7305604282303086018568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506477) (lf 828753594659684384) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8560118005998136262698) (lf 1597587)) (node (lf 1368103) (lf 8634031075386093895708) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857454583974) (lf 7305586270103599759372) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 7084369478396991160372) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960038027404) (lf 1103492969312894996) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507124957360) (lf 7969687075554907602964) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10537312389) (lf 1116994970222805003) (lf 10537312389) (lf 10537312389)) (node (lf 1387139475112869908) (lf 1026920777310076982) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106488855) (lf 1103509466550960216) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 7453367393773962166294) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 1080989264223535204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559227) (lf 8633995066380284166208) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938719) (lf 7231862342004387381256) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506491) (lf 1044936275599491104) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 8781541988576371720240) (lf 11074084997)) (node (lf 7046750217) (lf 8043591158634331406380) (lf 7046750217) (lf 7046750217)) (node (lf 12027664488512300269574) (lf 8855464095949909688410) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549880548) (lf 882782497342226444) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1302663) (lf 864790093561856052) (lf 1302663) (lf 1302663)) (node (lf 1450159) (lf 864790089333997620) (lf 1450159) (lf 1450159)) (node (lf 16040714443) (lf 134702522892320) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 6494019607249497178132) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 1080969471201902603) (lf 10671546515) (lf 10671546515)) (node (lf 31339772698647) (lf 8634103147273783115830) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176150) (lf 5534689829625983565832) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162395) (lf 6272631660065350516762) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 8633850931400998748188) (lf 6375596059) (lf 6375596059)) (node (lf 1581239) (lf 8855419045659984740416) (lf 1581239) (lf 1581239)) (node (lf 14899970264) (lf 6494019600652427411464) (lf 14899970264) (lf 14899970264)) (node (lf 3195211) (lf 7453232293481722200100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 810733704162213916) (lf 8781695115361749106744) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286921) (lf 1103475376321282056) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 1116991672695062580) (lf 270353) (lf 270353)) (node (lf 91882494649641645491191824) (lf 9150503893848021368884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839151171) (lf 1103478676869480486) (lf 5839151171) (lf 5839151171)) (node (lf 136905573990584) (lf 8560181044298291658772) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14564139157) (lf 131950724382792) (lf 14564139157) (lf 14564139157)) (node (lf 4362543159) (lf 981886979388538938) (lf 4362543159) (lf 4362543159)) (node (lf 16711885013) (lf 6124994647185017716744) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7305739400187512029210) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 819740898920677404) (lf 2885984291) (lf 2885984291)) (node (lf 12953559217) (lf 1026937269984591944) (lf 12953559217) (lf 12953559217)) (node (lf 15772442819) (lf 8781478916191355863048) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 7305739405685070168100) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560118003799113007142) (lf 1138821)) (node (lf 99517413499043) (lf 9150449837458353291292) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734143692867) (lf 9150539935839179931724) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638225095) (lf 6789068428839538032652) (lf 15638225095) (lf 15638225095))) (node (node (lf 81000834017453136398098442) (lf 1116978477548142599) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510458404) (lf 7896161321232462676012) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 1103500665357533196) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8781623033578455236620) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 864793387331960843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 7527136373262611120182) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785989) (lf 1103503966845255736) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 8781415873493153955862) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 1117010363385823243) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 918839882200711232) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 747672307484590088) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 1071947978161569824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3285391) (lf 8781623050071129653290) (lf 872488965)) (node (lf 12282290339) (lf 8855419025868775440412) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 6125012663782550487052) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385055) (lf 1026915282369413164) (lf 385055) (lf 385055)) (node (lf 846773498580123788) (lf 7896026217641687826484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 647243) (lf 1103473178237517846) (lf 647243) (lf 647243)) (node (lf 974899) (lf 828743699054985236) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 918839882200645643) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447603) (lf 8633995060882726027318) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 630578716770140168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 7969885235038023893014) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 1117021358502264839) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 8043735284817523802176) (lf 12953559221) (lf 12953559221)) (node (lf 14967070935) (lf 8560027915313891016712) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 1044942872669356064) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 3825508361) (lf 819749695013699628) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 9150666044325327929434) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 6125057699778824273932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695903) (lf 918833285130780683) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 8043645206227906461748) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 1103473179177041956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 7305703368091958116372) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 1116998270033264704) (lf 14429905047) (lf 14429905047)) (node (lf 12416639143) (lf 9150639002936354357302) (lf 12416639143) (lf 12416639143)) (node (lf 66526426882133) (lf 6124985639985762959368) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 7305649328194964455450) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 6862999529118679597084) (lf 14966579355) (lf 14966579355)) (node (lf 12550856863) (lf 9150611986836148224064) (lf 12550856863) (lf 12550856863)) (node (lf 1859683) (lf 6789194527430081380360) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 6494019616045590200356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9731907717) (lf 837755301926486044) (lf 8560181070686570725444) (lf 9731907717)) (node (lf 102815948431523) (lf 8633941012189639344172) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648379043718479918) (lf 7969786150348663422988) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 11879456905) (lf 864791193073483830) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 9150539922645040398388) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1103509463195516966) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 792716001010778134) (lf 1810621) (lf 1810621))) (node (node (lf 118759605059732) (lf 981896878281670732) (lf 118759605059732) (lf 118759605059732)) (node (lf 66524816023605) (lf 1116994970222919738) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 7231799291609604079624) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 7305793443383040573466) (lf 3424553) (lf 3424553))) (node (node (lf 12013838499) (lf 8633895967397272535068) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 981902372551442504) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 8191237149027105013768) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424599) (lf 8781478931584518651940) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4536084806b229947760e791dca30f01d48c351238772448a87bc09121ed43e604890f8a1cf024487344958126125205bc08d016d02ce04680b28c2b1b6430a434f8dba0d3a1a8c6dd06a1090e03a8242892f024c24b449b8126126a148c09105210a26048828885170244145428d81220a32851c09121450a3e048828e8de71b5c379452b8db614aa0b2c07302c902c604680b0815f023405740b5811a02d2309c6d90c25186e36c861a8c2f1b6430b46198db21862297c6db0a5d14a636d85288a5b1b6c296434d8dba0d321a9c6dd06a50d2e36e834a8deb1b5c37a509b811e426a0d1c08f0345068604781a0834f023c0d3445980ee116286cc6dd21b1434e20790d2a3c3015c85e51df85721c028eec087020e06b40c651db8bee00ea8ecc2a523af1e8c3cac8450f29070e1e082ba8383070c37f81c08f13014c07d90ba8e73184422240c5818a130c39c88610ed61f8c0f782f309d11d6e043819104f21e243ad47db8f761f6a8a7c72d0eaf21843ab471181ea022c388914e829b04140a651d5806e11228e9c70b03dd47460fd8230a14b0244852517189b218e2062c0f90986031239fc73f0189453e25f9170946306bc518474fa2d6027239ec069018a01a439e88510e9e453a8e7c6a709cd473607180fd0395472e3e387228e3b01a4045871d236547263ac87c8a31b46340f751c7880a46aa3ebc8630fad471604882d301c512660498498a3870c0c07151c180d247028abc0c522ae053a3e5c0c50e721cf443088510e461f2c8e0c07d001211428dfc5730bb91276049849ca16f42dc27551bd80ea0b5407151bb88de13928d7c069235d46e6067830ea36f00fc04e51b3897e01a420291b2a36b01a48d9c46508a546c63f184e6a35f002403e47438e8603128d6c069029d46ae32d8486a3531c9c3f351a78e720312424c86510921b1a89ec0c5227a07ba8d2c293060d452600d80c522921c4a3c5c81f0f15452e048914a8f8721443e151a3846607f415f47d18f761f428d0c3f90d5e0c3a8cfd12922fd45ae8b580c4a33b0174158919b83fa08b239dc73b018942d606290b509c9466606284eb216b42d439c519781fa0c1a8cac1fb22a5464e0fd822ca32301a4073809900fa463e3938730a27301d489c4275811209d23d8c8650f6146368ac876e8f1320fc3c4518b8fda1eec39b518981fa0ad4183516d811a03f415a916ca30f0b5412151858f461e0642287808e3f1c7c3fb513985aa44e28b7c317042a45ba407c865101d215e42c88568e831d0406247f190ca1fc28c1c317066d460618b83a2a2ff0c5c19a517d831245e28bdc347045945e618b916e8f0721843c1517783f208f23bbc8510eed45d63b7872790a21c9a8b9c06b018a455c0aa517181f203128b7c335223e0e8a3d7c8670f5d1cbe431872ea27f1b1c89f8824a2db0174057478590c61e128b5c73910c21cb238ec7d1018a1c743a151698e7a03128b3c0c508a61cf48b2c8510f95458e202853b08ad45860358718a2bf015c85d5155a2aa03128aec1090e31456e035814c8e331c64062515990a21d3a8abc74f10a21cf238cc7190e7d45563a0879b85ee1c6e38d879a8e9721843a5515385c2454603a835f04851d4641f875a8e331c643a8814ca29f090c1aa814ca29b07540a6475990c61d628a5c1fd05211f1e43087c6a293218c39d5147818a44f689e876a834b023c0d25145818a1c4639c871122871dac0f447798ea220fc3bc51418eda1d1e4318746a27f219c4234235812208d2868c09321a11dee38d877a90672194419423585ba0a32117c22f004608d20d4c08f022a06a289ec8610e7144ee03a82e1227307ec12151378b6a176289ac025226700e41165131811e06a288fd11f0f5d081e10282070da944be1e190fc8e3f1c7c42e512d82be0db2895c0a5097544a642a879f90ca1e7a893c6dd063a0d32892d0d500751ea643387a8a2471b5c18f83970699448636d84fb0ade16c409d852aa23f219c3ce511d89e61452425c84b0d8d446e3b187f390b21fca406c80d10ce1d7a88cc11b0da91c86390880d0b05445e2be85dca22b1614889c3a32223205441187b6a21f144c2c1910d8fde442e433880ca2131b5c32a86f2a20f16b40e351058b0a440e363881110b2212a3fdc8670ff51e8642c87a0a2030c1417e80e2a1ff13d42c250fd8b6602940e350fb87861c0287cc2dd051143de16d828aa1eb16bc21c84b2a1e7169424884b2a1e31574877c4f10a2543b60108037088543ae1da90e9812207f416e828aa1cf07f41578288a163103c85850e58126134c207849ca1c70eec1da50e187821c0286fc7cd21bb20fc3a850db8c3e1b5286cc3b9063e0d2a86bc0d501b600ea86ac1ff04021b52869c07709a61162868c4d50939433e55983bb1739433635886b905b2432e26e80e2a193044c28650c78b5612da862c6cf0aad430e25f84e8a18300dc205840d028a0d0c36a481990c2206285fc5ab09751be636b86f88def1b5c37b50bd80e203fc04050bb80e2020285cc4e5216f1f1c85ac8610fc542ce098821f007542c604984d3092942be1158223007542b62d990ab87921c02854c3c3214f16cc38050a585be0a32851c2030511428642a882790ca209a84fc5ab0e01427623f8588a13704740d1509989fe140401d509786360e8284ac4f50b05) (ReplayFast.packedGroup 6 0xab4059531d83ba0ec40d0531b85a60aa498cc1fd05114c5698a8de904a6404a98bce8b008e3baa98ac267049a09946e9530780e64c1a989c5e10c114c4625184a11c414c3e3858c66a61b1c2c62f530b8e0e2f5a984d1cb08a14c1e03b8558a50b00fc251809a9d371604240478d897e3a6a2b6c83f0f1909e62b684428033132c32d82cf01da128c04d872d0f061ef42418485001a0064942818b04f147ae02791eaa60b024416e80e2a60719bc872530182360ebc97fc5cf22614bf608281091c254bee08d9130a2af01ac8ab52f980ca00ea97bc5f30da94bd617f83c1014e0afa979c2c703ee0a5413b52f183b604540b252ef863a0f1c1a652ed83ba0ec416e83eaa5d70ec487c431181fa02ca184c311019a0c22974c5b3015a072a973c5a90bb94b9609c834ca5c705041c9834ca5c316a438052df8b5214a296ec5030b314b6e08781a0a5b313f429450e785be439a96bc3990ded112e301882910691106220802508954b5602f84ad25a7102422152d18f4e0cd2967c6d10c314b362d184fd0a554b2e18f83b4a5931fc441386030d82144a963c4fd0a594b161138350a5870e4c1a952c18d9e185430980650816110a95fc4fb0a554af61df8700a5770c741a752b98f761e3a95bc4390c314ad688f9182a5670a0c87152b18fe61eca957c5eb0cd94ab62d3819d0b314aae2f7803aa55320443f98514a54f17bc2f6803aa3870bec8e152a587761c02348c69101c54a8e2bc85d4a54304ec29542f385e60a8a94fc125036d4a763cc82a4a537170c2ec52998ad6175294bc7af0ebd4a56141866ea52705dc0e2529186021ad2947c317074d4a360fe828aa517022c04492898bc2198a943c4f30b114a1604584cb10454a0e010822ca25f16cc89783c301c602340e352818dfe12ca93fc40708b1482e0f3920b013149f602f80b0a4f7126424e8409217d0d1e1a38061046549e639787c8a4ef011c03580e924e6053493ac74b0e5949ce0d98098a4e31b7436c8232a4df17c4336526d81d61294025809ca4d716b40e55269808a117c933c4532397472c03e52658b4216ac0d180210161498e02980b0a4c3076c08a81a0a4bf046c18f81a0a4bb03fc92dc0592175496628185a10b7e165a92bc1650a92061292ac22f078e08bc11883210699494e203855323f54946076804b094e0272927c1a1034a04742cb51db8bf2476a844c4c309824222926c6290da9492e2d88700a4930adc38052478826104436a52458b5612ca921c81d0b7949062068442a47f20dc4088582a47b1a3c382523b85ae0c1a91cc4f30b0548de1988128a0df0c741a5404d820e0132832c4c5098241bc31190649d37131474d52358986208a919c07303c2038a918c3fb0e0148be01f846f094e01f4916d18f013548ae39587ed09d548a634c8704a2871d2c8a15227803e42ea912c5eb0c25488e0f082d707f20d841f552218d0a19c290fc055217548760f283eaa4370f24160521987a2038a90bc1e5219548562f88672a427100422846878d0e038a908c10d02c9483e0328442a41b07a404d920b8e5e1db2026c04d066604a2904c40d088d481e1b386d4a1970b9486552058bd619ca901c099025248063a48730a3ff06bc0f451fd880e151c8fdc4d908b147e618b83a0a3ef129c04d4779829e1de411e401b829e437400d51f5a2c61ca28f9c355073547c62038442a3df435411851ed8dae1c023a2c74b0e89055629d8154a363208c8d846c78f721b1a8f5c511025547a62ad85dca3cf127c27351c7a38e0faa8f2c5af0e01478e38b879ca38f0b9438251bb8802114a8dbc22d040219ca8dac7e309c946b641187e309d146ae3088446831b04240e787310e5a1ccc8ac87570ee2456c0c681e706aa0e741f683eaa34f1dc40f751918c2245ee2038446a2ef026439991638ee207a2206c40d08161b52860c3eb05ca42ce2e3870490d313cc21185128e7b01d439e40c581f203123a7c0850e9d219e03190c08e3b131c38e4865827a42ca431c0f32375218626184ea90b3022c8d548518116471a427c06f22ed21362649162909702148c8414d83a20532040c077010121160e891ac908713048da4841810a46da41ec06122f501f6034807c831b021c0c6409d810a027213bc08904ed063e043818e8323021c0c8445380de114a04cc0850131120e045848288a301bc228445780de115a22ac06f08a908f6036823c82ab01ac0aa414f80d6053a0a8c06b02a1054e03581528903022c24044858116121204dc0850135027e042809e84f3022413c44878116121a41bc85910951ffe42c87fe8f5721643d5477f90b21dfa414c85910511f7643287dc8f2321943c8476190ca1d8238ac8510e29201e42888068e9321443a4482390c2469a387c8610e1d1f56430883c8f7b21843ea47b98f7a1ee23d3c7bd0f4d1e663de87988ed31ef43b4481590462052400c82310011fde41187f68fc3208c3f0476790461d9a418c845106d1f7e42287de90572114415471790ce1c5a3ddc86710611c363dd870c907f1eec42148218f762082405c7bb10151fb63dd87ec8f8b1eec3e2481f903e210240ec83f1039202641f88088ee320fc3b8471390c61c4a3e0c8630f811c36434870c8d8f213c3634847909a1b1a38bc8470d8d006e38b801a8e2b1c5400d47138e26006a387c70f0035)) (q (ReplayFast.packedGroup 6 0x3fe434f886b0106075434589a71ffd26064568093011a007c0488031201639ac80c82991fa208c430884b5202a1284492497f8fde1fec2a048738b3e21f499b88731196229445d80930122262404b897f04e648544e2497f811a02440478e41121f062499c89b0920f23ec09288a491c30efc1a548d1842e182a44ec4a3094238d244ac031048522262cf887c8aef15dc37b487d8afa1bda439c873266e222443e88952672243a44ac189011a0244047870712364cfc48a82731c82025c45d89069113167c4398895266e22742d48888913b4d3c36d85a9266e1c041df889d0e0e023404788e112fe3aac4c080971ef223447224981a67e26024bfc093011a007c048808f135623d44de818906ea46dc72282991eb523863838091011e23844d588f503120dd47b648e19d5623841ba933f11dd23860468091011e3db4738809712fd2276048808f04e63df444e83751eda3aac4bf489d9d56238244ac873266e3ab444a859f26664d74755870701260234048808f113a26144d580970312390413992151379227699f8e2f113a4d0c1398f7c9c5f0244047897f06f626041398f6c913b034c0468031011e025c1218e2e9133024c0489205011a00cc00f9340912b167c444c707113a3aac9ae8889112a45bc99f8898a2df024c048827326b53ab62cf8873266e024c04885a10b563ab4139916f112a22249adc47f06f640d28b7c2730122023c7be897f06f63db27bec08d0122025c1bd8e709d5b21cc99b85ab0b423ab2717ce451c5e0d5c71f4ead81260234019801f0122023c3838ead113a26f44ca89ab130a48140c48097089226dc2148e469d5b3ab47bcd33f26853ab62cf933f13020dec7564f5788523afe4238eaf8fee144a45cc5b3096d21ce455859f11720dec43948b78f7206241d14873a66e21cc45d88b6917b3afc75781af1c3d22de45b8ead03124ce445e4ead81260234019801f011e39147bc84a508863dd245dc5ab1d5522e62cf808d011e4d3c45e85a9117222ac1bd80930122023c0c48f6d1ef21c1c462868b1efa196c33888c0917321cc1e1813b0391167e1cc916f0b3e3d5c9b488ab01a600c412183f9266e21cc75683f5117622e49a5c6db0e0122ee18d86e10126024475588b726964d6c0c488bb26d61fbc8858717213a177c33988c09177156c2af933b11754d6e9ae88bca697024c04784ef09e6167445e5341888e12e2756c6e11d5a16a445c4ead90e6007c018808f0a1e4d6c9b6855f11760e4c9a0822d114e0624092934b1d5a0914753536d86de4dac3fb885d0dde193c45a536b8726229c092851509e213cc9a088baa6d30fe41e09367811a024415f53658c0a4d4e41587a29eaf167c1cc916f115a24cc494c3c1011a024418082be91ab0c5419b459f8b3e4cdc43f8f5726b624a41fa88d4a67316849ae48d5a6720a4c00f80310e0216ac4928097072608b446a8215011a023c71e8e17035a393299cc01f00621b7436c927111aa3af40928caa9eaf1b6c2d483f50e01390e2d4856b257d269e26588e78cfe207c3a048779d7206bc70b459fa66e167c0188293003e4d4443b80d30062090c063801f01223f341fc88e71fbd21de06980310486024410a8877134e370c12d83f92011269e04883f9267121de0b98393134e21da473c24f217636c22cfc3f904e6239c1cc916f00620a4c049801f0122167c7218f570462481438389bd0ca2269634586b28b3f4cdc139829301260244047935326ca48143388673267e1c0c367859f134a16ac4bf53658b424d0a99cc249048a375a730c08d012239bc0d88ed692ff22240c4897e934b4d9473089a49c8702340478299052a390a473c3f511cd3af610a821711d53aae049808d096d239e99b88e69ca3085c653c5e10c09269e0488eab134e06bc0d88ebc934f3aac04680911c3606b472848e78126007c0488031011e1c0436586dd0d924ce4938859d0ce64da465388e726ce269a9b4c01f006249c436e809110ee22649b3c21504e63382653c08d011e06246458ca70366331a730c08d26ca22544d5809705e2085c7305365a6ca1c1c44e5365811a02440478189012e3d5c72182951c814d8e38389b6a6874d0c44c53618c8218129afc47f0b054d3e049808f0b464d3a8b7c93922de4cdc45281891362168449c916f266e22940c489b126bb024c04785c30b354d6e017801f072605129acc5e104e611fc33153578a2a4d5619b8f598f4e1fe27abc08d0122023c71e8f57052e3d629a7c4fd0b3945be9a7836f072645bc47d5353803e00c49a8c39304594d3e46583c106de0234048839311f645e410782c0a69b0efc99e83528c3b187436a534b811a023c7a48ea9036638fa9a4c3c1011a007c048803121c24d1e93882c0a68b09cc1d3865f1ee320c43da4f4b84e606247b84eab811a02440478e411e9606cc75553438312269a998c57326614d06049925911794cfe0498091244123461bd838111a14cf68f083fca57b1b7495e533b8b8e175a99cc02f003e1b7436d8144a31f00fc03e918f10814cde1e19335811a023c8835333805e03440b2857301a200bc0b293318b8e176a997c6ff07f94cb634286b492671c1c4994e5b8362396a995c5750ded4ca602f80b2a64f082410586d4a64b02241638740a64704248ab5321811613244114f659ed212947b2531f81fa) (q (ReplayFast.packedGroup 6 0x6ec2928d6308ca3b9a0ddc33f1fee4f9c03884651ac601c40398d7d0a76076426691a10e0206ec6c98109029e1d542dec8210b793fde03880771fee37b29f4c6bd0ddd4f9e9f2802d003a148c9ec471f8e3e144a6afc1091abd4f9619f93e38b6a176a9f0c07300e2060a9eec46f1a490cfe9ee8465067d4f6e10d833d10df4d4c305433f867e21bc9ee847700ee11bc9ed907aa7bf0b9c127900ea7bb21bc19f807700e24f74703846b27b637e29eec07108c2116c6fe93db8bba00b400e852727b316ac22153d79b2e4f561dd81a0a7a707440f753d180ea01c416482c71b854686016801d1be71b6c36c844690df4f4419f807110de05dc6f94da381b20324187486f867e4f448d0846301b2032403a80710ba605dc2bc8dc718f6368c380886f059a0b246ec8ddf05560fdc183486f88b601c46f5802d003a110c24f886f00ea371c6fa91ab1b6a03dc0398d7d03a2130406c80c900ce208c3b587e303de13a41f6869f048a0c3c6ef51a1a7a2468419f53d1867e01dc0bb857927423fde03b807508ca11e4834901723563fda9d7c4651f71468603b807102ee37b219fc33f00ee01c46b384791dee11dc77a8d6500ea3b542bc8ecda35635be1248ecc9ad701dc0388d6708ee3bd46b58d64867f119419f4d6b805a00746b0c5790885357e0d793be867f0cfc03980710ae605f26aec07100ea357c06c80c905a20b246b791a11ac11836377871710a50cfe0388d6b00e231ac039817d0ba635942bc93af0e0246ac6ae802d003a111c306857d1ac600a419f85c30a194f3e38f86ee867f01c403a8d5f18d6036406486510daa0cfc1c6830f048a35829e6c7cd22ca43748b4800f029d4f2e2f486149bd337a46e950a78dba429a9e4c657278f17a430c53c58f3e0cf29e1c5af257d4f060e88f48a35700b400e91aaa6d3004c22b41bb81ae00a400e81bb26d20ee40a253bf810a00fc04d87310e5a4564411823b22b548060d992009c9339247a881b11cb139260d981ad1c914ef625681c0a7771b1435f853ea7731014240532383aa4c8a19fc33f005200ac19783b707354ede10c917e9ab34ed46ad8d39035e35629dad3b51a7e06c46c553b5836606b469e53b38436182a900c09b240204aa437c071010a022c4378d49095a37ba9d8d3a11bd94ebe03b80711ada118c6b34d8780ee01cc0388d8708c636026d5c07700e236ac2318da6a75b011403e842f0f821c929d5c3c127530c041fe53a78d2618e29d2c7030d694e8e4b3812511094e86232846f20b9359603b8d6508ca11bc7764d6580ee01c46b3845b1ac94e7e3f684e4871f0e3c37a539d86de1bda934c40124d1403e03b807500e2372c7ea825b201d4e6e8f183349bd309146f452e987924ba29ccc5b10b66110a853c3c7214d4e5e1548306a72b3d648c15393849e09247f35391844e4b3c1a5538f80ea01cc18e836ca71b17a431a4ff780ee01c46f682491fed4d1e37e9346a717008c12151c18e521f3423291c0a6fb19a43358630841b1b3c369820ca29f03b40eb81b10b0247dc8a7937ca713169c0e553878802117422853858be219d29c1c4ad2703102424a537f8196173c0b2537d820e06c40c7537b8b2244c297fc3d325fd4de61038242a6ef02bc0599375877a429a9b9c58103214dc6282936f882e1b529b6c0c9018e1024031803aa6d7164c858536983764b6a9aecb4d0da94d6e1e49107838e49ac0879130969b135c3338417092d29962b5933a92ab20c4409491ba4f6431a45bc7bb0f391af636f86e10d7e1af435d87070e1222dc41d87b9169a171c48d895507ae0f4c5a98b190b424b740c383a292ab171c5eb8b2b0b424b741f0818707462db248dd0b305ca246c4aa895916561a7434983e907c2038c5f08b6d07420e8c139818703122a048838a1c923742cc17283d707b60f4c48d891716321a7434983a10746038c5ae8273030e06245328a01220f0f240519106916f22dc5a6cb4d07ae2f3a45bd0b30b8e4d749b483d7116e46dc50048b787ae0f4c58c935b116e205a9b4d35d21660b9433b895512b22cac34e869307d20f840718be116da197432f847f08fa09cc5dc8a810b56029c25b535da16619dc9b483d717ae1a4c92c935d17c14da6859867716a61a4c92c8b5d26bb11f432e535b85ca19dc1eb83db07a6246c48b8b190d3a1a4c071818916ba4d1432f909d14ca09c497a8b408bfb1e743d3871710be17f4377534380e601c40be51058636062488241b58b0a20340da5341876e1c0299cc68b0e094cce27f8444a5df1b0c19c52d3884e4b462f08602a3ab1af435f9356a36f16b42ec516f87124bba873c4250c86180a7bec42725913de62f5920521ce19b27adc49109713ab63f0882c9d571854309806525a5398e2f5827d0cdd112e2f0844b0cb938d6191813506a138be1e480ad057d26f601091d49357085c17782a6931315e4966498580be02da499c09301224852492d00b2032196c81048fd8c9a25f2456c5e11113181443fd2d1105d21ce090833890d7023404882270581167e4398889127224cc4398889127223f41bd886b0b3e22b40469337117621fc49280971d16193c4914981a06e3a2c14b904490d7167c4398889127222b447e933301a6031c046801f0062090c1bd8981047642ec328892d0462085c6da8e6301ce3c340478f5b0126) (ReplayFast.packedGroup 6 0x36c6ad8da507da3bdc6b28f91059203d40e880c501ae03240338029003a116c7b381e9035606b40578d950526068498e839d1bb607e47bfc2750f164c927b3c1d1020a01c4033876f1c0645640448087029a376c6ca835525d93bde06d8f771f2201c41fd8d5b0592369407a81d1018a04140338085036607a4701c76f0ed64564411844f889e053a1fdcf77111e358c06d80c500e236946b681d10de20fec7018f7f1b464f2414983ed056a359402381b31dcf03a490543fb80e21bf437f83fb1dee3b9c7b38d649c07036c0388f771ada1abc70184cf1f221a7c6d281d1003a3e6c63e80f70e023e8c04480851bb6352c2d5931e9f470b4403388e69f37116c06d4e0388b6380a7c8c07500e2116c6e44f7f81b203241854f7788ca036a7b3c293078a3fda38fc4f30e3d3c563288da29de7143436a4e4b836606b4725488f818a04849a1488b893e110a291c02d003a12c429147fd83b21e1e29d814e8e734b342214473803a00ac8d586110466143c198812c883b0a6c04c42b988de11e483f40db81b6031403b82b91f6611cc7d4841d0e72032400e80b100ee336c2d6833e8e7301dc66d833f09621ce220ec07700ea3e6c0208e5901ce10743c3873101320a4c3fe82491f21200628784428ffb0364064801d005620023c3c41d00ee01cc780810500ea3e6c0208749049204ac12b8f910a1e3f1c8d5873988de3ee220ec0771cb201cc7808105008206ac724802901ae06841ce80d9019201dc1fc931d1f46469403a80771f3607e416680e7010a019c016801d04ea1e1c3c587150e6a092442082571f22127c20e8fc70e723ee2239c0db057201d403b824f1f350ae606d807700ea01cc23982b9111607443fe8f149117036c06280ef008201dc03a807308de11e40f4876f0e923fac447824f1e2a408c4459026911f01dc039904920aa3c8c445d1ab020a143c09542b99ac6036c23b846f111611cc15c80c501de010409080d9019201dc033802d003a223c08281d107f207a43b783070e924564974812b02520534287833106aa110c1cd857d20f533462d68700911f01dc039802d003a331479a93990e01222e23980c5024201cc038817d0ab6036c23784790af215cc2be888b111e228427886df0e3e1bba400d351060d1ff61278f2288e7031406b81ab0052036c2378473034611dc0d982b900ee1ff47468c9b1d2a1c04016801d0b4a148e29184428ffb0ae406d87fd0192007405880d70052068c2d28077095a4f7438047fd8192007405880d70052068c2d284b323421c02239c1ad035601dc0648075003a33447248f671eee3dfc05884b1067e093c7b942b981b6031403b80c9003a1bf437f85d90bba1ff423981ab035a11bc4008e49015e0ae47bb833f1fd511ce06d80c50dfe17742ec85b508e60484039807102f60f0c1e480d901923bca400c077005a00746be900f0b263a348638d608ffb1bfc2ec85b50bba036c062812101ae00b4014801d012a06cc23983bd038244c42c990c708de35840d980ef00ee01d4039806720463cd483c810503a2128c25f93be88e7156c06d85790ae615f4445888f114213c436f853f0ffa20043f8885d0dde11cc87843ab81b2035c1d583ea9ac703140908d629de70c1c7798feaa01f035c0648029003a06f49ea80ae9fef47cc93b4ef781b2032477b4feba7be01dc80782491fd53bde15b83069de70074015834504593b9e06c80c924620c1a76ac1b301d2026a702c5b1257d036e038807701b6381c2358df90bba365e016801d07eb16a49ec40db80e201dc06280db01ae03240168029003a15e41fa85d30b4216ac2d68e090346110c24a80b11b2e37e47028d4d1b4f013c8a743f5818a01c403b8ded1b4e03dc1fa8c7f0e010fd6038807700e636040e880d901ae019c76a81e90ede1db48ac8759029a0d541fa83eb073a0eac8ee8d969dab01dc03881b31a9a035c064807700e200a400e81ab035a4f5c0574ecd83664832700c04701d248026f5c6cf0a59369603b80711adf369422d8da69adb01dc0388d6d1bf211b47054d6d88c635ae22d8e009acb116c6a54d5b88b63782062cd5b018a01dc0388d651bda35a622d8dea9acb4f9406281771ac9359e039807108b635fa6adc46f1ab5357614d809c9ab7119406293e500ee41740bb8eec9aaf17a430941bb8b7220843aa40c5a7ca00b400e8d6103764f940bb80c48b7b01d403880f71b3d138e92187cc867f0364064923124920c1a062c33f018a13340dd807300e211942318d571ada14ec0388d671aba01cc6ab81d9093e019c27191ad01ee356a271c4e30b79359e042808b1a7212b46b445bd80e235740398d5703b2019c2de8742818b06ec9f2833f1dce01dc0388d6708f23bdc7fb86f100e63a8c0ec84c301e601d476a8067005a00740628ef30e861fb46b58445093e13a434f86569ad718446b740c580ee01c46b384791dee3b0c6b5807700e2359c03a8ed50b6a127c2d280c51c4612b42cb84fd1d99031603b80731d4601c46b38ff703b2130c0798067010a00fc3a1873f0e9e1fb43b880c509d207bc76f869f07da368a7fbc07500ee3b5416482d11dbe3be41fc86af1b453bce06d8077010a022c71193831de53b9e0dd817727c9364e13990969afb035c0149131077a068a6afc0ef1abd358e039807102f506ee9f2807700e2)))) (q (q (ReplayFast.packedGroup 6 0x4f660128232a7af3d6428953d586fe0dd45934be18e122f829e8c50500754efe8e186b4a76b17a431c5399a23e47e29c9c7f710594e46148803909394dee0ed811503454dde1078618a6e721543cf87f1066e4d863628514a6b7106c30c53518ca6368a6abc6531aad4c961be837316554bfe28386d4a5d713cc943910d0a2546c607c91b0901b203494f52e589ae1ad2766cecd0305036601580d905214b8e17f82c2a5bb4a3c88f917ea59b109c878529d88b218e2939c37111a949961ba88d4a4c710f492bc2290c3149265258125188d17562be85d4a48710f425d523186ea2ca2917c20305b60a42906c0cd01960a4401a81a0a417043c0a252018db21c028fbc5ad26b545de0749176a3e7078c92b412d809e04b24eac0f313a9036e07a80daa38303cc8e051dd83ca4c0238ec0f30e39361e0468d869abb01246ae51ab84a64e4a8cec1d726e53d6e2d28f5aa327133c22a516f81da47da8a7c5ad24c945260239272a1ef03b4917486181ee218242cc4cb10b121462638850909f0b3c427484d80de2132425c03f10953ece2d38fb29afb01946be4d5b897e356a865c1df1b49428e1e392e4883b03f420e4ed5808e3b5244cc5ab113141e61cc8576a0ab0efc971414d80d60532813c0ff0101210607388409b2b077c6ca486b878a21aa807c13922dd3fde1cc932a9fd70b6c8514fc79f4624aa7d9c19d0b353e8e0438089251d3e6e10d82a48c2f194c37a86f30c6618c4170835f09b2151c93f86171f2307ec1214f77a516086c94e883a8d4b08649b04661811602243528660825b14440964f67806a008411947cb8f96000c00993089ea71b4431a4f158bd6185277bc05723253b3690881849cb7173c96e4e4b80c20512701d06d20ee196c81b4de588524c4a6edce4b1cb63d4a6d5c5a90a5536a623282b89b4717a43184da181fe0c3a6cec3b5055243aa513caef17ee04945134d978c9a192c60a4d95823a4dea6c3c07101f6432a4eac47709d5274e07d926293a327444ea842913a535f615486111af707f41184d6783be4b6a6b2c0ed098a1d3a6b1c6d5081a35862fa803a9ab7100c25084809aa702fc05d81af053201249054d51840643da2cac11d0b2a44c24f6c1dd07620b741b0811502ca0fac0b891310a064bfc2aa49cba2864532028c05108da1804217488f878a4e4238cc5f7091e19b2356c6ad139608644ea46ad842a085c4f645bd8b5a42aa291c09300e60da410386d5082e00ea227c28305751076156805f015d0fee043810903aa4522033c067111d0eae2d981ca81b706cc20e406780ce3ddc6b180db0756361c6cb91a100e601c4016801d0af2111c8d58d7507f635ec9188f1487f701c40398075048a35da1d5c4651acd0cfe2d7852c81af171c99c40c589e6144a033c3fb1b2e223c06b83fb00ce02542bc802d003a12dc221406781b603146b1888f1eee0fec06b84c1234201d4038844f0b7a37346a1808b0a46019c19f8dc480cf01c403a8d9f03a204140148067029e455c8ac93d10ede07a40d581ad263a363a033c52300e201d46cf853b1ba2019c16587031ba9019e0e891a1020a01d403880671c061c640f781e906aa0fb40d68d8f07561c02227cd63111e3ddc1fd80d7234201c4016801d0af2365c22184b7089e36ac8d5833f1b3a09146d0444f87f600b400e888f0af2110c24f80db1eee035c6cb84b7234201c42278d510d5a022c0438d99201e1c02356c0f703a2130403386ad2359354606280db1ac63ddc1fd80d701ee074426091a1020a019c6a8808b1c06474c8d64d5180e20cfc6f2444f818a223c1fd80d70ae615f4016801d0af2110c2238d972342019c227875504760532227c0db01ee127c25b84c11ac600b4014802b0fda13a438385e90e161c042ec895b1ab6170c1c68393065e3bca06bc3fb111e00b400e8d6107f646847bb8d63093e12ac256844f246235446a980c5008e0fec8d08f77111e358c07680d71b56074476640d7808e48c406c80d7019201c401486f10e020c1c14983c9078a0eec04e839b03421cc41aa915924ee35926a9cf7701b601d403880671a7e350c260846301ee07446a98da30d3e1abc8d682d11aa9354691880d9019201c404480851a8a1c041558306889f0fec256888f1eee036c03a8071089e02146a18d4708c6354c2bc91ab048a3502227c3fb095a12ac24f8f7701b6031409080d700e200a46a88da11a7e13046d580f9089e07640ea8da91b16164c6be84738396068a227c04700e201d46cf82c9020a019c227874f0e8e0a6c2398d9c9aa30fec256849f1eee031408280db01ae01d40388067005207446ca8d431a8e130407b82c910da380c29d81e91aa206ac9da8da58b26068a6cac1d1018a35b602380e91d9935968a68d8a9ab71bf4064801d07764dda436c1d101ea455a1fdc86d0d3e0fea3b9c6850e09113e3a6844f0e750fee06d8f771f2201c41fd8d5b0592369407a81d1018a041406480670052007422d84c10ee60fb47b381e9035606b46ca931d1bb602240d991ad1aca127c0584773859203d40e8807100ce00ac0f787731c061c6c044808705ee376c6ca829325d521b606d8f771f2201c41fd8d5b0592223c6b18da501ea35b437881d1018a04140338ef71aca3e6c22d81ef1c0602244368ddb072646749e44f9b81b613040388f7707f6) (ReplayFast.packedGroup 6 0x512ca649528aa571b749ba8bc3175e2c8437090a32a562154a96c6450ddd54ae2f0882721ce2e82540c7090e0e2a02a6bc6452146535c377552989e613c45e455278e0e1c245e25519885254620cac1950d9a54962d683bd0e01548e36995218b864ab2a8fd18b09d154762b885dc832b53240ca551b9566086c58954e1a9c20312a8bc47918e5543657394eb8e162c4aa64c5c7236d4f9e213863f28954f5e2be92d6832b0f4c1de819529de545ca8593e729920f84a758ab117c630bc5af842927ae505aa75c5e128622eec54e8c2323c62d0aa64cc39154a31145e385e123c60f845a453e7832a53bca8b950b28060ef4a7593e70dba53240c3951b08525432a8dd1b70b6a161440887f3018a54662138bf0a7cf2bdca1893e6a9d7545ca859403077a2a946228bc7183e2bfc36e94c9030e42744098795027253ac9355517a806317461e8aab1896309c2f084f10852144c3fa882b042e1822a86c5130fde442ca8785849383109c4e054ef8b5a445aa6ec63b28bb15f437949c18c8e2342463c4292a190656a0183bd291e544ca2e950b26ea1b74a6e94ef2a2e06541f083e312362704463891d133a17848f1491ba36e172c07180a51235478e37191e3282d545e1de94590056545aa77d45d2a164dd436e94dd178e2f8c5e885e107c22cb437183151d7e109c5d654dd8b5a2bfc47b8ae714b6545c0c391b70b6a161440888130fe61e54062841b29d612eaa2ec49f2806317461e8c4b0bc213c4a7786dd16120f845aa94dd28b9545e1de83b521fa0f9498295158b9646da49dc93b06de019aa89c3bd23db16b48f6551182ee1772a87c5b5236d54362138be8aa1713cc27a8c38aa13019c49d54038b5a170ca01495592aa4272a71d4e30669541e88083fcaa0b1314167873e90ff21fc30255038d9e13fca3855018daa35862f98d60a9db1b84a7654ff886614b2a7ec039046153ee3f68774a9f30df45ec54f78b6a11f42c154f5a31613926f2c4291bca4e4c06254f38d161ac2a78c6570c6953be9ba8c26a7db4fb4a6a4f7f858e3dfa851c36f214553b618a83750e2e3afc2fe8853066a1804377539b862a0dd49cd54d790aa209c3f88ca729ae1452a75c0951355532e7ac8516a627532c98954afa95e1e72423c6e3062a211aa74c429084e2fba2a0c4f50a81539e3fb80c4a9cb15ec37954e3a6a64c4a2a0c5410b09222637986f70c760dbc44454e1a7264c4a390c7211049537e39f881d0b71537637191e3862a478a055c0ab0755536e2138ebe8fb31c5426587d90901536631d86f4a9af04841078350a9ab178432f5419a8324d4c6535467843622b22a0d4670a81534e01c850ca9a3145c9c992d0a99f086ca13543188fe10a406292eb0fea061c41894310769533610b8a7aa99351641da80352991532e8858824a99300e42869326a98f10a406294c5a726182aa61c4292895530618f94b6a107108c84184a31d1d4d5e18a84f326ad51de01c9476a97f0b8c9bc54bd82720d4230bc5e90c2d52ee33b85b50e0952e61ca86f4a96f0e4c85154b58a0a1b52a59c47d083612caa58c7470f9152be8858584a8830c5410a9440a95b135424b54ab884643c2a54c6770e09440e881909ca94f217437754a58b6a160aa51c7df0fe95286279909ca93f008c01c8442a93b2e942118bb2a9371b642f486d4a93310d430c549786f60e0c55b52438b6602ac921549585e20a7aa49c373169152461c0947f86e651fa46ec06711b951de01a850d28ed523e047803128b1523624c948b89aa135c38254898dc21b7c55f54878c96193c578548589f61b52196c32b065a00ea0e4c08f011a0722a41c1cb01f605f2a40c0e1019e0c2aa3fc37d165951f6169828aa8f704ac8a081e8a8f30e6c0bd54778db20cac2f786d4a2bb01ac8ae547586260cd2a39c215066951c631a863328df136c22c546d8db24dd2a35d0d5045951a6204849aa8cf1ffc4085465a8ca18f43248c10a8cb31843218c1690ff1afc43f546380b602baa30c37d17c5517e2d492a2a8bb2aac5ec941716a9516e2fa86d4a8b30ed416e828aa8af1b6c2d79340a8ab428437754538bd2194430954518e122f0aa25d44b25a1513e278944d884e4b4ca25ceaf1059512637f85ad03460ed2a23c4f1189544ae2d9912aa88b10a49755443848618e2a20c373066950fe0328446a87b10a4964543b82420cf2a1cc0cf01c20c1aa1bc5ab0bb150d63648630a86714ec714543184e24a229aad3550a3150be09293fd262550b62be9108a857008c8c35429862a478c93952ab8c36185421e92aa92cf019c4b35427862a0cd2a12d3530679508e2ba86f2a8070ef40ce9402a843057c2ab541f8dd61812a0ec3910de9506e32192d2a8330c541b88334a82f0c541b8821b06693ab62548ead0c1150561b786f4a82719dc35a541180ba02daa07c37510fe3792a06c31506ea0cd2a05c4f10a294dbe20a936ea81319446d1540783a2455aa02c0970951500e2cc86cb0e0150062218618a7ff017405853fd905a20bc3d387f727fa0cea918c37f24614ff63628516a7f718ec35853f98bd2194430a53f7885243ba97bc32525ed4fd620784d3092d4fce38488f6901b20349435391819a033c9c853f1819e12729f7c63d0c7e30629f6c83510524b429f5d111074d4f9e58893e58e122b8a9efc8312511)) (q (ReplayFast.packedGroup 6 0x4a82abac669092d54fe2d890faa94f0c5c38b53cda9aa083c13882ba8d670c0435953098e4e01f296cc23304624a6e1e2831d07120d3206dc04701b5470626091c0a11316d48445231878e54fa6c3c1e51b0d113e1dd844e9abb03ac6ae514981d24522841c5a11cb541961dc95749abf168c96c4a658b5229925abc39110f92d460358d5e934f022c4d34b4b897e41925a2c06b27992cfe0e8956a967311bc022807c908b470423290dd108a005c00293089653021c9914b1780ae449217cc2ff05f2038a562c5a1253527fe41588d0922b17cc22c4913824a460a347c3c50e0114fe48a89130d1e14fc2ec85dd0b9a172c2be8b5f0e0e2d74adc87fba2021ad229fd5c30d1e42cc5a585a10b5216b45a88b4513fe13d429f87fb06de0e641c98b5f158a1b7c092851516721fdc32794a68ff71a3c85986ff122a244c3fd88678ba61c123fdc3db07fa176c76685cb01fe56ea29fcb290ff6219c562853f246221f45af486790ce15f4ade4867ab8616a45a2868f21662d2c2d08b5109ea2ce4ae087ef221616ac59f85ad13fe1bec37f85db0b6a17342e585851d9a12640c489d316ae2c5c841817f21b2219cae2c06308852d5e0b3816506460d323fdcb2906de14fc56283972b7914fe2d689ff16521a3c8598b4b0b422d4427a85a9168a570c092851523aa1fd43f787f910561fec3d383370d862ce4ade85a9168a16ac59f84230d1e42cc5a585a116a213d4ae187050afa1bcc2da863b0a7e180c226935116ad570e34790b31696156c2ee85a9168a157459c55c18b56144c2118b3eab7f17342ec468f922a244c38185d90bb61bfc2d485ab1672156c2be8573168a2cfc5af8b4b08461b7c87887f710ba1c243838b2916ba1a3c1ed91012a0e1ae41b7863b0ddd36ae2bc8daa8d231a3c34855bd8e122d7aaddc3db07b2038aadcc709165156de16182c105f20a42971c0a325c556d63378feb0c7156ce0468093097156c619392feab5f05641b655ad81f602caad5c5ed086e184aacdd59b178d56a6384891aab4f1d6439255a5878649aaad1c4f30a2d568684c955cab3f17bc1108614ab3b16cc90054018bde5002acdcbad0aba2f42accc38307022b5aacbc37d15ed56561c08ad8ab2753e4584559187022b7aac7c273053d500ea01855f0ac62e8aac6cffd1d160a6481b558b8f4e217c3775589887212eaac3c5bf0bad561621b84ff0a59560e341866eaae3024cab855818a061b52abfceab255d55f61698288aaf709cc1d05133a8a644cc9fc557980ca184a899c0652266110a8b7c04b22dd55de0fe828eaaeb0c7c1a6557383ba44c2941c035250555c6204803aaadf10249728494a803008c01c9400aadb053c0078822aad704140a7508989924222ab4c2dd0521559e32d8276aacb105424a53d180e6078408c93d102c9558e2bc852e9be337c4821824f203555860dc8184aa6714ec99153ad88de4eb20cdc5a70a16066ca9994ad0b3954ce2d395330b32125c0cd90d6a88f542ca238c3caabf4b9424c555d864e1b52aadc04100f946ae203954a9bbf377c6da91ab1fa15566582955786fa2f42a30d461162155561c1838115b9554e1c0838315b5554610a917e9bdb118c23c8decaa9f1854368834aaa9b19cc3448288837b06f4380554b86420c8c01d4327864e552aaa3c1e30305377eaa38ddeaa970ca401d55499c6a0d44190803aaa8f096c1228dc6aa8b37d4aa1d045049e407aa9cd539178d550605688b8aa7f04e41a9553d8ac62dd26efd00d2356377aa9dc32f0da91f2e03787caaa730df457f5315a62a09ac13382551b8954de08881130da954d6a91900d04ae377aa99c5a70b2d54c607180a323ed54be1be8be4aa570b64187552384a209a46e3547fa43251faa90c6d90b7951fea3f8ac906ee2b9aa4bc0a3057d48661c09496879f0f3c90c54e78b5a4382956c3c901460bfc15f4fb3a55a3ecca6bc509092d523e169830aa8972c0c2b08af08913431c93d848921a150c699d940e953f2a7c2b1855f15112a7e54f8561150d30d661a85630abe300a61acbf90ac230d2a07c7070e122eac5e7855d1789500e5d0856117794e6e2ad8de4a62716b48f48194a1cf21bc19a4d7f9afe119479a50a38bc2439a459c06711652f863838be09ff31a9c8d64f57a62642726f2c5ad0bb92ece7f08fff0cb63fe258fc5e10cb906560ca8a7f8b5a29762bc85dc9237019c4bc45fd90aa1bba0cac3d3032a246c369831f064a29743848bc32a4217f252ec91b064a0c7c3668313032a178453f870926ea548c7ab8bb309e654b452e8b1f043637925d9ca7b164a2ecc10d940e9eaf2b7c55b8ad909e61b847ab4a7f8bc2246c18f86d3032a1c24a90939a92370654a0190a307c2512c48d87090bfb2b8c5ea8a7f1652086c918831509e61b8419a87a50bfa539a48dd0a30e120f84a01891b14a229ec52e84f32a59246e1f083e528060ef4a4794d709e650c4a95952d11fe246c58f552d8bc253b2a95cad911ae246aa6bcadf164a19141ba9451862a519aa25c19528a20654a0190a30bc21c249cd491b87c6246a9cdcadb177e29dc10d94c9177a1b7c27a939b07c22c82851c7090dba4dd480794032a56512c5ea8bb7165210a437080c50fee2174851952ca8970ef436e9375201e500ca2584f328622c7c37094d6a8974dd45d984290c8a) (q (ReplayFast.packedGroup 6 0x354069889527195aae06980d10b3e0faab54ce170c023882b53c0c7244d37566e1865b1ba95a962928446ab7b4594229484d83aa042429d95bd109945468a8863b0dea5a8e4dd864712f95a864af870b13915a761be895ea597024404783b925954546a6e9150a39321348e4919ca2a318ec4dd91510d1619044e4515181a600c48a886369a8b35146d8829b1bad590e2f89642ad3700e401b832ead1316c41e192009bd716bc21c8deb256d036616082c301b24712b33c0910126481292bc43f24ad113e14183bb089e5886160949381fa02c22e8c5ef04424ada0e4c5d107020722199c707179d07262e8836f02421bec37e86d70db65a740e483fd17a22f1c0928a1f03960dbc36b86dd2d3651fa0e4c5d106660dbc36b86db039230e4b5094928393174436b81c92cfe5a220e4d69d03921744199836f2cba048437d86fd0dae5a84b33899d17a2072cb1083cd07aa03f40c382d71722038c8c087b30fe61b6436b8c4f0df6301c21385d90b82031462556a186aa04840af817b01fe59e485d878919a632f402c8c8f19ce5a7e25395c6ad3b0df42e8569b82be5a363c4817a8ba31b5c36e85d12cfe2c122e8c36f0dfa1b742e883fd2cfe5a322e8c7090df617442ec569588524b42b48d69119055a2e36c86d72d0d17461b781212d1617440c2854902f5174607f80710dba0b5c0f2969511b61744071569581fe01c4b4d815f2d295a6e1b781210ae605fab4ac3d30ba25a54add568b8dba2b7436e83d72d155a660e981eead2f119467456958df64d242cf56939252167ab48c4651a615a3e08281d9029d555e1c09556ad1b0e0c56e568b86f62afab44c373169d5a1e3578656ad0b331466180f324d1524e36b86db0dba5a14a498afead0b0e0436d86dd06f62af2b41c6d90dae195ab40c6c3066959fe37d91beacfb03bc03e567b83661ab2b3cc6dd0db2015c11981fd045e1bf43c491e1057d59de3e38802a27f1bf48138789057d180e89f8602aceb2f1c3838bc4ace72fec3838bfc8f7f1f1c3df5671895a1122b37c12515ed59b60798b38accf1b5c36e9666acd7049451656698e12500ab33cb050dae1b6c61c8125147959962e8923cacc701648bd56618db21b6c8bd565f81c6077cb1049078e162f7a0e4c1210df61bf436b86db0dba0724483899aa39b1bec37e91ccacbb156cb2dc6fb0bb9572602795c8acb30c5cb2bc273074d59562f8866eaca717c4349866eaca3028c161524b8db60f24925564f84320dcc18a88acac9b18e49bc83650da9592e170913b0486436410288e107d559262a390d2a6f30b849bc5647882a163c24e5645aa6e00eab20c2072c81590e3498630ac830b841b28242ac7f016c05b563d844e4f2a30bc6170e0958ee2d784390a5156c6ad8803aac731a2c32886b0ac6f1a4c382563589ba135493756338d2618cab18c3271ac5404e28195649bd3404c6f48dbea027404c12782491fe1404e7ed825b202558be034806b00de3602b16c1d5039e35ca078c06901e20b1c39f434783f60d1aa3dc10503a251eab15c1cf22ed58a62d085ad0345589e37f82beab5b014cad6561f894a0a6454c472189e61784214860308fe1c829afc4f526bd3d362f895829c8b587c72281b11e99589608781130b31588e341926eac431bf437d81c4ac3f06cc7224e3f836606b471f561d83f60dacb0dc2e10485586614c84a504f1585e16f8290ac2b16bc2974ec5884a180a75dcebb198e06cc6454ebb836206b46464e479c8e06c40d68e569c8f391c0d98f4e9d533aa47114e559caa386275bce271d6e06bc7624eb39d6206bc7604ea99d8606bc7594e559d5206bc75d4e459caa06b47225613804242eab08c215042e2c32b07c64718c9583632d8972912b2254071560b808601f2b04c109029d581e1e181c6ac0b4c9c144560389aa164c9c0560189aa4e02affc5b9020657f62bf81a2a1f34c9c87c55fb8dca195aafcc6210da957de29b8564abeb00fc03e4b338dc21b7c5994e439c8616a42bc81850bae05f4295838d03c657ce08c816487470c6c1d155f18112021c72055ef807200dc197840ca31b07448c6915a94bb16a452e47c58f8a1cdaaf6c0570c2608caaf5c3c923d957a607b81e8abcf17a43298614abcb080c16d8242abc703fc16a830e870f08bc8e8831d070e0efc030834cabc3118427254e58b42170c2cc54d9824a235243fc6bb10fd09e613c95e2a26712fc2734279a9b209e4542864d0c8e2a6c8998a96a9b318eca724a75847e08b24d2d54b007604c41a6439587720d4213cc63b04f22a7432594f3153509e6a6c82791536192c54e83950e1629d213cd5e32bc218ec13c8a970c8e2a1213cd109072a17a49fc945304562694a1c91390c6a101c13c8458abc318ecaf095e3953a193c54255e187161bd2aefc4d5092957763698556abb7426429455d7877e575aaecc387224d575e1c3906ea79b17844158831279a1812888d1110b09550e03c95352a85473e07c91ceabab06e40d155d3845a419487c55a78082041c0d680ef031e569c03e55d183b214d4ab55387899a4e1aae7c4c10a6e4e1aae6c4c7080a1142146c107039e063a105c28d0512082c33655cb822a432a0aac1d902a95726200845d0a2210b2ae3ced524ea0532ae1c5eb0cdd57062f89294935b06244d655bd8f9a43740a752a18b62) (ReplayFast.packedGroup 6 0x55ca3f836d06aa043c27686d91ece1a7c358825f0db21b6c65e8cc919d24534260846524d21d5467387ed23ce26f2666c0f309d9055e276815701de335a0abc4ed0db2055c014802f238612f401b80210db61a7c22390291a2d055e08f810d1982043c66686dd0db23d9c67284ed006a1bec36581e51a3e166466b80ef1a3a345c59c81570e4607d43a58cf9229a0d548c34d1d806e00846f9415789da047c08686dd0db23d9c672810f199a335c0778cc1010e010c034810316721c8c394874b0e1e055c3fe8403035e346468d8c9721ca0ab47a6415783aa458a08fcd1d0d9a1b2c0ab811f03be3f6a358c62f0c4e1ac268ecd1d09da1b7436c8f67006a1b5c17d83011fc205640b8947f048633941248cf89fc31b7436c8f6709da00a401791c301e600dc010869f1fc212f436c86db088e339c814c46f24562ce27f0c1030db213b417d8029005e470c07984bd006e008401a86db0d3e010c223902903923f82814c4bd0d5e40a486687232c16092459c846519f6189c69250cd897a1d2c3ea8249219a45448d0c4d924794546364869f28860d548ad80bf0cfd43366968d0124d2189c6995029ad0a189c1248cbe9a3b597427680790dba1b647b3830119da34740ac818104920d7c67e4d1d8dae1b741cd947f1a39402607984771fc313ac8d4807c89db008418190bb09d93d4e5d38c7f8e123052276c30100423f7c0ac8c6d06aa1b7436c8f6718e6040c01b86db18e213b40e484470d5e07448ad8c7d190a1d4c22d877b18fe189c63a82d103ea08f2276cc7106023f7c1aa830302061a7c7a9810d021e31b463781d522b61d543f684ec9fbf1b5c36e839b1fc113b60978fdf01ee13b27f0d47f18f53f7e01b80210db21b6c24f8449016231f42538c689ea731c407b86dd0db23d9c6398303004200dc014802f0db60bec34f8fdb1ea61abc64284c51fbe1f94273849f089231f425084a7190231a426a965f01613f7e6428c6b006e00a401786c90d9a1b2c14987850e5e452463482ad0cde31dc16781f704ee196c64084d521a2038c2c98157023d3f6e37d85d89ea700a401786cd0d9643340f181df023d3d1e8c584e69d7b05bc1b64eb78dae1b741cd947f1a413a6601c8025268d072618186b11d3211b422d846b08de34c469b8c8302f242ec02a8d21004a32e40e4853128dd3a6674c87891d6e3ae4695847918f93ae602f96609d6f5a44231847918fd3a6635886fb0db21bf436d83031d3211046f484b70582468426b91c51d53079499c4e999a5611e423a8c7d1a5259e40bc8ce704c2345a6f4c6fb0db21b6c2208065096e102422348418976326469293f51082128c6934dd3a2ae2d146dac01708a135ae6b58ffd203e09246fa4d6b9ad6095c1258db49ad73f441318dc6936f26dc7ed826b1b5d26de12f82611ba526ce0ee90e292ef4c54a9a9544925b13cc95485829253046c0d040d19bd224b406889291bd224b40688db2925b37a412e826304963712494c2511b5d23f60c4911491d711946b5458b8956162cb0048778d0a1ac2013c63b12ee21dc01348bf88fe025c74c48778bd21a2c47e8630804f009c322887711d625dc013801f012200c411983811e9a26cc4db8929117e3af41e9892d0b3e09cc1c68fe090ef21dc4dbc9b7004d25de0138ea90c9625da754c64f004d220e44188b09d4f0e2495d4e61812e39c243bc3d710ed254e278855f0a29220e4418953129625044908e4184e6024c0468091011e025c73a8e4108fe06244974ddb9bb63ada726c709267e254a724c5af087256ca6ebc08d0122486a6a0c01f006208ca4dbc709129d2566384870712b121de96580270b3e24a443588770c9626da43bc645004f009c06a80330c7621dca11845890ef21dc01388fd81aa00cc34590b308b121de47e89c8907b024c048938488d31b4431843f583620a9215cc63b08d20ae2013d4dd004d0e2e43b8ea6864b39347a381b11d71034612b826904c63f3a013c325266e034c06883f507d618ec1c5825704d209ac6a089c507ea20f401380d101aa031c06988950122023c7a990e2907b009c06880d5018e034c44a8091060e232caa19009073609cc965893887eb0c941c5825704d209ac6a089c501220f8449c83f50792023400f8031268e33421fac0d3018e024418388cb04e640241af9028864b0e2c135826304d2095c06980c7003e00c41fa893925960f4c41e8325060e08b47e7835f1fcd20f61c5825704c609ac1fa893925960f4c06a80d301a2009c063801f006218ec44a839b1fa24e3411943f5914a35044e2838b04d6098c134863b2d4617a46d18677107a0fd446582732b1e1e3c3d787bb121f197c36183a087eb1b64019801f21c20fd4309483d907a21ac47d917f0f3a1ebc4879180907b034c06380910062023c18388cb04e63f7c8148f6b107a39826a2d55123ae563a6a0c0912cce26ec3208f4d13910c96048808f064a438a1c7c1b11c9d0e2e72491510c76368c1c58ea922a218ec3458da287171a2cb539667012218ec1f09349071627144e4893911960bc41398dd68717007c018863b071e1bd41c5822d1a8235144585349811a0244b139349283a5a82754c0d3018e0f5c1874e49a2a218ecb564d479c923aa26a2c70b1189350604680911a8a5abc6a082951a8d5abe14b82991b655ab6063802701a2))))) (q (q (q (ReplayFast.packedGroup 6 0x478470b816d1903091c70f4c7182da387a637d2b5230131b61e480a30395272e34886b4917b116c2328dfc8e8b391445e44ed8a9a081a0e4cce7094e323a0dccbc7143e0494573416382c6155a0abc5b30965047e25384a11c4901360ab81b918e206e436b86dd060201341cd947f19ad01360dc804d02f2597466e404d8372335cb2d8355192206e408f86cd02de32ec1b68ca50f12334c65486fb0dfa0b040e5931d198e3aec8a68745009906e60ab8303060206e41aa8fdf243e0c0436e86d703720d54a3f839b19620a4c0e48c9702ae3f7c37d84ed198205bc2ee44ed8366011c0e8917683930c040dc835502ae13b20dcc157060207246508cb51fbe06e41af817a837332841808157196a3f7c63681c9023e06e411f89cb00c249c24e5c1c902ae32d437e8c6901ee3284636807505f60a4c63982c100923f6c0f28cbd09aa58d4640922f09460ec404e8c6f035e06320dcc1d101ee1b6c36e8841037206ac4e58c6e996b072465286fd196a57943c482c0996b072465280750dfa0c0c85d805305823f6c0f28cbd2c6a32b61f0922e994b015c6464ca1acb607240ab830102de0dac7ef4c9180aa0c0c85d4c8d8db21b740fd823283930724180815718ea596c36686d70dba05e467c8ebd28fd07260ab86fb0d920c0c18081c900e632347ef815b197a03542ec84d9242e18e2646c1c902de596a642c1d10a6e054a635c4c108c213aa0e4c1c902ae1bec1498c85191a31b463492772a2231aa646c1c9190a05e4b2d4c8582ae1b3436b86dd06060c04149836d28fe3f7c64b8cc124ee487c65841c98392055c15a8c850f12092c6414c858f1231ca0e4c1c902ae1b34180836d09db1e247ef41c983920ab43578ca102ae13b46468c8489db1beca8884ec991b014c89f4c858d9218e2276cc6d18ee31ac0e8808901ee13141b1c10522c1072635781570f1232120abc11f0dae1b74180815706c60ab4276839b06aa0d7c1b08c8d03921abc1248c9099430b341688d0a992303bc0348cf5197e3244680808903a24374a8241c9991a03bc27686dd06021b5c1cd836106be0d541b18157023e0724b0587230e960924648c6db0dba32fc0a6914d195a332c0dc8840991b13b436e83010dae0e6c1af815704923352644c5cb247913b61b1811f0db61b746468c9119ae322465880ef198221040e881ab015a07a48ba84ec9923097c0ab4c8d82ae01e4090817b04be322603986fb06c60ab40ab80691a06335c0fb80ef0bb2078c65e84bd09ba13646918d1919121194391960a99130b3c04482930f06208c13b81cd03a6196c65e8d1f09aa346a276c6d90db62ce4648436382ae010c180836301e601f4391874b1942329436b86dd073613b41aa8c872cb605c4646814d1911329612f8c96994303cc1b18157008601f4392872f0526463c928849f194a097c6504ca586c60a4c42581570dfa083c160811f0df63294a888363052603cc8c7849f02ae010c03e87250e5e494436c86db088232ca652c1ab263a3aea650c6d90db632462208d1686c7072437e8157041e0b04180829308de11dc2328c910db21b6c124825f1942189caf28d2f1a4a34641aa844106c605dc24f8cc5196a571c66d4ca18dae1b7467c8cfd073605dc0b88355195a32fc93b8cd49923326c3138249192132768d7884299170194224484180b605123bbc4a11be6196c3f287d70905055e17d830102ae03bc0738cd3231232320abc1570eee07243578841056a339c75c9696908301a437d86d90db60a4c4208ce719e6110423b8465093e12dc6768ce92c92189c8bd8cef19be0b44647803d1aca074c66948418df61b2414982a91bd219bc25d8d051a5a11941678d251082189c9fa872d19f6349c3c181f92acd1dde0ab811f0db61b741498c9d19d61ddc66c8c99109606ac0d98e4b19651dde1548e990df61b6436d829300ca112424f84b70eee463c64647778db21b74032823303f607cc01586db05523a64224849f023e0a4c34f87771c96463c6498c91190e0b34020807d0e461cac3c187ed04ee21842738d1d0cb232840608c8b21a215fcad347778db21b6c74c8449093e1bec37e86d70dba0c0414981ab038e212c6498c911a3a1f9c3bb825704a6328c64b86af22f60e6c6528c9b06aa213a68ec69f10c2139c65084bd03be32f2675c6db0dba334c6738c8f109606ac0d98cab199b018c0a24c9d82ae1b6436d82b519ce017c64e84092ce132760ab82b519ce017c08f86d90db61b7434f8ceb193a01f40208cab028a02b42204c9d897e1b6436d872b0fda139c24f844082af0bec18082930d3e01146668157056a11bc03e87270e561f9c64e8df319d5327615a82ad023e1a7c3f6886119de135464e8d1d093e139c262870319e532762bf8593193a332268ecf4d093132760e786db0dba01f4ad3872919561dc402d8145035657a20abc29306020bec66680450836047c37d86fd0db61b7434f84bb02ae323c23782a91d3201f439587ed10c2328468e84dd1be6327424a857f0b26322c0e381cf2b4e392c6434df3894244ca68ec6c9194a19bc26294ad09ce128464e4157852611bc0228156999b0114669918908de32340abc15724a132f636c86fd0dba0c0c8e191c50d6302346a082c082af4c24398411f82ae047c276c1772cb5055e66686cd023e043418086dd0dae) (ReplayFast.packedGroup 6 0x47f431185310a9638a47168e1109a20b4459492f8a363188c715480b9016130c91e480b839a38540f081dd03ca384497e8e292362389c29a814f0eaa1fb440588610e0e159a8d8d2b51c2a46c469c81e11c22077497e815b1c3205e470f8357231a0fbc984ce1d23c2091c70b51b1a362021c97cc1dd1c2546c60ad8e192362095c71552bb8e1621828d8c2611c4646c495a82611c46056c70c806d039a037c16891690e4e092459c807d1c2e388401e8005080e184422c917b088a14c49e191570a96384295ac0f71c2949c603e800908a50986130921a9903116c909426184c214ec91e42619c2a03dc26081dd1c262ca40ad8e190592387470a84c101ee211469c82611c4e056c70c91e102f2320470b522b82f2387a130ce15039a03dc130875522b21fb43b791d318d5134626684d11c4548361ab85351c3e472e0bc8e2689a313448d8c6231c591e1e993829084c307340f081dd03ca384497e87871c51056e0e680cb01ba48ac70881e31c5248340ad8f911c2e05b40b78e1f1c4e472c1308e2d1c56134492d86271c4246c4711415ba456056c708522ba4e248ac90652a98eaa1f4422a527181ba090c01180cb21764832915c0cb245618943138e2d1c46032c92d8e2106aa133c200845b08a61f340ee81e521ba4bf40aa8e28a45738ac8ba8e1d1bd309746f4520da41a486e0f08e10a41b483471586271a7248ac90d923d83ca38a2915d20d1c5634e406580dd048657940fd8e1704b6097c70e8e1f24560c3c183865505820f141cd522b9a72097c70f825b07f2387290dce230a7607341aa815321ba4702906cd3901ba098c1358e171c3e0d7c7c851e7a1be054a8e5c0dd02b605b47c88e1f1c2e18941308e2aa36314cc2719386a35f16a429651998a76115266fc4652c1507ce97f84588293080c70d808903f6385c708919905c214ec71481e503e6321c66f91af2362052471251b1819e080c10285f528b619bcb2351af9c2e384429d8e2903e600c4015802301c6135471281490e2742ec69c4149880a01bc02191b30e3a1f240a4871299bf07ec70b8031005618bc7ef8cdf1c4546661018e1b03f6385c018802b059e38b48cc92171c5214ec3178e22a3330b3c7ef8e2ca32707840b2518f86be09ac70f518983a238528bac0ff2176239e07f82d51c56239c1c694f3061d239e02b88e6a2c703ccb4c5151897e44fe2018482a267098412382591c56386488cce1d01fe15b41eac621190e0d9436a925d1c4210041aa82e1098203fc70a96a703a201c4679845b1c4a114c3e690dd02a6456c1ea853b25fa578c1838e2903be13548e148e79c2e098470f42db85b6386c04482d51c3a0b8c716806b058a03e426287798d4e239a008c00f00221de2866c2e1216b32d470c50298d4e46c27f0c1d106d638427efc6251c56033c06580cd018e3f7c69c8d2304ba38727efc62504c638aa7b3c7031c513af626191989be70ec46ca807703ca13649828c871be6387407f931b1a72385c75e82491c313af6af283651d3318b436a4df38762365426c81e5260a321c6f98e250b264e44898866b223137ce1d88d9509b207949828c871be537f632c82909be7039403584bf01161cfc3b883b101221c440f781ab07da4c7490692ed004200dc2f8955c9bd3457c70b4d658fce1f8c8ac956c9a5f12fc04580f724b6457c71093111c2e188c71686271c3201b416882471c3e05e40b68e271c2211ac0e890b49a4f031c85d4d2380e203fc0714d1f8d3e0c2268dc0790201329626684cf194a38a2681c40d25f133d607c845b00de12fc04587e722d237cc68586ab1c5533ce03784bf011603dc679845b08c23884713925d1c3a342c67a88231a0533d60e8816f1c2133ce07b806f097e022c67a8e1d1a16346c3f3916903a607447148e111a3e31ac6794d1f8d4e329268ec3bd24d533d607b8405097e49749888cf503a238440b78e272bc256f43f34cf599ea38a492e93111c4203dc202806f097e022c22987c922ca1f5c3f39169090637cc33c8ca499eb497498880f7097e13943f3916519e9346e25f84052b79342e16482cb1c3218947164d038ed633f2680ce2719fb05e470f8cfb87de07ba67ad5cd0a7614cc7088cf382de389a677c6a709d533ae06790ba99bf485ca194cdda37a336e6488e1899ab03e435584ea8fab03e43ea87e3099e11942754595a71642ea2b6d42b217509de16782770ada19f21eac35507aa0f3470a859503a24bf48ad4cd38806496c7104ccb86aa386c9768e12996b0b4426780f90d4e093c69c824d1c3e05e47138e1518d611843f387eb22ca207c22984550cfa0ffc2028cb50a6619647128e2909aa0eac24b4cc781ea3852662c59321c9330640f87ea997f073c70a4cbd83a6385265dc531029d0eae0e681d1039e384470981150b26572c89883bd075532d600982cb0d4e03e4260806f233132a6133825104ba27b670f8e19232a385a427c4651a7205bc2308e2688cf38540e781d31c2638a4978854f190e119c9bc8e1888cf4bc42a989ed1c36388c0b68d3902e2389c2338531109e32963818e2c909f213c8c980092395213e267808905a201cc0368c8708a609243e791650fa2385c3bd872b109e0d54650916924d201f470a8e21007a073c0e98e131c52023c08a92f10a9e43548ee840d007532860778e149923)) (q (ReplayFast.packedGroup 6 0x3672243c1f3090b093c69c43d585ae093c70e423d83e634e40a88355006a189c8c38e2b04d238720f9c15106aa02047088037004200d402890bb019a033c12184591c32141c2ab83572455046608c8d3900a2130c7144119897a05441aa802f006a056c0f980cd023238ac13482571c3a46f470c41f38486386412b8e2b0233188c08c415182a2136471480811c2212f40ec92b5020602ec2698e25011645820a8c03708b202ec95a84851c52151c71380511a720f540a884771c3a1d4c86e81f30ef61ca470c807d000e08f21eac3d5049e3862242d2b5006e116428385310102384405d8103190e07642619173010e00447098e1902363a621eac269243507ce0eb81f282a3020470881030a6205420f9c2d70102384405d8103005200bc0ad8c8701c6348c0728d391c2a07448ad916121ba021c00187291c2601f408d811d08f2436c71541d7898a472208cc4c51c5902060eb80811c5a0b6470e82e31c32093c1268c711a7102060eb808105ae3872040c0811c3207cc69c81170232321c13495f91c5507ce0eb80cd2c2502060eb80cd0042093c65a8d390102388a0ebc02f03ae0f5470c8119022e321c6568e2b03e6436c71141f3805e00a40ad81d701c603941ea8e1900da045470980870176040c01b81f31c5a32d42678e1d1a4634e470a8253039e387c39f87410e3a488c3a8881f1c4a0e740c8857f0d02196424e41f3822e04640eb802f190e0f5466f8e1883af0f5470c806d022a384c04381170176033c25e92b503e6075c7118485196a38746488d3904a6387c91183f921c60c1a0ebc3d51c324ad40f98e1b03f212f4067806d022a384c04380bb0206136426984db1c52389471681d70b02196c3a1875b0fb60e7442c8cd31a72094c1278e1f24463872242ce2d09ba135c7148e2503ae160440e873e83e704547098cbf097a033c1ea8e1900da045470980870176321c39f874122d21d0c3a8881f22ca1f6c0f98e2d090a134c26a8e231c52121c2008e21196a387425586590cfa1a7c92e830f165234e2255c103006e00d4148839d075206442bf849b09561c02243c4bd090d121608a8e13010e02ec25e83d51c3201b439f87510e861f6c0f9916922ca040c01a8e25090a0a441ce919d1c5213647118405090f213c22944859c4a38b425e8087017601b43a187db22d245943a0881f0cb24abc24285811c52136471184050cfa114c2708482890b12f401b8021090e1214201849f088a38820f9c4bd020600d426d84dd09ae388c7148e250b02467420281f299bf18747158cad82b6094412b8e1d1a4634e2333c6670da9207640e85ba87ab05647ef41f3890e0e746fe40bb817638b43498cac817732b433b926f247a0b1401a8243195a0b3c70d866b0596387433b81f31c4648f406180bf0176040c1aa836b1c2218c466f83d51a71337e934915b1c4243746be872919be385a0f9d23d0c5e38b4162923d006a090c97c8e2509a632b41678e1b0cd600dc643832903e54be6656923d08fa18bc93751c98c5e38b27efc035048532b691e82c5006a090c91e8fdf1c5a0b3c6568e1a9fbf1a7491e82c5005200bc01a815b01c647241488e1b058e38746918d390c4a3f7c7158e17231e44e28e4c02f005248f401b8021190e0cb48e492f78c561b528e4c037073a48f408181190a160474708849d1c2638943178e2323923d9a91ec2c5006e0084014802f02b6386416482cd1c3a386c91e8d231a724bdc19683b107524be46ce92fd8492385a97cce1905a238b47b38e19059a386c1688e2d0cd2389432c92f70762384c1ce80c3017e040c01b8581233a1d743ed8821090e16e4202853128de388a97bce19058a0b3470d82d11c5a00d43498290a47b38641688e2d09ae389426e8e29059a386c06180bf058a040c01a869905220e741d88e130b0246743ae88210b75119e1b084669d7b074c75e521b8c4e38aa906c25f1c2d458e26d815b05b2348c00f90268e2314d4036808b03a6130c95a815b05921c443a1932322ae06ac41095ff1c25451e298857f0b7132f6b3e8e14993b32f426782cf011201bc95a87430fa2208c391846519392ca61f692b51c2a074c8a3916290170b54185830f0982135471291b30f9e207c4058e1b059e258632d868090170f0415495e5040658d41e695b68d430b3cab34261849a386208fcb4508a1014613080511c5600948138e1d1a16385407a840f1c4a022c2038e21082200dc0ad8c87096a047c25f86a11c4e11ac27289610fca1f8c3eb88231ab607440e7857f1c22384c2a9816525ee55ca350c6271c3205e41268e1e80a309842078e25080e38841ff84b5023e12fc23692b50c7613943f387c300a2385c8f08e1d0d561ae45f7426189b2385422c85310a8e154c7138e1104c2386431786271c5a38ac01384d1098a1a82268c15b058a0b2c26846a183a201ac95a86a108ea3594275426189b211642a98e110a9a14c40ad8c8704c24ad41258e2b0c46436c71682d116524c0470944d19a463872130c4c51c5a188c715824b8496094470b91e11c39056e91e921b03ba098469c880b0196056c70f81791c4e496c2358e2082b7056c70c82611a721344164930889a3384c04392fd0986098469c92b502b638640e68b29241a4582130c80b256a0984711815b1c32037c23b846f08f2389c7108e2b24fe) (q (ReplayFast.packedGroup 6 0x114c0e991a70f9909d6165916884c308e402886770c6e01447158ca91c3a03fc85d88e70ad908e60288e2b0472033c2698e2504c238748f0925b1c4212d4988861b2d5211b45f542618472033c125c0511bd238aa11cc0511c56009c0388011190e08e470e825104ba099c70c8e171c3e015c0fd803b080e104420995ed06823a6211cc0511c56009c0ad80ff237a092c70c405180a238b411c86231c4508e670a8cf31c4a08e4708801102b6098429d8e2904ea021c70990cb0b263474898427585b6387468582391c2201ac70a81d1256a1304411876b02aa3402130ce150472384495a82db1c3a342c26081d1168a0984436801708ad098616d8e1d1a1608e47088e1503a24ad40aa8e27001e053c8ac876f19f9055626081d108c214dc13080131ba5014616d8e1d1a164ad470a82391c22074403584c50d4e014471181551c4e31ac29b8d6482ab388c0aa90b484c3118413a40518cee0b6c70e8d0b1c2a08e470881d100a202240438e1b1c2637cc382405180a24ad426282391c2201ac16d8e1d1a1638540e88743104209843138e190d4e46b424f83ab1c4a121e869914721610eae16d8e1d0472384470a87112395098626282db1c3a342c95a8e15047238440e8806b1c3e0fbc130876b10460224007824d1c36463470c83552bc90b6eb5383ab1c5a0b6c8f08e1f1c2e121c7118627048e3862243c239226638421d5ce1502b6458c1ea8e2319e6389216dd6a724ba388411c8e1102f2389c16d85370a6a388c028c0511c510b6e713846b1c2a131495a82391c2207442ed80511c4633cc200811f1c4a13542684261998e33ea11cc2db1c2a00440ad8c870472074c0e78e291c26154c7118cf31c4a13541d58593092a44c41d793708473056c11c8e1d01fe5a9c13084871c52135466e42619c2a389467982611c45121e2da82db090e12ae2a585da890f130c11c8e1d24ba388416d85311c46116c20084e308a10f5626b82d91a450b6e008815b02ca08e470e836b19b509867128e150472387407f8d2e847308e4711816f00a2176a11cc16f02da387c1308e1519e608e4712427583a214dc08f423986de024c0388011190e096470b81fb22be015c01d80cd082a3e44291817e83231bfc2ee41559c2a33cc712816f02f2384470f815522ca064470e823903e6388211cc07100220164ab881fb04b2385a0f9c4c108b646ea0c8d1e12266385a0aac16f1c2244643b78e1502de38440e892b519f905460218cbc823317ac30c40bba44e348a040c2d50486020471180bb1c5a13146509268817718948c78e2a81030b54121835f1c3e189c715917504d634e2014c1d32641004664380370232388c0c88e130236047400884bd099e13342638e2d1c5238942c986670939004670a8155002238b41ea92b502a2020470880bb0206501a008c0111c52055495a81510232388c0408e110176040c017815b0052387470a81d1108a34e469184d51c4a022c8ab40298232388c01490b482ab046471182e51c5a0b5c8668e1c82a34ad40408e11231200a470c81191c46054416b82e51c3a32d4716415182a20f540aa8e2c82a3020470880291c3205441ab8e1f06aa046471185371c4e004471481911c2601ac05d815b0e861cec41f8785047207cc70e870307f238b497683eb1c360e7413a867f0526347a0f9c24f03e505460408e110176040c0a882db1c5a0f548b042db8102384405d810322c2055608c80290cee004471481911c2600dc044808b1c36389426a815482a300a40088e290322384c08c803701c20544044808b1c36389416f81558b261274335863882a302040a88e1080530b840aa8d390322384c08e8037004200a40178035190e090caae86211c5645d46548e1c82ab020470892b50176040c01a815523121cf20aac1191c4611940088e290322384c01b808b0006389403e84d50b261254395849f273d004608c8e2302060204708801102aa1d543e881d90a7602ec95a936922e500460088e1906aa020470881d9006a0b6c1214011890e046471180811c22076429d80bb02064ad40089172890f38542438e1d0232388c0c88e130102384405d810300420d541ab8e1f07f24bb470d80890956039407787128957076429d915687ab06447098037006a02240458e1b07aa3892243c0811c22076408c8e230a7602ec0818cc7095638b48ab80350112022c70d8e25090e141e33496168957046465a8e22890f06441d88e1287ab135c3348291033e127211ec4cd2a6507ce0bc8d388323064471680811c22021c08c8e2301764ad426095331ecd06460f98e190232388c11e82d7256a046471181f31c32064411eccb51c3906460408e1103e6386411e83571c3e046471184cf03aa02ec043806b0e861f443a0881f0e761d641ea8103006e056c1fc83eb073a19fc34081910d3e19642bf8da11a720c3c067849d2366389211ec119047a388a1eac1191c46133c0408e1103aa021c05d810306aa4ad48b041f38232388c01a82e1256a090c1aa8ca503e508f626781f38102384404381d502a3040c05d9160823302047089189010238440a8823d1c320d5c70f81f31a7204641aa806b017600dc0108029005e056c64383d5090e38741fc83eb256a0cb412b82491c56385c30f86230daa38b408e8e13010e1d0440f867f0d021a7c32c83090776) (ReplayFast.packedGroup 6 0x1d6e14d82971fc51d661c988e08e7b159440188070f8e1dbc22880bd818202f40f44713899a14cc22896770ac91c460f082e107d51a3eaf4914123d51a362648e9a8d0f071c02d81c48d030f141c993a88cfb197c7b883a08cd74a9c11386188ccf043c0d1454580b602c2169c2270dfe0b4c96783508a6b1b74aa586d484ab35ac12a89b68a4735ac4db8253048e36fa147c03905120a3c16f871886d308641b4833c89c700d4010823089a30a0c1dd82c08923209c3cf92ef0c09123634195c0890b0c0435c44678d121a1a22bc6e30c8a157c4a9837b279d104e1e2954b06a10f561df92c2869f0c741c4813d069d0eae13883a0872b0f240e24369a6a6181a1b0c31d071244b21aec21911590d161e292c4868312ec25b840909390a56139903682a305447408e69052a39da16dc12512590b6645e846f1c0d0b4e21b843f0a4e5522159c29d23ae0cd2154c6dd0d1d09de3a4812a84eb157c9fb426b850619ca125c4910ce5075e112814306a105c605780cd21e60a2a0adc10f2ba903d607a827482a3054481982991fe1054614d82971fc9052607b923481030efcaec405180be55c2015c48d24dd0046040802b019e033406380511a72004470c82c905a20b34656824904a638747168e1b1c56385c70f83f90d5e0aa418440118102030c0288d3902920d7c008920d1c3d02060a884c11c4600ac06780cd018e131471680811c3232b48d840818982075c7114011805607ec06480c700a234e40088c8706be0d9470f8d0304ca38840408e1c82a300ac06480c700a234e40088c8702b638640a4835f06ca387c132825f1c3a385c0fd8171010238820a4c1511c2200ac07280cd00a234e4121913b1c2e098c71586271c2a388c0a4884484730c7c1ca415b82a2384401580e5019e033406380511a7201a41278cad0492094c70e8e2b1c2e387c1fc8e1503a2056c41191690e46459459c82391c42002400291570a62210c93f8e2282b705447088e1503a202240438ccb02b508e601580e5019e014469c8b3900fa388423b84650c2201947138e2322f615bc93f418b819a090a0b8c1fb1a05056e01581511c2203940288d390112003c70d915b1afa43747108729167105460ad81511c46154c255415182a21f1c0ad853100a234e423284c108a905460c5815b190e05c470c81511c4e1514103918702e20dac70c41518056014469c818b02e2386439180e50192031c0088c8708ee054459c8e171c4244e40fd83691a0505c640187230056062c70a815b0a6203940288d3904ae09241298e2b1c2e387c0b88e2708ee59f459c8565007a38842878d7d0c22386c8bd82cd1c46130423387ca8317014469c8d1b0055056e008815b02ca014469c836b06c20acc70c402b8056062c70c80510909062e01580511a72062c1348e2a831700ac0288d390c4e388c26086251c5a0b2c35387d50cfd00ae70e82391c5600ac0c586271c31062e70e802b00ee056c135818b098a12fc7168e2505b2024c071418b80a234e41298e1f1c3a08e4715818b1c5a0fe4125418b9c3a09ac015807702b6062c712809305ae038a0c5c18b1c360b3495a80511a7201a413b80890e8620fc4b0427784d6062c70d81f900a234e41298e1f1c3a00ac03b82391c56056c06082d707f2038c125830f060e024c716869f0526389432d827684d7062c70d81f9059a014469c82531c3e4ad470e802b00d2038425e84d909a6136c7148e251c5a09ac23381d91c2109ae32d80890e861d0441f878b0cfa1a8434f82930615062e0288d3904a6387c1248e171c3a0fe41ae402b84d6388c11c8e2b00a234e40ad92b508ca13040158e25236645943f3818b1c3602448de8e1905b60b4c34f84e7262235f497e42b384a6387a0c5c2b306820acc1388e2300a234e40158e2523661f243eb826b047238ac0ad80750c420b5444a8625237a19d41e68e2d011e0b3c32d88511c261c740c5892e856709c40158e251c46014469c846504d608e4715815b056638643108625237a19d4b068e2c8567014469c91b30f921e1411c8e2b03f2092c71686a105ae4692015c02b05660b5c18742d385a60c3a159c26b02b6024c8de8340805709ac0ad8093237a386471182391c56014469c86af0492385c1598301220200ac00e940904610ace0288d39047238ac3578e2d04a6387c1248e17190e0d7470d8c9d1c520eac38082b3068a08bc89a95c30c2212eca5643ab80a234e41248e1706ba386c64e8e2909824ad42c592691c410d76169939684d7388c11c8e2b01c212f4135824b061e1a7c1ae8e2509aa1c121aec0511a72119495a90b7236509ae135834185b63862135c2391c561894716826b0602014469c880b0e0909ae11c80e11c560c2c0288d3928720b6c70c82611c2e097c13542db80a234e4129826b87f2387a130d1390ca20e1a125c6af2a5508e60288d3904ae098c13589ec80a3056c03880511c56009c1308e2d0472092c70e82d905b61a34071424b849608e611c8e2304c238b40288e2b004e38540388011190e033407f8e1d0982118c1a08e1904ba099c70b8e1f00ae3e440fd835d1fc200ec97b8d0307fe105471084531c4a459467a434180a238ac06780cd004e32b216dc2391c46098471680511c56009c70a807102b60b641ea830f01c638941f692b50982118c26e84051c52)))) (q (q (ReplayFast.packedGroup 6 0x2140458e74a397329c415885b27d147262d4852ea37b426429651678802459a8ddd4b52b613b8673f8fab24ee3b828c8d1911f5d08f6043823ca2cf01bc2679166a3670b8c12151b189ea2efa8d5c1ab21953cf691782be9c631c1c5c2445388a603b407b8e3088a753d427287e70fd245943b884531ee63cd471b926d1e79469e36a850b8a16469a1cac5ad0729469e284803a9c7338e45ad8383164d38e61bd837717bd227602b82330bd257b2405c89d1016129c71c51a583a2456a8d1d2771dbd467e1be8a1ea33b54bc5895199ab2e2eea8c2d18522b53dce7d48f731a0239f26d1c1fb1b4618c48e882330be60f14650508b8982131425f908aa323055482b518f899e4aa40a9518997ba19145f24cef898a33ba642cc85230b14dc9545175821246328b9c3ef2319458e2d095868a43148486451519c96333430c4391872215da8a3c4b124f93bf613584d725293bee77d81cf03aa3bf277dd3c11df535c6b168d8b03a235c22fcc5f9050219ba8a0c3bb05060afa899c4d72ae9449693c9250805312fc07b8029236944860ee83af1251447e8cf86eea2331b6c8f25037a0da3a2c81b90611ffa380cb0f4f0583a60764782418b831642ea888c07100aa5912879c12f0381438e2818556a053131481440eb808e03ac14b90d1820e06c490150b7a16e07022d3c1c10396169cab950cda1be33ea85bd389035142d636a834d0226340a821c31d224e1b542909208a00f022416391689ce702240428e7293db461413742ab89ea06244f64191879228b41e49007148a064451d8e2b147a0f144f883bb141a0f0450f92cd05561fe2803d63921693fee35795c285571e9c7fd41918dfe0aacab182ab0dfe06442bc8528832314740c84cd38e16287a155c3c90782287c80386ff07820f2415583c5077628346699043216e588c52450b787920aac51a83c1078a38ac1dd8a0d19a629044f88a1f06fa0c5c51e90b70f3a3fec19a8a45041e4fe285bd10b26be16d499c4cd393e242dc669879ca16f27c450f837d230604844c45043ac024a8a669c7af09fa46040c394e485570f041e48a1f078a410c1e48cd30556291285ac3c90782287c803c70b14950ade3ed863885570f141e489f1077628341e08a1f1ff61e8c3ce882b0f5e0aac52590070d490aae1e283c913e208641dd8a0d062e0adc524932d05563d3215bc6ff115a538c31d841b056e1ae2669c3c9114222942e88cd3045242642bc963a99a70f2421c88a1114a1bfc95b86cf19a5410e1be89f0a06758ec36792b6a00f0f141e489f10776283418b85e1075629227fdc37d276d334e2968619027e334a7f2c18918dd3f8e7ac911c9fc32b7c4f0818915950d0637f83409fbf077c0d24f71a4e63d9e88f83a29eb73fec821824520350eae34983ab2ca93cde2ad933a9e1f171c9834f0d84e25952768c037004a051274dc6450c9e2e9a34bc69724dd39de0c484f31cb744441d14b15956a27cc0928b149c9b01948c84e2d820a4632715c5730dfe4cea714d0ed1999389e9ca911c9c4b1ec41d34e2381d20272300cf311e1a18047954e21862e0d7270fcb8b1416049456942b7856e12ea70ec1dd238d2d365a685969c373d6419d4e198a06396c36a81dd12511e1e36686d30f0d385e08b9192909f1b443699327245e585c319459d909e167270ac133027e00ea0acc1592c6134060e78d009c27073cad34e11899a46620aac0f702a931ae07b8c6a91d7118c47540f1811203c2703c4c5239d066e01a819a9bfb0f0c9714dfb898e4ee26f9c4a122a132062608c808e230dac388456d81fe15b26f4c05723a1075e1e281d69b7f16bca7f4da19c9a25626bec5f12c6535ae07395f483870c040e14d658a664e1a146c1ad051934e604295f08353076c0d44d2f8b52558a58bc071162d348e1e095b687f701ac1fd4b5183a22d420cdc0210335347e2d0944884cf099ca9141bb837655aa68ed0d3096d346e86985431d32436c3194d0b80c24492680c0e923fd33f625692d52242274a67dc1d52c1133d62d585dc99e707749824cdf87ee1c0266ec59321a10b7e16f8669251922f62dd88190ed50b6616c846111790b6616c846b08ee37e216cc2d920f5336e9c990ee99a704cc9534ccba6a24e349e582e31f21331e3ca82a696231f440f9416596ae0592587c57925412b8e86984b290d3158c43448ed91da2c3c58888ed161e1c2c9eb8ae296231c1c5884cbf8ae61562476c8ed267132f61bd86ee91df1b6c97048eda85a2c4434586b511da23bc2e685cb22024f9265ac0a7091132b62e187049953049428c4ca5a8c20e041c18ae286ff0dfc5728b1306f22b1a1bfcca516560dfc5b04ca586e20dd45f24ca18712269409e9126993b085410b8b0a99231a4c9374c87822e0cba638c5af0a512d1603196a496730c5c19d4b298432509435249ed88fe255432e49b783120e8a3e2c04b085a1f1404d46058436209c3cf96810c0925868d1822e8a473b447c98e691e1e401c25195c684ab0954291492f807251c2496d4e917f6109460e48e78852092a422c4c1108922560e881e884970c5c87341718bd6092c08c8f5b03fa0174158817090b3172c34e870490a301dc8d5484f8342069c0ef8596903b128c6fd480b913a3cda3edd24708b11f56170921c8f9700d401c949f2556111a3bdc0632411) (q (ReplayFast.packedGroup 6 0x3b0c7e48105098a45840ea81d91ea21e6c7e24735855e03ac03580570f1207ec0c591e1217601c40638da30c420d1c061835501ca074433f8ef91dda3b7c26284a700961d3c149829702a63b6233fc1d1010a0414ae39161098a48ba157c05703f6062c85d8071018e368c3108347055d16de1f78e2c868f32340fd861123a208cc96c8347078a410a157c0eb0186015c85d81fb031603948f08789055e1cd42db845b03e61f343e7916521ba207c3f3867f02ea33bc74f467f86aa00440a6867f1cb916de39a81fb0f12015c0c591e12176039406180eb055e130403880c71b460d547478e931cae16dc0ba81790d4e194ca2987791d0a271c1f7838112ae0204479473583f61e2402b818b23c242ec07280c301d60abc2608071018e368c3108355191a02141b1873502ea1de4760810522c207540ec8f4f1f7a1e6eb2683e11b291de6260806b03a21d0c8b0883f020a19fc7784735898201ac8438fbb03a21de22dbc0eb0186015c85d8071018e07ec0c58da30c420d540728c8d04664b6418e900f02ea489c7dd8f8103a245721b1c1f30b6e1f242fd872f23a20a4c92842af80ae0abc0ba905b1f5639fc82681d1010a116c8b342af86aa4b642fd82af0022394c73d8b1102990abe26080850b6e3e9c76e81d106c503ae03880572176031c0fd818b1b4647843c480eb2c3a0abc77f8e331e4a05d496c8ea10c2206cc7908453a2de49e40f942af80e2015c85d80c703f6062c6d180eb2c3a1e24157817525b217ec30884531c763cec2dbc4a70096116c20081f30f7e10ba229c0eb099e015c85d8071018e07ec0c58da3055e1a9c03880572176031c0fd818b1b4605d496c861128a6194c06180eb2c3a01bc31080e5019e1e2464683652c9a469c8dd84ef213242fcab2880b18622fbc60e8c25130646b461086df08b603142db897e855f587402b90bb0c4207ec0c580cf0196031c3c48c8d00e23d1478186a7055e05cc8888f2f07de0d94174840d096a202c79c845b173e1fec5f742afa32a05fa075d1e101d63c8c0b7905281d7015c85d8071018e07ec0c58da30c421e2464682af05263bdc0a98331063a403c8d3845302ce05bc9bd8ef51d2a40ec0758f8488a738dc14b8f1c855f030c02b90bb01ca1e24b0e8f3f1e823c0471b817502f21a9c7518f2d22920fbc3cd87348187015c85d8071018e07ec0c58da30c420d548f087890186374c0a98293055e1f44b0e84528fa31f441658e97211e3f2493b81751df11f468298fa91cfa05d48d144539e820b2c79142af8ab647840618dd300ae42ec03880c703f6062c6d1862102a60abc3c483e11e7a0ba60fd805703163234b0e919506ca48f40bf40c380ae42ec03880c703f6062c6d1862101860ba40a98f1b23c21f44708816f08a50ba6038805703f6323485d80cd018e062c6d1862101863bdc18e91a7201e37a430880e5019647843c4964d2136054c78d82e9059e0b2c7b58e6f1f4240ac0d7818d22dd0ba605f83550f1239e4229817505d23a0c7d790511dca129c6b64453a0b60b1c81f415380ae07ec0c58ef707120c746f48c8d2ba6354491e92ae8187030c05f807100ae42ec06381fb0316368c1aa91e10f120a4c76b82af08a63a9464281531db63f2c0ba92d91d8e18440828fc11622456a76dc78900ae42ec0fd818b0526188406391e1191a01c476d817302ea54dc83983ef06ca48f46818f3d096a421c84983cd08b62e7a76dc35525b2184476d9277029a3a4c588cb110ea93b6e0088ef1224a07ca642cfaf1e3e11846424ea588a6015c0fd818b017e0d54752853708c2463a752c2cb08a601c402b90bb018e07ec0c58da31dae0abc149862106aa47843c48c8d06ca3b6c770923d1d493b6e02b90bb018e07ec038818b1b463b5c3108c8d2c9a0d948d382af019e47843c4817525b2184485f95651d4b0f8479e4453852602fc75282cb08a658748f087891e4a3bfc71981751db63a82229c07100ae42ec06381fb0316368c76b82af0526030c31091e10f1232342ad961d232a0d94b26846102fe444491e83ff08163cf440583b108a53b6e02381b322ed3a968f08ea52c3a3ca2752c293018602fc3c48ea52c3a3b6c02b90bb00e2031c0fd818b1b4618840728789191a38ec230919506ca59340bf9111247a102c7a1880b29ea49b479d4ea582de05d40bc8f071c763a94799804703660fbc7734edbac3a3d1276bc29300ae07ec0c5835523c21e2478d8e792c3a384273cce79059e0b2c7d08e6f206249dc0ba8ed69cf33c7c163903f1cf23e940ba92771db53c7e82d8e831f5e05d493b8ee49c2347843e88e109e37015c0fd818b23c2054c3e8961d1c233c7c1638f288fa3478416782cb2c3a3c6a0a9c0c3017e0d5429b81530eaa1f4423084549ba7374c82b82cf2059374e16382cb2079047e0ec853b23ce3842009cdd30026047a8aec08722b948f604986d5082a44422c7c58f09aa559291ad22b245e055484384a71d3d48be84084a71d2d48ae7e084a71cb9424e84384a121253cf63368f3ca44f023c0ee91a70ccd40a6262806b010e0754084902922c203dc7d452238c960bd4822495992b25a8290dcbdf0e163192660ccef198219fe26282cb0d4e19fa906c6a720a5480e23f9444a3ff30c43208c2aa3cb0bbc17a8ab2a39f12fc25184e5013b462c04e4e758112) (ReplayFast.packedGroup 6 0x5ec340857907fa048409c88b30166259c1738953110a1fd43fb80970f2a21746a482a704c61bba41ec3930ca9202e2b98f0e87330e643e8c07300e215f40c14399873219523e7c5a10e011e2e2d192c68ef3130422847538afe125238dc8270f3e5a0435246558ef20dbc033878b12f251743bc836f00ce1c6c32a875280ef01dc4b847cd879202b4161479b83a607a23bcc71b10fa56a43bc938f0e361c2443e871b06ee24723c5c7090e351de638d887d27e60df438d47538e1625d23a0c4270c051cd61268db28e371c6ca8487352a121c6c49d938f0702235a39ac37b11fd1c6e49d887d12b501de03b80750be24e9a33fc55f21dd18b61dc909e8c5749841e692f08b9f1b541d996048b2b13d447e4575a3c205ea234c6d10da618d4a5f84688a47050482a86d31b5513ee16e878689db36a44758e0a88e73f9c3788fee87171a4c30b416d8b6214ba075c16d01d60e2c31786270d6e03fc2b690bb02be015499c84558a8e05fa1c5c0eb23421162103c20707150dae92289d2864b519463193ef18cd081e19281b3035a38f2075c20701d60f5caf143658cda348a121c5a10b521432075c207047e18b407581752cb6090a075c2070f1205b40758627002a0dac0bf862f06ca0d54316845509da11cc8228e8b1dd63cc47db829b24ed11ce276847304b23eb47718f272d3e413a276ccf11a36148a239ce8104b239a222ac61b283a0812170ce8b03663eda121c0551a4e4442103c20702da15b422a84590c5e0b84121847309da1c12239c6fd07f9081eb0d8627002a03ac30d816d08aa116423982051d6e18bc2b687892bca0af43168023040e42ec28180cb260619bc25a90372c9651fa239c5750df1115607080cf0b290d8e3cc958e82db05b40119152840b08143228d970c9e304a102c2052c1e306a102c6411b2d080e04b801082db05b401a915282db03ac0bc81732176033c22c862701fe032c063878902da0054038803b040a080c1b185570b9e0af4316862f0c364c0c25a8e990dfa1bec23981c10dba115475d965d0d5a33b222accaf197232dc0088cb32c3232aa1b1c4590c5e153438240eb8c4e005402c840701d642ec067817302f20d1c22c40eb81d615b402c8627002a01c4675840705d218bcb30845909f615bc37c8347028204cc103803b2ae202440468027107a0af40a888a71182232c45583751c050d1e17493c327961112174d3cb088d03ae02c80eb2175062e579870715e103ae20380592cc201c406380cf064e116411f862d23750056038805703f6323485d818b018e033c00a86270c5a03ac203832723761162075c0c700ae01c444e82e9063a0d249238ca0802b07ec02b818b191a0054312862b01d6015c85d8071018e0c748d387030daa42641c480cf0f12590c1a390b5068249021a3c05705d205d42ed42f7a10a116c84642e98c264b620a6cca9024a386a075c07100ae07ec646818b2176031c00a862b0466189444e80eb029a0d94920415382a62eac3838bac855f0e0c91141538e121c2c60d414d802a1c0ca1b40eb886e568204ec09d09d1030ea018bd10aba2f1a00ac1fb00ae062c85d80e5018e47843c480711b461884061834701d6587400a8461029a054c1578cc11e410abe23081f306c6459471987e719dd054e71d83631e750536260846102aa14dc22a91650fce13949158cef09ca3e9c2538e528207156c2ed401580e2015c85d80c703f6062c6d180eb2c3a1e248f08621068e030c1aa80e5002a38dc72c8e971cfa3a3403581d1098a11ac67787e70fc64564411800f23490056b0e80151e82005402b81fb0316478485d8071018e368c310834702064b64a29814d0d4e5874791414d802a03ac02b878903f6062c85d8071018e368c3108347029a587479a414d88d6129c85f8bee820703ac02b81fb0316478485d8071018e368c310834701ca059c79a8f2308d6330200ac0eb0ab6015c0fd818b23c242ec03880c71b4618841a380c306aa03946468147002a3f247d48fb9098a1a9c23584a70096139c81487e51ea21cbc04d919506ca06ac913817e802b01ac04280eb0ab6015c3c481fb0316478485d8071018e368c310834701860d540728c8d03a219fc00a92352322420477c804b2a6e05cc83583ef22e64f4c084876d0ed63e1c39788230292026c84591ab212100563c48057217603940fd818b06aa030c8f08071018e368c31083470cfe03ac0e8806b010a13148b0915d10461d0408180150e5a1dac3f1878b2bd24f4c0d5814d1dda3b7c2358cee829b015c0fd818b23c242ec03880c71b4618841a38173029a054c149925120920fbc82e414d81d6156c02b878903f6062c8f090bb00e2031c6d18621068e05341168e4b2c4e576a0a6c0eb0ab6015c85d8071018e07ec0c58da30c4247843c48c8d063a489c1748f6f1ee63e0c14b86a081d7030c02b90bb00e2031c0fd818b1b46188407291e10f1203ac03582af029a05cc0ba8e9520a63f0c833908f010a07441f7920d098a4554149829702a640ea0a6c2af01d6015c3c481fb0316478485d8071018e368c310834701860d5407292d90ca6514c39a8e591d2e39f474a801103a213143538179020a05348b089c71d0e1d4c73983830e36054c14982f68e6b0abc07580c300ae42ec03880c703f6062c6d1862106aa039464680850e6a))) (q (ReplayFast.packedGroup 6 0x22cc4508189024a44743f7910b226e1612450c8a1145922ce579870915ad229e85680ad2a820134972932d24f522264598b7e8bff3f8c59c45d58bfe4f5c2ea46eba5620e8a2eac8eb0bfe53742ff81d5119a1bac2ea88d718262a3c5788317043616ac2be88892676177c2f088a7182d235e46b870b14e62b5c2d58317043615f45ab888926762c74b2785df1752229e6488693106f434cada45d591ee1b5c85686eb0baa2eac5788a2b024a06247b8871796ae2cea2eac6d7215a1c5c41b85ab0ba920de3858a0e8dd71bac41b88f686c70d8c653483789e623744538a8f16ae2cec41b8c17214e28ac73b88c78b6a58da41bc31b0bc209cc84b867d0f6619dc41b90b30dc63012453c7170e1616ac8538a0f0bab06242798e5b0b6a175241ac31b0bc209cc9a283a70cee1ecc85988370dc62e8a38bc70b16ae2c72375c6d7078a427a2ffd673040a054c0ea88a711fa17fc607807515e61bac54884f307ae2cf410d8717145a20740c48f6716711c5e00e83d907b646dc2da85cb1cb6061c89746eb87820f5c59e909f12fa303c3758a2d0df644dc73b45ff83aa054c45388fd00ea1c1c6068af10bfe0f5c59d45ff89e61b841ba85ab0e2e53b4377911f10aa17fc96447178ab6157c99d8c048dd702b400e91f70196037cadd46b3815a0b021b1c363105d1aa62a387da8d03007464493be84170b74105891d21f107560ea942d0d51180e91086812b05075635481d517d22fc45b88be717d613cc3018b9f0e2e1a2c99c830307ae16d45f68b2f0bc21b8491f88370f661bac31d86b32af62a12375c5e1106e1ecc375865b07411c5e18d83d7165d1bae41b8717106a2094a6a8ca704e209cc10781c31509180e3848bf08607007499c81e50d1617c4b118f4d2c6a42c498295b506061ad20eac6a911fe0754375868b26720f5c1ec87ab120a302c5fa8c0f118e2cd42f0831b0dc2191430184f101ae2ffa482d3390b6a0f5c4828bf917fa2cc423f85e106361b8491f84f501ae2fca482d3390b6a1a2c2798905183211fc4b185830c76204c359883112752416322868b12c6035c61a9291298e085c54647ab8be2588cb1a90b112d61252375cc0917ee30542798971182211fc345933907ae24142da8b370b060c6c370881110ae1eac41b85df12ea18ec31982370dd60d624bac6e1197925c634283d70be24ce4b1195df21620f644b5c039288507560ea890f981e1c245d241d58d523d4c0ea8909267216d4487896b1751243e99c85b5121e25ae39089678c7653ca49dd35915210e7e2f0847f09e610a490193f71d7e1fd41cf93de921f1c2460c444b88fe112a0eac1d512132ff43848ba083ab1aa43428f53088210a427985f12672588c7a685b52bbe11f4858891d03ca0b742c180370c72593489883eb10221c446968cc31a4a333c1aa87f3099e04240ea91850189241660a855f2166300247fc6a916f22dcc5bb8b7f085213cc47f8b7b08fe1a2c99c893b0b6a443a47fcb7309e61a1449d80c50fde442c99c94f72c4522ce3848b628d531aa448486a9120a23fc48786a9116625ac4b78bfb0e162e844b38a23031225c427784f517e642cc2b885c72846188c2aa4971a13a205c1eb87b907462cc24b7c47f085213cc4b1863b0de6156c06287f50fde20c48858b1f2976160a4b5c90f0d52305c38593d71751259e1e191ec91ff23fc35448b396f62de45b98b7716fa19044b146a9916659cc48788a70d52303460b820512c711fc21489628d5322ac48788a70d5210a44b3847f0d46112a4b3c7071831258e39094bb0895243e487891d1921256e01a94d291fb23f45be493b96e6157c8598b74926b06240dbc097036d2476ab2858f2451246e34c90b2922f42c4b26490f992242c4487948b092a105c36b86d50d26590431c490f992242c432b964292132fbc38593d7173d241660689038e164f5c5d248ff98261c2c9eb8ba691fb1c1c5bf48f7981a1c2c5d248eb97f61c2c5d048dd9826235e3858ba6919b2df43858b62918334d42508d2a91672fc43838bee91571c1c60748a98e0e2fea453cc150e0e304a450c709141d227605b898500ba0462442cbfd2a32305232ac5a10ca921e63428cac907f11f4a02483d803a476a2d1c5a30af2195240ed66b17f9202e34995c08fa310a45d046818bee577a32ac5c30bad0e663828677121d0d7e1af95e483e310cc63841eb87620692064c81d1a9502e6200842c80ef089caa740758b564af2039c3c307f901c612f82531fb1019e0f880b903d50076033836f27c2156c03b87d1003a265c03880730caa05ec0908573133a13c428a87ef0f5e0f5c1e9891d126a0dcc47b813911420e8c56289ac805b025c153401d80ce1a041cc837b0caa0dbc9d583d700e201cc0bd8077019201d4016801d121222a41c088cd0dba0efc09c909f10f202bc48295c50846025c73682531a951a0638380670caa0f5c1bd89168733019c32a839907ae0dec481439980ce0dbc3e8897880ef15e49f040678d0223741cc891b00ce202c4b5865500e20f5c481883d02424d0c721855b12ce4e8c27883c30b5a48044b7952d00ed20f634088dd00ce0e6448d865507ae240c18a880b12d60cdc3d287f712a629744b34681907a4f841cc891b10161c1c0338975107a1b7432a83bf213e258c4b586df019201cc038801d0ab6) (q (ReplayFast.packedGroup 6 0x2b42d981c6931305044c44beb8b560aa2487c90f24dd2f9e18d8ba584e62cda5cfc3db0d0a1b6c2d7890519be26725bdc2bf21aa2de602e823284171a141054b778d0a1c140f28b638d0a4cfc34048378d0a17c441b962292ab13d44aa4b398db654fa59bc47f09ea06249f58588966b13643ed41d58b9607524aac95526b1180e31d88768417082c301416994ba05a2598c189295d2cbe41287bb29a92ca6349871908b2590a588cb11094612847424b11a0be129c74440c9819212842538d4e95df0b1c8054aed87ae5aac4bf4acda262581a545c3d912590af618782bc950f086c1254a738d264292359c3c90d6529ae31a9471056f5a6c3ed41b58d9e1b4c15b4169836a0f4c0b44a5f8346199c2718238944f59944bf49098e0e2cea11bc707180905a60b48237121125be4b788ec803b00748de4a25803a469a285c01d0a15283e00e8d0a940f007470a4159803a05624fbc01d19e5278e00e8ca085a700741694413803a104a335c01d0cd51f2e00e87ca939700746b049ad803a540229ac01d0a69119e00e846680a3007402849a5803a340a4cec01d1395265e00e955c9307007495342f9803a0be24bfc01d2b751fee00e87fa92f300744d24691803a1a424bac01d2ae10f3e00e83ce927b0074aa54327803a0c9a496c01d2a6123ae00e9506865b007419648d1803a4aaa453c01d1ac5219600e91c4903b00748e14721803a44ba38bc01d242d18b600e91008bc7007443243f3803a42ba071c01d01c500ee00e803a85b7007484c4237846e05a62be910902d108de0b481b505b62e9c5d68237141e0fcc2158ad7024a22245d189530ff21e9c93283e1163910ae36e862c87e72e7c9988ba311fa1fbc885868b26720f8c65685b507c22e949af87ab175108de49e8bad046e0fec9988ba3280623f436f87f710ba53cc1f0863b24321bba16dc16918fe0fcc2158709145a2bcc40e9331180e13c42f193390b6a170c2e58c0f03aa2a4410d82db0836145ca1787f5183220ac34293fb27650b6e2d5924508fa47a416d45e3836a221427885170ff21e9c93983e1167910ae1f98c7f02d206d436e83b92662427c3848a2d17e2221460384f10bc6145c0909065071210ac2d08c0f0d164ce4a7983e30b6a18ec3d587211831178e1dc86dd213e2fc43fa882b0f2a178c2d087171522025c4d547178bca30644b392d08bcb1a1414186030e09178e1dc842b8dba1c021f9cc7f02d206d41de85ad266a08dc2208709110a47a400e83bd266a549466c8d2907ca0f8c64483f107e6345c687817723990fee1de86dd19a108de00e88ff077a427c45386c926260f941f18c892b06038c1d890fc82d323ac00e8237127a2eac5d38153036a0e5c56b94ef141e04942be8b5710fa1bcc58e836f0c76593c10c8b2929b221645d486c10bc617943d1879d07c6202cb1b86930caa20ac3ca910b14e608bc18485b50b9a2e9446882f1292a3b242c280e302d2160c2158f0b1fe60b3c07284cb07f508de4ba81530dae06d43858c1314560e5c57881250e2e16ac952951d151e301410d84f10afa2d5c3798b3b264a08bc184863b23c65064177860510b2177c60b8ec90efa1a4c768826d046e4a7238bc9750e1628ac0da8153072e2bc40928c13125a1c5c602857126560f848b1836f16763034a6c84f329951c5e5158af1024a13c428b87f90f4e49cc38b4397872e21f24bac1b5077a47b40a94971907a4a522cdc5c329ca535c2cd496b8fee254a05ac0b501fa1ad249dcc910be2243e8698638920b0c1435a48fd91fa2e7a47fc5c3236d23f613a8ba291af1b741e38700916709cc1cc48358e162e8a2ffd24f0b3506d656281b48bfb50f42fe45d58b8650da0eac01d117617348e186b50d0a32d434841b58baa50b40ea85d5036a20d42ff8bf516e62fdc5fe8a870b5622cc95e8a2315d2062410d838122f117fe0ea88cd03aa17540da883511ae23fc2d592bd0bfe30246078a8b144a2bb410d812516721e943fb895317fe22262e394368bff06d40ea85d50b564af447f883511ae222460a8a9115e6207410d85fe911313cc0da81d50baa16ac95e883511ae23fc482890f07ae23f4a7683750bbe389c09288890d0a1c6406b885908b256d247eca5f11fa27da487c5ab257a278c1eb8ab9286e16d473b490595de289c1c08e2691ff07542ea81b5116722ec45948d796f22ddc5bf8a6b11ae281c47e8075159923f610d8125223a1fd43fc882b0f4e0cec19e86c3283d235e49188b3803a32248db85cd22024e92450c3012659222651489e32a5a27da41ac5d5036a16de3459290836b06d44844541a15a01343e68e2f03fa55a4856804d265906d644485d503aa235c47b81b51ea616dc2a0890e8b6f16ac8f488b28a8316ac8f485b70e122b5c5d4854114e516de5798a911832150610d827329c2106c85f8157012a11f47cd92b9251106d647b8f5319ea156c48784f30dba427c85385ab1142062447e8bad175229cc1398835163a32241a08095071208d42ec85b50b9a171c2c281b5034a2e8c40888131eda1b7c3f9879501ee150488e85b7054523f60c484f30e122a4460c8273267216d42448585012a204c0da879507e60a8a47bc5ab0d0a1c6485985d90b96116446ec5f12b69235e0ea85ab0baa222415488a7119a22ce459890e919b16ac8f448b389e6) (ReplayFast.packedGroup 6 0x55ec5b6419782da29fc05b83332c721b84a0186ef10aa1fc465085ad032d3286a0186e52a521c1c289815308462ee2636ca7f280616b41ca83c9011e31b40e54b0f8dc21bbc09088550f3e1fc446a895315b90cce2d6833315af0f1c90043338dc21b642d68a7f24022b6ca01952507922d9453b8215223d05b637080b702da143c19994030dde215441387f1214e23f2199c16d016e0ccc370850f28061bbc42a88270fe223f4974879f1d0d23f62878ea125a623f2199c50f0dc202dc090813928061bbc42a88270f3e235457092d315ad0656377855f066505b62d686e1016e3a8c71a83c7038a061c9788b0f02da2f04a0181950dde2d9473f8855063638920b6c3c70b5a15e40b69483194138d605b8ea30dc22c3c74d8e351d4b15840b44e358dc23a8c58786ef10aa1e7c53f8e34961f4ba4054940328aa3a7a054c5ad0792072c05492e9161e15e4999816c9d3f3a7c5e04ea3827604e45e0964f15b531b697886e10dca4ba463680a91d4a3a8c5d18bcf09c22ec2751c7f109e243bc751935a9d4b457ca3c4ea38bbe260c42481991cf53a865e08bcb174e52ac5da4e9f975e428c5d04e9b95ba29e4a288bca889710a42254e7b862a39ea74cc70714ca2f3a74bc0611af53a5610c94269d2738ac38046bf866a1afc3774e8f85de2a9a746d3c90c353a261788a789a532da46949096836f286453e81b717691e1e3c382ba9d0f3a0c53e944115c13a0e6538e818432085c5284b2b8e121c1c5954e7f96ca09cc53b4e7b86362b2a71acbc114ee533c56d4cf381ee51ea677c3c707722812335c6dd19e504d695b8e49026a37aa0ebc3c51c6a19ac30c86d103ad2bb61e98aec83ab170c0ea40f981f233ba427c6cd109d1f2e01887ca84c30c041304d4f81ee39ea422c0ef108907ae0ee81ea8a43102c290419b806e066a2f6c5ed1a9d13ee1d684fa9c2f0d9c70b4dbf89fe36fa3bbc4bf0eed39f6a2993c89997194c66547cb80461f2a0a4c1d3029139ee26095e085a721ac169466b90d619aa5eec7090e0e2f743028a809cf31c1c61a4e738e122b62737d06108b641a272ec6d32242539272cc40d1caf018c224469d8d3a25fa72ac427084a2e025ded1b11779394e2d695a5021e581a725cbcb12a62f020cbc8590b863ecc2cd8197238d390e18d965686230ad41884c7f8e0e31fa71fc1831c66464a71ec55f09e253b271dc12512a538de61f855f189938ce0c2810d030538b618a8b1880ef0f1403b4e1b844a04f411c4c09863e302483244698d9a11a21c7ce551c7e0e3c7a44e15a24207746fcd2db0699346e07b91ac998303e46604ceb80c200ea66cca7704362f025a6c5ad24012cde2d08b4c8c9f336415d45ef828208e205bc5ef1b6618ec2f480b72b3e009c92b82db2b5633aa2f7c64f0dca374c0a980b714fe17ba280c50107e517be31d80b70c9e374c0b48d1b0bd238543838c1717de28ac42c8a6507a637e460285ef16fa303418d8b369c2b193c0a18dd3121137e62d4859b224232e268dc5e91a350ae615c846308da37e2694ca7d17b609cc5b448a98c5a1ada324c57919e902de6e986491ba6193c37281531b66374c05b863b2c7a521c32786d902861ba4a738e1a816f374c05b86498c9e22a205bcdd30c9e1b940a987070c920efc3278dd31b661b64694822b1c2233445f7814316760dec5478a2b016e025c1c983d32aee17bc7384e118db2427a694cdb30c92050c1c9863b0c360efc36c802706960d4c031885108d119266e98e2d0c921b940a946499c5a374c6d981430dca18ec324837f1c2a34a46e98e2d0c9230d2694c5630c92374c6d985e9028618ec3848b2b2796083ca1387a50fee38442d690ef237e34a270acc350dca0dfc2b185e90e122cac70a8a1c9c5b1ba47168db31c5f1b643254e2d9ba6193c6d981430dca18ec0c58e1b8bd21c1c59d8a2b06ea385618a812526aa384620d86129c1757bc2214de98b4246fa6e9d6391b6516762d0859c92d7244c092896b0f4936ce3278168986715842b18c3286f34f54561837915c136a61df839307a223aa5a6c6cf0b862d346564da3879248026cbd5ad0395358e2e580e29ac31c245b64d4f886a184a610c707184134a65d18649179d349eae192050d321252681c05d00c2072a0a1c3d70286340a692c5e9271a101ca384d038e12340a0a1d639028532fe0af8cbe996f10dc65b4d1b8872184a681c64f1a05192e2d690fa8a17142c2cb45ef8c96193c60b8b7d04e62a3a09ac5ed0bde04d2685c38906520fca681c64b175532de2f4843f196d33ce1e38cd099d7281c6d54cd9a7fe0afa468c61b086a2342667c039004a08c2661c02101651a1e34380b32c0d050e1eb814299731b6c27e86d4996f1b6c16d899687bf0f9c07143dd87ba0f7c0714cb386da0f7491941438e123a6a09ac143026932ae203946e995316bc21d852b0a5210cc503443b8b5e13fc16d8a07087614ba48ac5f51229328692d817c922b1b3c2f98a070a5518de31b863309b22452600c2bb16f20afa5fbcc010abe2fda642c62f0ab131fe384918898e31c245e74c358e122b92610c70914392cc65989182826b04d401d4329865256ba60ac7070e122f722e0c5c1236d3046923863498170f1418e929b071230262f1834a97ff0e0c1bd8b1c8a0b14144d64bf589e6532c8c14bf38792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a44288ba9109a32f46038a2d15222dfc5f88ba5181d21364cd884c9a53195c2f484190c4634a44a982470cb535367468333086a167c4bc452f8a5e0a541b78c37877e0ff25f3d24721ae1f6a297cb2322da195c1158223044e184414a836f077e1b746a683d307ae4c6c2cf82d707b62f8418592110686033c29787db1c2249ec61b8c07145a2a445bf8b3d17e22f9c6074c3797b603245fb8a9d170e2d0c1398c369a9b0f5c89c4d4b84ca097c1298fce9a5331b49b6825f04a63e3472f8fd31eaa06bc87b465b9b76370432d8db099b336e422d8db69337091c4cd8d8f1b86350c6a98d9e909b35d46c68db91b7621346de4cbd84be094c650c4651fa931b612f82531fba3f3432d8fd6986f0d5c6bc4bf79b92116c6e54be1869a385c0bd423d9aaa36246cd8e0d1c1e03b411e4bdb84a62f26237846520452ede2378e6c96e7352c22d8d4c9337350c076899a9343378422d8de2933735dc6c78dcb047a37424a9cdd51b9913b607781ee85730ae427648b380c601941a9467d9bda19f2447cbdb276119f66fa846520d10a5614a83bf07260ff41eb8b8923c203fc1a9813d21750d96a498393077e223c1138365293e4364b0b82c0852b2c8c1df839307fa0f4c14a8169145a2dfc7088bc916e62fc45488235027a09cc04b94931ce10a561df83db07260f4c4a983d717c2156c59183fd052a384442c867d179208d457688b3155203f45c88a3d184609cc73048b3877e38441ed89530ab613c44598703176e266c2708a349337391428a87f50fde20c43d78ac5133613845c3499b873209cc53389b7155522ce1df86dd0e0a1d062e987008cfb138460f429587b6216433e89a11722313c17c863f0cae08d414a8aa88cfb21641ed8bf70cee1c0c5db867d09e222cc5018a0d148a1b8c18d85e10c7e1d02459ce4527ce14544dd8b970fea1fbc17c88310f5e22cc557467d9882266c5c68b490bc20be418d867d04e62a925fbc705195a16d45fb84f127ce30ce5228b9716b639dc62c4bf7947631045c68b49187a1784371950b22092f862ad8b23077e0e4c1fe8a4b18aa311c5b984f1024214543f787af17c10d961c983bf111e089c19982ff2402110c2049147293e43641b24be1988e13c460d83d307ae2e745b0831b07421b8c5f0827318ca2acc5e4c2ff17912f862f094da97b74e846b44bc987a60e4c1df888f2402089c199949f228e348a5dbc08d01fa1a725d5c46f1f612ea6381964c97130e4c71f4b73a0ca0d4c70a916d0e892db62708c2e96470e4c43e4b1f884e531496645d18efa09ba00ecdeb1c9210e42d795850976017400e85d1015e033c24e90f495d32f042af8bca8bff0fa42d083e10b8632b42ff84d7092e166c01b81a0944b209c41992d129662c7a054c13b015121ae50c818917a50d2e4e5899682db05b41a595b88a03177c9bb4413841e0a921a5c34b02da58e4595434b82da02dc52e8709164e2c849988501164504ce7248deb256e04cc09f898286670f14209886b044e223c1a5813d066505b60b68ae9144904d6724814102692896384816d0dc202dc5ed8a2526622f343248bc30abe2db442a8cbc96db3df45d44a2582da1b8405b8bb726622f3452e8a24961f0c3c15f4ae9ac722f8256bc6c10a2d28965e1855f06f617f250ec55f0bf926266f584390ba208a400e49858b5a4cea209c22706a2104c36894988827089c435835108261b449314953a4be37e245fc56315e11ac604886b082db4cc40b647e1978a2eac5dc886917ad1f4621287d08cff375c40e965101c505b6384816c83af05040eb452f8bd228921fac3f50ac6158457c43f595d6157c57443a796e615845c4437f986e15845fd435b9bde37dc32d8dd886571e2492e82c2832b30cc5fb414b82960d6a0b6c37b0dc205b419587e106fe14bc05b86e50e0e2f1450e8bcf032a21543c887b10fe219fc4a9841b02a652ac5dc85ab1d1a3844154820f07722a045b6831b04e60fd41d3452f8dca15e44c485a90282075c2978439130a51a43838e991502054c50e8bd71772158445f437f8fc205b437080b70dca2974383837f15ca2f1450e81952252536247ece5d0da910ee72485d1087658ea3f0d63906551406468816886570dec52e832b0dc202dc2808bcb1782157c3778855104e1ec43f887e11a5210ac47e47e18dba0f1484f88fc8a0305b41958a5d0a021b8405b8ad7161e2154377855b0abe285453c87e119ea2ec23f0c217194e20b43f08429012e12a423f865517912b5e05b8ad714ee2ef64138e50961f209ca0d81688a030f1436e86e1016e427c2808ad790aa500c3774501816e1fc441388fd1d3d0cfea948bbc86571b94a3f8a5d02da0cfc5708a1917820cac09287a50fee392a19fc0b714ba1b8419f8e9b0a022b6c2af86ef21423a0a280c5e1062a22b471e8cd8867f1c1c37080b7067e2b7456d8ae50abe17f456c81d583aa50da19fc31506b90cae5708a1929b22f02169c4390f1504d621c81351b7e140419f41d785a621ac11381d7068a561421f893c84ff0cac13f83b51366199a0b6c5ad02da0dbc56b8139078e072c0e292f12d192b5e90c816c91a31584a274333886a24f20cbc5ed07e623420b6c16d032e16b456b4197816e05b41998a7f0dc2500c3778855161e58e4636819728da39ec05b86e10dde21543d887071502) (ReplayFast.packedGroup 6 0x3bc16880c106a508f677d82cd047a3e747cc8f9f1c9e3e5420180e70eed08c6038830100c20c2c8b690bf064a08c42d092bc8463126c01c865104610d4e27587e70e4e35acb368e84864b01c41c981830d5e0c1418092bd0ba6137c57642d181de13b43b787750e4e1fb46b5878d09d50b364a980c917d908f607784ed0ede1c9c6b5807d008a39b2040c97312ca248c45a88871c8225b200cc13107ae464c1328b2300e21abc130830100c20c2c04090d3257a0f5c8b682fd251a0e4c34f83ed1cea12d40c185d30b420064036823d1ae20b340648353064a37dc6a484c505a10d4e69f8dad098a03b48d64325859a35c40368e75064a0d5c6c18d850992346a192ce7506a627e43c684c5098606bc7c5423d84a60d945d5846f1622417c79590631eea132c5a84019896a3bec00c823d12a6367c6a18d8f019228c211ec4b5176e0c9411e846f202908f607384ed0eea1fb411e837b035e292451d8a351482108c23f902486cb11bc742435380da35c4166835305a235cc6c580ed22b90d4e6b88d3f1a7a34ec07b915c803300646cf8d431aee363c074917480333bec5db8019064b11bc7cc401981ce00fc276876f0eea45643f6823d229a06bc7888f1900323c5a11ecf691eca430a040c071060201841858343026209848b686af07260efc16c816b04ca020411e430b8c22115a11ec23d111d09960ee9629257908f603b962f06020bf494683ed21d634e4b4982651ae22dcc1668d6f05a212f431681e5098a08f2040c061010201c2168c0e922790b3616682d11bb90996129807681030c04328845701020b62126cfd11cd60a64805422b9be208ac12682531bcd08ae6e782652021047e1c983bf06b501c61c98071077e32f41a9807080ef2f245fb4071921201c41c9822b2bae1d641ea90d9027a0c2c192859f10a211a4297822b0eb20c841ea813d07264364aeb830b00e20c8c4ba841b02421b4c2ad8b230cae01dc2ce853f0aea0dec08f432584560c943ac83210da20e4c86c83bf0dba0d94284430b84560f44185452f982e1c1c29743d184562c8c9e44387949231145cd8e7718b90c96115830b8eb20c841c995d7040108ae1c9855b00e20efc107822b083622cc192838708ae088c1858a2912e6305c6018bf9151a25e487782f10bda1fd45f6879500590c2e11583bf072622cc1c38457064a01c41e883fd05ae2f841858131018e033c93f867d032e0f5c29f837b0aeb2db46334457a9fa111a1e8c32529710e1e115822717d61102192c3bf072608ac45986dd0c2245ec32b8441088e17cc01c803304620f44904831d227618e4b0b92f50d3908ae1c98071077e1b74115832507fa0b5c5f08343070e0c2c06785750cb50e1e1df8393064a2f84090822700e20f5c3838b5d18a2318422b8c42864b08ac1c98071077e1b74192838718320ff416b830b17c2033c1a185758fb60ae2192c20f00e2089c1c38c1918a631146318325163d0e1ea5c822b872601c41df86dd070e57ec111822b17c20d0c09883d717ce14fc2ba865b8e0e305a2bac37b111d0e1e03883870a5f15f460c4387872601c41df8b2318ce0ff48b690bf16d902061c98081063a0e1c0b5836c8a1315f432b43d1844a0e4c1df86dd22464b2c18f81311812272c36a83fd07a2142484d8d9c8a33464c2ba43658c320d948704419a1de2a9a1b2cd2300be12c48a39493248203343c3435b86a632f2038c07107260efc65e807106a70e4c4be407180e20e4c1df852f04a908061008393186d01de1c983bf06a604f4470832121b241bc6a64071872614bc4708321077e0d4c09e90d920de01dcafd83fd0da201d41b2859f12f2524c5c4855b224213ec70b82d70bf6048436983ed0dba4de418580cf01ca2b1424c835b083649fc5d4811f00e2213208fc0b727d221543d887f10a321c1c5a38b8b147226dc61d407184be094c1bd80711e123f54650811e86b70ffc20c8623174a254c32d824706b52e966368bb3162209249d690148a5f14bc484c3930f230f5c71f452f8a5e089c1df839307fa0b5c18586dd044608ac5f083430262031c4c18d550a5e08ac1df839300ee2f84098822707fa0b5c18580cf01960d0c874916d05ce156c111820f0dba184485f83d722722f9c95e85a11a3e49ec3c8890901922d063838b408f2302dc1bd888f27d21c1c42a8b7d151e1e44ac7490992122f6c447452f80ee57ec1c983bf07fa0b5c5f0834300c204c46a9821f17d657ec22086dd052b05a45f382b880ef0a541b78077077e0d4c09e852f21760efc5d2452f852a01dc29783bf06de095683788e106420ff4100d18704a901de297829506de080403b83bf07fa0b5c18580c7267a2f84098822b13060d0c11186dd1aab0f5c89c8be70c69080614a836f12fa08026a9c231061600e4067844708b234a615c816892fb0efc99e4201852a0dbc1df83fd0a5e2c8c14a836f077e0f5c89c8be106860184098820117d611044be4201846200e4100947092fb1b7410f8be70c6a0ae44be89ca9337116416c452f852a0dbc1df852f133632f61a9805521762e9607f83fc93370a541b783bf267a14be14a836f0a5e0efc8378b8907da0a541b783bf0a5e0d4c09e8b230cae2384190832306261b4c86c906f0bd21b740b583fd00ea461c16b8e1509f6524c1b2830b0b3e033c4bc8e5d0932)) (q (ReplayFast.packedGroup 6 0x3a5c050831f077215d4af292cb0dba17bc098813d13961b548648039248e4e9c2ce40dd81420c7c1dc86dd2c7217a406e86d50bde1484a3b81190b39088e0508239044658e499c868b07c614bc3d590e88447028489d80dd0a5e07f411186571af9088e18f83b90b4e516206ec0a122760c7c1dc86dd0bd2088c36a80dd0eee35f206ed45901ba426a375c7030d011a6e5228a41146a28ec3c88a488d33274c15c466b8472087c70d92cb12a5169e06e8a5e8a5f0c7c1dc83b50a5e297a21ac4351d19166e34d869901c50f563208c5e86470f1ca5b813907260f5419183fd0b4e0c4602e8310814319ac99880a089a34c9cab443519cae322c1a8441585e22a0a1f5c69321650bee13882dd88fa4812050c2dd01424ce434581e505f600641f542fb85f61ad2050c2dd17d6105405080190b3502863ea82dd17d6105405086eb11fa134443548fd8faa1bac16e8beb082a028448b84d191fa0064268491797362e345c98b8712c62e5a435cb9d0c822e5a268c4d110d523f616e841517d61f5405086eb0032486a050c3c52c7a089c1548e7d293e55a416084b50142451a3eac2dd17d61b7427e87d489a31c2c2688b2c89fb13f459b88fc8fab1bac16e8beb082a075c42c8499040a1e1c3ea8973122e317c5b08a4b18aa319c618818909ea0c6c37185e1220525ce37582dd17d61e1c20a88590932075c3ea89170e1625cc00c8b2c92e70b7420a8beb0a46134618d84d1143e2f445f18bd90dc617840c484f52205245e00c88848fab318c5cb8a4518b230ac0c4847f0cae3e223bbc69312e60b449da46eb85ba00641c3441597d60f1436e85f10d2658dc64887cf0b1e245a1c3c8e102d90b7600c8a5d0eee4ce416e8f4d02da58e43ea85b50d16170c20a83870c6e18eca23816912f21bac10b82ef194e0d8c4168b91171a1fdc96646eb954a109c3754979978e030ca264387870e14fa4b9c2530cad1dde562830912e605b411a87870eee25b65598b9d1496319c5f28c5f04e606241778f6a8eef05b43bb816d06120bc43858a1f16de2f8c4b68bd892e717c434985e3116622d4129863892db09cc0c48f6a916b58dc34985f10cae22d24b2c707168d0b4e3838b94803b0b4c00e495385b636aa49ec63b244a02da49ccc4308fe3072491d585199d24262f88693240e18e4208850c90d72d8462a8c67188e21ac18d84f10dc6178436348e18d265954b1b827d2439166e42c859a916b1f5431948b38bc635f22cdc5c30b4238742cd43ef86b60a2c1f7888e86b70d6c4d048878d3a1862442cb6f0e162e72435ca4b173a2d844db8c5e90cf442c84a46eb94ce29c44ed8a91154a2aa455590f103121baa16ec23505ba1d62428c49b11091d663428758871f0e3c61844df89be318a426cd270812481241ecaa5183e025c51d40119c8e3acc008479188523d5a3c6c6c71b2519c633786710bee12523c3c1dd03491dde3858a8289a31c2c5dd444f889e016c2684759a43a1c1234ec40d1de512762d5870119124824940936f158a12721cfccef142a286c5088a1314320e7c50b4697abbe1c120dbcb6910d606da1bfc37f0abe158c6024673978a157c5e7465b8e0e35822f9c1890b11178e3ea963684171a1410587048b3b516406e86668aeb0ed42978666851735bc23793ae81bb0374145852f83ba0ed2295c52b257e540a28cd5471d9914262f885058d2e4c6433944df972e09cc55744cb839602cc0659130851f17dc14783be85ef0bdc23a846b08c241fa17bc2f708da118c83d44b5ac420aea24dc49b1882108c2138c2a893710942138c1e8927232c139893887a30c7c49e828f07a111a6aa6866c882b30cc62043d18da224f41dfc48f0ce50e3e2148c4680334cc400c4321864235621b2c5f106c90d5e6a38d5908be391c0088357035e3ac21b2d2ff0a0a00ea1adc46f08ca41221abcec108be3b0a038c037088d006600c8393269a01c200cc139003101c600c813900e10066291801886a7191c55743258d062372190c20704920e3a168d5e50c4a570a166c2cd1b8d09566bf846f08b63602100c5a921c1047e83084a71d1501d608c89752409006608f83bf0726080412a8075040201c4098813d072600649d5868304ca02446bd883d032e55fa100c39300320efc03a82010eb20f5486c8323064204f49d583fd0d5e55f4132420187260efc03893ab07fa018409886af04ca02440fe931b1af625e46d48493255d01d603a95d707261d641908201003201d43ac8b230cae0c841ea813d064604644ba8c90859b119480b4253a1a6188c957407587a601d2064cdff08b6382203ac39304a600641df807507fa4c6c06485eb1d564812064c253003201d422080c884cb19bc3388093107903260388061077e0ff498d80c923a235f2064c3430dba5954064924d1a51098620a861c84a70efc1c983fd26360064591823d8cae08c634995c2819317c449985e3082a19ca038c393077e2f8200cc07129e60e4c1df835b07260efc1fe80192bae2e2403892bd0d5e219a00cc393077e0ff41c983bf0032449c1a683230a3100660988265072600640b5879080330d0c1df8071060243ac00c806106160bf4946826122da1abc1c9869f07da08c486990bf257a168411e825301922fb45428b7114422fa413981891b21094e12982cd1f6a03cc25f8352859b) (q (ReplayFast.packedGroup 6 0x46418490ed293e3d6c6ef805902ea496c6cb8075019a0ef4144421f8e0e2bf20dbce2f0263050452e821f071204c41c08abc8263087c0a08349057a06dc1c4821f06de05041c08abb13ba04c49d58a4c826305041c088ed012e05041c0933107a62afc55a827302621e4c3f994ab157104c609882a487130dec10fd3f9043d0af652e9401057a06da1a7c12523aa4dcc37742bd857a4cb418083d32af9087e52e8141026a1c1c10f8b47158e2804120c1250d7a089c37788550f3e1fc41204227968e158c59d421f94ba1c1c10f81b7028204d436c86e1044e2bf460e834f07821f3c61d89390bd2186420d949f070a1bbc42a87dd095202541e98d22870b4cc41bf434f9472310c5519441012e08543d18795054a09cc1e98b8a844f1b8452e8707028204d41a78af5044e2bc4377842310aa1fc406294ab160e37a4581434f836e087c383834f0dc204d4a6c87a710be1bbc2b18c17036e1c1c1a781350dc253643d3885f0dde1e7488585630ab62fbc32a8c0d07a613cc84e818916f90d5e2798222869f050409a89ef069e276417b856314550d3e37086d907821f3c51f81350bd21864515841b0ac60d3638f86ee86931c1c194c38106f62b1a111c1252996536210fcf1502322974876949f05a217ac0db81410db2088cb1b8c91043e5802192c8590d2632446569380863b331c3d142f78dc2562ca2042bd8d0a570a157c3c124010aa6580818913d10a5618b8b188483235419b9361168d08ae2ad8654844f22fc57e4225a946501210fd58107a60cba04ec0ed013906ee37f82c2836f05b478a82d107d6088a0b5c1190d0a21e40b541a18dca1c2438381530ac62f120c0c62321624aba0b5d2af0d6a50e49c041418dca00c209ec563018904d631d8f15016d04c612c82a2821716842cc4101aafa3fea068cc1f012e2a92061c1d9037500ce0e281cb00ba132a018c0a1201e02841f0803101ae0284018831d07d258e4061929b028204f415493390dba21645f586eb0ba6396401980c72176113a061cac5006258e40618ccf01420f9c98c8f4d063a0e241f484e30342083c34583d70dba2974286945b0b3a007c09e805700ba01944f190bf0dfe53cc9fd85dd21b605a41ab855b111e03445208a3b148a531c51a40d18e121b9c1cf40c3958a02841c4906f0dfe177401896390dba028418e838907ae53cc0618ea702820d3c1f483e72672127442c87db0ef605a434592db024216d434f8355066205ac0ba836d04aa1ad4447828b0c420c1c36a80e509de03441f8870d0f5a0e12068c709231a042408580d1020233647af845f1eb9040610b94cd222a29a2068c1b72236392a061c5f1064a189c2904031814200c41b0815f010342cc2e38573190900c656286dd01a200c411380a125360c740a08beb1cb2087c04080c3002a04c411282948187028494d8131044a087c1e283d7063a1b746be83e72ad20af44e58c1103ad02060688031044e195a018c0a1063a034436e80310102030c0a08131027a0abc8e840c3806202840688015018502060688031002a028412083d706120c741f486dd0c421b54040852f01860d2442c909f01c658fc08040c387120f5c388817a81030e241eb81410e2215e40c0403181420f5c1c4831d07d2069406883e7263200c40a0836d02ce05ac36e832912120c240a9808112da08ac38580c28103503c115403181420e2419480d1063a1b740188081055e333c2868135003e167209ac0311afa02841eb80d107120c7436e832901020abc667850d135a0174a2d89a5162e0f9c98c83e9034a21643ed8134855f17a42f78612810302841c4831d069a1bfc01885790a5500c606880a1063a02041578031003e14bca4d92d8855f195c36e80a1063a0e24194834d0dfe03441f99247276a054638185d8826b0c240a983571842334c4b6408181420e2418e83d70612034436e81510062007c06380d512664b6430881350fb6020485d83ef110505460508389063a0d3437f80d11246342c32b40d1958a02841c4906f078a03447f586dd063a3a9c0a081310c1e0f5c184865705ee02340138151118a232c15788b085ef028475381410dba0c741a781310c1e195c42c89cb0d3a05a43ed82f702ea0ae2068c6dd01420c741c48ea7028204c483783c50c1e0f5c1b681670612195c068460f8bd22b1444345ef8c1e1a722d3c7090e0e1f8215ec08d018e2c3a069c091011a031c06982bc8b3b1b748f74575856a029c4ce452f805e00cc28645218d164ce459a8638889f266c0b444158bee1a1434b92208817426c9bd855681434cc405040dd894e128473340a181420f4c56280dc8473113c11c43fb8dba1f3a1dcc68512750d168f28be523ca105213fcc2b18b211fc63142238bd61a4c48740dd81420fec06e41d7826204f401d40dd814210ac05092cb01ba0d1405080dd0dba0c7c11181d7077209fc2ba95e5259604c409e803b1396491ca7841d78dba089c2f481d72a6e221a111c0a101ba4b2c1118345a6720f94375422381420374405816d063e0d1411c82250526102c335822304720c7c965885907ca0f8c07180e5288e083c36e833102d2081442887db1f7e3bbc34c8e91008e06cc868869a8817028406e831f068a195a1a8cb2f194d088e18f83b925961b744de83510816229a06ec0a1063e0ee4111857501ba) (ReplayFast.packedGroup 6 0x1c7c03a82ab06f2259c60a437980ea1c7c15584e314322b841bc852b94ba2f04574834e89c71c2453286e500621c7c03a82ab14322b8427180b707022f043438ba689c71c7c03a82ab182a0c0e34290b28557050438f830309c60aaa181ca5d0e120aac3c8871f0dca00c437681430dca554c2348ac526620cfca618ca507c20c0a285c3e90b361c142e583de89fb10a428b42ab94ba0aac3c881430e3e01d4372870914222ebc018869715b112761f48b6286bb085c15242ab8dca00c415583e10f210aae52e87090556142c3c881430e3e127418b835d1786286c2ff8429024a2fd45ea449d96d628145b285e1085204941b442ab8e12142c47685e10f221c7c46d89e11596127456d852b14a21c1c57283e914ca13f4644881d15ba2b7ca0982aa8a572b2c53284fd15ba2b7c7f08954893b23b40a19695104a442c2ff849c8a171c2428544fd8db613f2285c6590f22050c38f80750a561c1c6d087e10432142c32c8da10d02196a295c71f079623bc295450b8a16092a295c71f0f22050c383886b043214ac3e8824a8a572d94214852a90d727845288ae5042e025c43c8685041602d464747e195ca1a061f486850d0114ae5658a690a5628123c8c71f0dca1e4405092188f231c243c847dd8afe42c23c8c7910e3e05b438387ad17711e4638487908fab202c47047918f22191403a87d5043217dc3d1882b0a16182a3eac71f02da1b94018870715ca1eb634290b30f573d34af283b88f231c7c0b686e500620e6c55b8219163a10941928ff48ef71ddc90c4415882a560a3bbc6e501411c7e1eb871e8e230e04388471f8dca028406c870d06911c461bd8ac28e1b1a2c42c933907a61734b4987fa82a34cbc0a846e78bf6142a191d4c1064517de1b98e9489ff0dc474a43bf8bee0efa0f8c4ff03e11a6e1cb80308cd71a0c3d54621878e52f21fac0f71d790be699f8b9e85a7138c8cc424981220f3c11a40d987ae01d46d982d30c420f6c12480751b660b4c6fe83f50e0a0be442c83d307b60f0c4bf808d01b10be6499963505f10fd603a8db305a60f0c12493671bfa21644bf42f78b9a46da124c6e500ea36cc16982f70cd60f4cb5583db078616b40c0864b2b5a37948db85cb07ea03f403992932ae6195c01a961b049119ae03a8db311fe0b4a17bc0751b660b4c17b86218e0646da17bd33707b621643fd42d387ae19ac03a82d307a6188438382f70dce299434d885527d20a547528c50852b0864b27829511591a6e10c88270f3e329c34d46e784321b94018849110aa4fa4113964f188630b44738b9885ef0bdc33582d307a6188438382190dca00c4100849110aa4fa43498699840242cc34c917f0f3a1ebc78691f8892308643cf849122fe3a5458a469b9d2a14fa310c3d305a619ac37280310c4219dc38386bd15ea27bc569869311da17842fe8a650b462c0c1558b068bfb1b9401885fc8c430b4c33582f70dca00c485994890e0e2c0c57a8a1d04022bf2169c66b00ea1884169870714861c0ca2f8c3f0d2f05a4343c563069d0b4e03a866b0c420f4c859870705a6290c626896b14ba30fa335c5b705ed0e160c48ad285ef0f4c335868700ea0bdc10c87070d7a0e142d48a650d2e181442a91e927d11a5e5378aa71d4a447a1c2c2f70e0e086434b860510aa0e149f44699971e157c5c54697953629bc4738aa28d0f19ac17b8a5d0dca00c438386bd15ea17f657e88bf0bf90bde1eb80750cd6188417b86e500620f4c1698707155a31846148a4316b23274a208273012e4762335c3d707a6167c42c868b0c1f0f6c3fd460d8abe13c430642f787ae01d430786210cd616a43838075155a2d648f482f68cd70f5c34990b30e0e2d645568e3705ed188637280310e0e2c2a307c68521660f4c41b45ef84d63bf424a45d38cee4f32100c6db0401169e10c8a588a5704949ed451fa6a64eca285c42502d110de1658ff887eb0e7c1e783c4849333c467f824919050ae6b4d936e82030ae40bc8e6e81a715cc2eb4075828204049fc84690bd2142c30c807502024fe406983f5196e1b6492b8437132e146c28f823f064e521442c85d70e0606d21d3c3a70abe54f2285d3f90202050423493f90a160404295859d8dca1c2474c856102a514ae9fc8101028204d49f488550f3e16743838709150214ac32d459d87c201d2285d3f90202050423483f587ea4fe408080750ab6142ca0743f5820204d49fc93e910aa1fc42d388ff07e914aeaa88ae487eb4fe4080814108d24fe4080852b281e0fd22c7c70b28050fd69fc8101028204d41fa452ba7f204040a08075026a0fd42ad850b8b8e42cc65f94210c464b0221fc9750a15066e21b843f269e0c9c0cd89831971148607691ce89c70e0caca44cb87060e0446d449d95b23f84a508ade88d31c1c227c70907022b921fac70718421c245e2834f15c90fce2c7866c87e3247433643ef8e0e0dfa1e2d573198606021cfc5ad07861a1a1c4d53722a10b460ba8d96830316b47298acc82030f5c03ac14100ea04041a4416b8bd606049d34131a6760dfa080c13102025a24925816b02d904060989521280204c436c9525169a0f0c0b68f15023217ac234810110f255ba15ec55b26760fd20dbc70715e901d609880751c5e05b203ac13114fe0af40db86e5028204c49cd85ad0db216f41cd8f1505a2)))) (q (q (ReplayFast.packedGroup 6 0x5132140c5af096508fe1f0820a82af0f5c0ab4199814a12220abc6e5006217ec0ab823f0ae653241178198847f1b940188a5d08d217ec0b4815702861b94aaa955311a2329410fc3e1106d055e0a0815684271e2485d8059097507160f885af0389071e3c484ba82af0f5c0ab94f308d1071648a9471047e32a20ccccf50555055e0ab86e50bf6035c32b41578dca00c437285fb06de055c1e083fd0602195a0abc1430dca555452e955308d25664468849d194904062d783bf0866123c15884b8815704e40b680a10b66040405580ad02ae450402692a482af02ac0808541014102ae080813902da02842fd80ab027205b447b8100815746dc53f88bb0b660ef4a9281990156055c3648287014a079423341018142040405683c9027205b42fd80a902ad040667a86450bf61b9432b8169027205b42bc88990ae6028408081c5078e02ac1e884570c410716050813902da17ec0b486e50cae19142b981010af20e6c0e283bd11690716055815722f61e2433e41578b66431c25d837924d504060ab90d3020105ee05683c90b661acc3e692e9038e09f4140810f061e22e49b684ba8273028409783230bf6028409783c302720e4c91880ab25d24952097c21f04260dbc09793ab069104be0e2821306de02841e185ad266e01cc6f2857305a20e1c182839f25e207740bd88eb025e0c6a1c3c34904250c6e1e985c12ae5071652e83868333066409781c48427028459c8212850f1c643378287007502ae09b80aa8427028410985b3070e02b4b0391b703be0c6c24484e303010e1e05085fb070e4c4c8db85c30b9617340c080a515d90e1e8db85cb15da029489595a5218e0de6031848f088d0c6e2d980ad2c0e164c8634213814229fc05085fb1bca156c06c85ad0786340c11981fd07a6084c10785fb27d2472c42a88270f3e0c6c8bf860b1caa05a218dd65311d90af601c93d885534ab41e74295878a0e7a109c5fb0b6e054611780d8814302843bd8777042606dc050836f02a1084e1a480a082a316ac45d94372b7e172c31681510ff5028637280a10425089e20d86068427087c14a8227036e084c0b682a9184216ac15e91190752594a154c295044e084c0db82a90b560af488c838707950af63848707178a0d3c2ad94308553089c1098c20852b089c1098e78844f084c3d6816c8427084c10fc643043b17ec0b442138dca02840db821f0b5e1b6c870821f036e084c532822728ae0872113c6df0dc2167c531421d8e0e087c15e81b7042616bc36d82a90529084e10f81b728ae06dc15e821f14ca17ec0b48707044e52242d786db0bc2127c15488f314b22c0ca2588f115a64fa48e582730636215410e8213109220cc27b84f909ea197c3ec928885531c0467a855b0dde2154512867707ee1ad2113d489149a2afc2b085fc843f0f4c15482bd043e0de4b2781b703aa25941a78707044d0de610f82a9057a593c0db81d50e0e280210fc2a9036e0af42f0837903aa222410f86e10e0e2b4c2488b0286f306dc0ea8707158d0aa615482bd2c9e06dc1bc946704360c5c6538b1528490de6466837885530af42f081b7111214fca4486810baa0aa45298acf15f22bec18d818909ea1a5a154c5e105520c6c527863d15a10aa63068ad114aa2c0415484f30d2f1b1c7214681a912293455e8abf0c7b157c2fec6ef177a215229fd48913be27744f389e909230c6c30642bd836e14fc15e86db0b5e438215ec3d30a7e0af424881b70b561c1c0ea8c43148e2e644b5834f1e6e3142248c3d3036e2284444870706fe4fa4248885489c716ac44c90e10d92138a15ec53f11da228415e453f836e192429f459f843621fa29fc53f036e167c2fe863d0b56156c99d8a9e8c7b1c1c551834f13b117f60db85ab0c0a1c1c42a86bd0dde04c62ad81308b3f14fc15ec1b70b3e16ac15e459f8bf61c1c9f48afd10aa3df40b4453f87a606dc2d585fd0bba156c2cf88ed0a7e1b8437788550f3e1814a6c8aa08b3f167c17e81b68bfb06dc2cf85fb02d20bf44768a3713ae28242138a8685fb50dc2d58685265a56fc2e5890505fa038a2f7c7bd2369138e1418efd25ea0f3a1bcc9cd069e29820dbc5fb0dca00c40db413d884e04f2115c31f05064acc2f789b3006e068a0dbc37909c606dc11585fd0d0218f4155820f16820c5438388ad18591a062fe81b7045618f4155820f0e0e28cc3498cad07a630948be8b848c7b0dd45a041b7845639cc11581b70bfb0aac2db822e84571c246d9822b09c70aac11782418faa05b2115c22b055608bc2db8348845708ac2fe82ab09c609022ffc3171c590906155820f0e0e08bc2db86bd04820c54a1388ad0f461e9c415885f0c161bbc2148c430d26202c34c424184822d1a2fec2ab045e080438385b70d7a17f2295ca65289508ae11583798c8605a2115c22b14ba0aac107852b06ea27ec21493310c1627f41bc882c8a570aac107852b0bfe27d2295c52b0bff509c3d1882b0dce182a295c9fb0852092c1e989f2845708ac31e8dd313dd08ae4ee89e106f608aa1bcc7f704e908ae4ee86e10556083c1bc88ed194e20ac42d86ef09c6279c115896313d50de64ee86e106f20aac271c201045d0de64f38a1d0e0e27a418189ee85571b94018870905561c7c03a8ae106f20e040a1871f09c601d4155852b14310fc636783f086f3) (q (ReplayFast.packedGroup 6 0xc723e8ca270d0a24123e6c6090f231fdc56b477b85324a7a16ec27105ba16223bbc01f1c711cd607791448e3f184422047198e4e35aa376ca03024a2d221e8c12507a11ba698b906d0a423a2a373c381157d1b1e1b9837b16091ace2c995de899f06c40238107010e01bc26782cb0e7e1cec3a8872f031e026c2bf849f09291a6620392248d2f06bc74543a98752296a340c22f19e2197e32a96110432296a32ad611155d10d6372843500e9181e383813083170f0cace417182e2006410e818b06af007c1c08606831708740b88019031508761b7887c82e305c4385813082e3007c5ff836f10fa2eb2098c1311456197c0b486d90c96054a098c65f026200c4578413182e216a410e86db0d32197c60d8a65046e054c098879d0f4e442c42f93e90ab61954a2f8c0d0b6a13d42c281890d0104c632f8699183606ac09881530556083c8bf83d316f9087632f8c1b035604c4155820f02862ceca0687a30fbe05a431d80b7244a106c2f581710db62fbc2d4815321c24d04547883f0a0905c632f8c1b035604c4155820f0d322fec092833d0f4a1fdc71d823702e218ec0a180b7167605a42f592251d56106c92c835682e3197c60d81ab02620aac1078699069e156c32a8c0d02a60f4c34b4131843a304c36c86990356197c35985eb026216bc21c92b702e2083c606815326821a5a098c6b3043a304c32f8c1b17f616ac098863b028604d49128b3b041e106c18a86e9029904c634c865f18362fec098834e8d671a6432f8c1b016e1acc5fd834f11120dfa359c65f182e087460986d90d3206ac2d7801d0242054c8709341151e2df4352c2730d3b4e648c146998cbe306c00f837516751a5e8be8b7c86af0d5c6064681a6822df2171c5e90ca651c47c880e105c611649a8467d8af614fa337c3bb11dd197e0b4862d8ca6517211bc23702d1185e1788620846f185c3458c05046e0f5c41a42378cbe2a2431e8c050c5a08dc603870b1746006457586f506de0bc430b8693180618841e98b74846f18f411b462d8c7a18b4602465f8c7a301432f862d8ca618b232fc5e90c2e184cacf91b31a49191610c94950f261e8441494730d861a9230bc6170c7b58e40b44617980a05a430b862d8e0e301a310c2151a890f7e42c83e907bd183600f8607967a0dcc57945fd803e48622e0c01f28fd169e0ff8c868b3f04342068a0e8a833a04570821514f914fe32986f2848f091c6ef44f9827205b227bc54d21b509ae95986d104d5040611085af0202281c4c444dd80622b2215bc2b708b107ce25390b903e5132e25f84a110c512e62a992f0875f0ebc97d44938e961f1c29d84cd1b6a1ff2234c95b21a9057e0af8e89179d115e349893a8867256cb0d438781c246e2038c02100e1057e17a8e8e810313748b8401f8d36007c1eb8b570101055e24989c48103132cb4e88fa803f007c5ab8030803f0dbc00f857302be171c04095dd2259007e00f8b5707ae0f14b1c8b5707ae11a41c38157089e12e4233855d09e20fa41f38ac510b2115c07184330b56029c2ec90c7217e16d423e841b221d12e600f8b5707ae0f140ab8579087610ca1e2c2070789124636c90ac88d35554aac4467aaa654e222bc28f2b25113e227919c87ef00446ed845d1a8d0326064846508de41f216dc6cf24ae0b6a1c1cc15120d055e00f83d702ae081cb1c815707ae11a2147c3832b21055e1fb86d907ae119c2d68b57237e29fcaac953902ae0b4c14791b711fe08fc1c385b52b263294a55910d26bd0a3e5ab83d7233a115c0abc4670b5a46fc53f83f71c222b1414783e907ce21640ab80e2827716b409d84392ac5119e1fb963908cd0896a5584230449119e1eb83f716ae46741f083cb1c22115e16984e1070d0fde1eb801f16ae0f12147cac528da1b6428585eb051e0294921912b064e1a7436a811d21e50f16586837d17bd0e1eacc8af306fa2eb2103c38307022b820e2d4530ca24fe4692806514e9055e0528340815325d425b401f96ae00c45ab81570bf602a4047801f005e023447d8d4104320df44af9337114a081c52e814481530fa45ab8157038a16b48df80a9160a0e1c1fb8456870f17ec0b4864714b629fc10b8b1f15fd02a60e285ad237e0f5c1f48b5702ae17ec1c380a92a720f141fbcc8907ce0f8447f892c878b2d5caab85fb02d208141bc4387838a0f5c2d691bf16ae555c2fd816902ae08641fb8a7f11fe54e4a7c84270aba53841c38b1e838b0fa45ab8157038a0f142338c89091f2074244c68b0d69119e0ab8b57038a115e1eb950c878b17ec0b4864714b6085c52e8aff163e4cc458241c58bf605a45ab815707ae467c1e281c514ba1274a9c8ca512ce4cc41439556838b055c5ab83d70bf605a410281c52a720494213821907a107160ab8b5707ae54bc2fd865702d20714219c4e105a50716532857903890f160ab8b5707ae17ec0b48219078a0fdc52e9539024a109c9fe942f26624ecc1c3c38719490f3e18483ce87ef17ec117821906120d141e743d1a7fa182a1e7c2050cae3fc21e3c5fb0c8e05a21c3c63b1e9a0e1cb1143c586fa2a0a1dfca49024a31121d4caa5024a276a1c9c69311b90e1e869937c86f3086458f4349842e169a12cc219042e295a123c2471a961cd46d7424784b2091c12f8dc486470624584431b83124602143c4f10aba) (ReplayFast.packedGroup 6 0x3d8c255d603203111b607280cb1daa026c6fd88488617130425384e484c300a423180e501f603f46e3900d04c2405402f846d048e01f41348041203e3b4c292871f014e0c2a236c029202e130423180e50e561fb423684ea890f14c42a488451e2511b600680fd201a0d4635381f284c303ec6e390170982039493440f581ea07ce3819020817f03f44bb409fa03212fc2724029801a33e406786a8801b40740069017005239ac7cb80bf010a01bc261846301ca033c0e9809f07ea05248b4873b0fc607ac3c284e51b8e127c25184a701fe406480a900d00b21aac441901e813f02fc261846303e6371c07f900d058e402c13087e70fca45943eb872f013e406420284a32b9a1a34240853b1ec615fc78983b10351027e07280cd0cd20b7c6ae8fd103fa4a342838293076212ac04f42df893e129c89984092029098623180e519f2139466a849f0946407c130901883e7074c261846301ca033c0f587e71036139424f84a3094e406480a8581270102fe261846301ca408405f900d01fe371c0f9901909460b7c27241f383e6408216fc1eb0fcd07ce05f900d1f2e074c07f8dc70986118c07280cf03e640540f587e7103613942dd849f04cf15fc9c041eb88c61c6205fc08500de118c16586a707ea3e5a014c00d202e01bc80e846301fa40347cb80bf2032022c014902105961a9c1fa4029a03210147cb80fd201a03ec6e3806f203a118c33b802903d64052014c045099612843f387e50052099c12d87c30fae0b1c21783511be507ae80c8f9703a603f480680fb1b8e07ac80582c70e3907ae02f80fd01f6091c1588d7b0c2225da05fcf9703a603f4806806f0986118c07280bf0e461cac39387c70fda401c0f584e501f2402c1ff849f2266408205fcf9703a603f4806806f0986118c0728cf9017e139466a80f9093e407c81082612016401c16f916503d50986130913285bf3e5c07d8dc708c60024b3e41eb81f6210c6e340bf9f2e03ec6e3846301ca1d0c07e900d019e33e416582c72042402c33480bf26de125a05fc0fd201a0b1c80582cb204203ec16f400da03a00340f59019081e02fc73580fb01fa403416582c72042402c89982df814e0b7c12340bfa03a130c23180bf0e621cdc39387ed0b72403407f883e817f407400681eb2032103c06380bf1b8e03fc8068f9705960b1c810900b226619a424f90e51aba3b542d28fd11da658940fe8cea817f07ac80c80bf0986118c072846d0e461cac40c87ed09ca127c24345818afe16ea255c1af1ec511b62318d6a83d7130c231846d0fce1f9439387d70e5e07ac80680fd01fe20fc73541eb99f20b2c1639021201612ac73584a31aba3f440fe81eb202a019441088331f2d07ae6ad916f0afe16040d581eb1ec520860638407007618a4a9b44ab81f6371c2558269203d12ae311902088db118c07284e5094639ac07e900d059611b2006d01d0986118c0068e6b01f603f480684ab1b8e3e5c23180e50e8701a43f387e30e4e0524001807c8b73118c255c0f908d9003680e84c308c603940678085001a3c4c03581d910461d0c3f1882109ca127c25384a3202a4064858857f0b7214c493f400d801a3e5a236ccd52042188c80f400d810a40742618463019a11b429884ab0f7a05240348001001a371c07f900d21a64064251852109060a4c14d82970cb23f44946900a8957118c07287e309ca128c23ad0d3203111b680e81d3010a130c23180e508da208ca6f87e30afe139424f84a3113111b623184ab12d1118e2368463203611dc6e380ff201a118480b8475203e11ac80a862320420b2c26280cf080e11642988f9701f639ac04286a701ca032c9298f1300d607448d6888f228a128c424ced30a87043c80c446d88c6406c230901708ea407c311870488c7033c67c84631092407c23c846d1b8e405407f80fb24fe47f48068e6b1f2e14c42a58543203a1aac0e98f1300d6229416582c72042402c92683ad109d2296261808501ca46b4a6f849f094615fc44cd0b12031213e163900b0d26213a424c4630c4640844248704911f06cc8a18b3e9093131423180e523fa592480a901908de022c2508dc701fe03ec0b78f97201a39ac789887f059601ac0e8916a88c70394166901701fe03ec03784c108b6118c8068e6b1f2e405480f8085106a1cbc3a790210596223a3a7c74f1091223e39d81d1110f05bc789474f81fe403407d8e6b00b23e5c41a872d0f06221c39b87ed098203940e984e90d3e1d3a443c0cf093e128c80c8883881244cc24b84452016196430892f31fa120d602c887f093e128c80c8409106a110c2928ed290ff3b540ba8ed28e9f016407d8e6b1f2e03fc806874f203210240ba816f1da63c4c08288350e6245643fe8848906b20d406d86111fa11d3e260806f01f639ac2518f9701fe4034072887f1fa201246ae829b0e661cdc3a787710fda430c17681ee90ff18440ba816f0cae3b4c789857b0366011c76a8105287e1cc415e8749246d21e66bd900a821f06ac0d78f63021e3692435d0cb1ec52126381901c907f35ac6e34835888a2d1424f88339daa3b4a416c4c101e613943f391650e4e49c2388c01f025e1c421b1c2f1042e19041b14825845e0c247f847fb8e1631523f0d24916250bee489879d22161ebc94382fb251d1f66279812528510c761789441042a))) (q (ReplayFast.packedGroup 6 0xa625380292029004e000901d1f2e130c23180e5008e06cc0099015005253d404d4029801a033c24f84a327024062006c0030afe003400086d30215003600681ab2242000a006c00d1f2d004e25394f522dd0036000901d03a603940f48001203a074c26188bc800f20642dd4001800603940068f9700a2000480a810f1b8e59b4394877103d2000480a8463021e371cb36872b0fda001c73580fd031e4032003c001202a043c6e3966d0e461ef40038f970006032c0d780291ec6406408d81a30afe356a003c001202a118c0d580070356000480a8003001a3e5c02880e51b8e47d4b36400781fe03ec8068e6b094e45bc39b87ed1c0e07ca000c003001a3e5c02880e50026371c07f80fb00b2403473580850002406c8fe901700de1304003804902ea3b4c0e08047017a02643968117104501267cb80131b8e016407d8e6b0002406c00391fd01fe403400680030da2039406580cd1c2e44847898f63031a20d431a40078006032c0d581af03663d8c769925f0a4a482a000c0131b8e03ec73580ff201a000c0068f9700a2118c07280cb009206ac0d780291ec6406405e8929097e14841ce83b30002001c7bf900a8093004c6e380fb1cd6000c0068f9700a257a43ba87ed017e01242038409202e40642518d4e817f3e5c001800d00a257a43b6872f0026371c07d8e6b01fe40340729177013602fc2518409203101460e88e171e25012607d8e6b00061b4c0638cf90092011c7e88ed302222c5a009c07901f2004c0c1402983660422009cf9701f23c4c0e8807900d2000c07291fd202e13040f580fd00be40340098727200e402c10480290116021c80c8f6302360142014c0791f2e47f480b81eb01fa403403480f91e260744260805f00261c9c07a401380f2000c23180e500fa091c009804103fe184401440f9801a385c00140bf80060334063829305360a5c7e8900b03fe01941968288817b000c36886d3019a33e41498297017d0036298800d202a03e46e3966d0e461f1c3a58c81202e154c05e8f1281f3003480a85310006118c07280cb01fe03ec07c900d1cd63e5c80b85470aa6406c78981d1111e3b4c02a81450e621ccc8ac88070ee233ec2b288951ec6143c0d5925f241505168b79251035606bc14b8f6320160ec46b340f9801a405407d8e6b0096129c2988c810f921f5c397830a817f173c80540139b8e118c6b580bf1cd5003600684c503e5003629880f92036151c2a48f130026371c0068f968027405c23180e501fe40347cb81d10026045e16581f281f303e4087c46301fe40343818cc1204103e6298800308c6032c6e38f9701f23c4c1b381170aa647cc80b806323821dc440485670aca1b94287810f039e3d8c9bf83ae821f57a40d58031028903e67cb80e503a202f43aa91590fda1dbc8e989d4817b14c40018cfb23ba3d8a014c23306863b4a006c547090e405a001c00d021e39ac0f6901504c2000c67c84c5098212fc810901720321534256935c8007043c7358029203602f46e380fd201a003400183512011000e130853103da40547cb80bd1b8e00340638cf90082010c7698fd10006408407c9017108a3c4c2a7859e81f3043c73580fd017a188c4bb4003800a002400182610a62043c7358f9701fa40340068463059603e443687e71e2645942a98451202d09860f690150052406c05e8dc7021e39ac7cb80fd201a01a4006846301ca032c0638cf904c2405c260828d20420b2c35380f902aa40243f18f130006010402188231da63f440e7810d1ec61034507859102b50a36381800c84c307b480a80cf24fd07b605e8dc7021e39ac07e900d001a118cb36872b0fda063e07c81f2821f3e5c05e8dc7007e0034231967d0e4a1ca4395872f0ee21fb46808f63021e40540c7849f094612aa0c7c46301ca032c76a809b09ca3b4c25f8542821f02f46e3803f08c659f439587ed0e4a1cbc00680cb094e45bc2658ed5109104260878ed2817b003423180e5019603ec7358f970212405425380bd035606cc0d78ed31ec6043c33390190afe12fc2f78d5a817b03ec7358109202a129c7cb846301ca45bc39987370ee21fb405e84e48213042480b80ff201a003423180cf19f2101c22c84f70a9a407c92686ab0d6e04c2084c0fb1cd602147cb80ff201a00a480d800d01ca098480a84cf093e128c80c84092c021acc2bf8f63035e073c0f6828d031e3b4c084846c83db1304037875d0ea21d5c3f6873f0ed631ac17681ec899f13047cb80fb1cd600a480d800d08c6353c3f387e522ca1f5c3978ed51da60c2c00484510a6e11b60b38f12861703ec7358f971daa3b4c07280cb013611b40d581af0afe0b7e3338f6284c33e5c07d8e6b094e353c3f391650f86573cae48f1302ce3b4a014c00d04c239ac1858029202a129c7cb80ff201a118c38190210b02381a014c30b1f2e03fc80682611cd602140149017098201bc00680e5019e0164273849f0946406420496010d66110c2bf8f630a4a073c769828d099e1d44810873f05be2bba273c30b01fe40341308e6b0052405c260846301ca16947e88d5d0e6e1fb470384e720421aac3a7901e8b4b0c2c07f900d08c605a4308901f0d561ae409845818fca1cbc43f430b801a00a480b82611f2e07ae7358dc70982118c07281eb0ede1f9c185901509ca340424f84a30a0f) (q (ReplayFast.packedGroup 6 0x35ac087872b09461fb480c80bf21a6405c26084ea81ab371c87b90150d3e03b41668479017a407c80c8b4b250a128ca8f40c380263b4c298854b2d1e3c4a060c0c10002004c06140c18ade4b5205fc4090a62004c76980bf017a59242a5901d1e260764ab5874d21ba1cbc3948d6b1b8e01647cb856f11163b5205fc0bf1b8e15bc06040bf817e3e5c0098ed3036600fa061c4ad24fa381496a40c1a5aa39ac05f8409202e130429880131da60164221849f0182406c7cb8ed52316353a060c0131da605bc7cb8f131daa074407a872c817f1024298901700263b4c23082cd2036016467e856f088639ac7cb816f093e3b54789873122b22cfa05ec001017e02f402d40bf80024074060925b017d030620490d3018242c42bf858d0a62004c76984c301aa030c78940d58026152c08b92bf00b2110a060d0d30a62000424f84ad1cd60304789925b022d03060098ed303b255ac3a6872f1daa3e5a05fcdc721a614c40098ed300823d8c05f849f095a045c73580ed1e2606c406a809a817f434c84190b0817b592423b901a8173154c869409f894a35b204ccd65296247aa048cf1300fb04143fe40638a6614ec443901a804f009c203885908b1012624f84a30886017c735404580263b4c0f181df1e263e5c7b181ad1129009e80a80270092073480a80131da6434c80c84a11f2e35b473582f706d5009e01390151f2e0114024cdc7005211d2022d0d3110e405480c84a1097e022c07b80131da6000403581d11ada39ac046836b035622548a2876d0eea0b143eb87ed01c637cc27484db0cf24082014d66d2352132a013c0131da64054000901b004e3c4c0828f970bb6074434781b3035a39ac7b181df229e1772013cde50bb63e5c80a901b08d6004c7698511030a288c0f180131da600040d981ad1cd63d8c02980b1229e572c25940138002004c0138049202a011480b80291e26043404c92e702ce371c073809f1cd6130c25f808d28c6210480e90190aa6103c60585188053051c03180291b8d018e01380be808b012480a80272036004c22e80630a1e16a42948113008a3c4c29b95f710061f1c3a584932b9a33ec80e886b203101160318049004e357c287901520361174009800126f63e5c7b181671b8e0114077807d0e4a1ca43e087710172340424f809080c7004c00080c100c639aca3180bd1e2604345f58840817b009c80d8049202a117429b8237004e406c29b814700c639ac2268049202a15642df85c902b602f47b140c18002004c2a28e6b00c7009c80d8049202a117400984c1013203b404f84e51b8e1f9c0b391652b9e3c4a024c02700c6030480b80f3009240642c585da81e7030480b802708c2406a060c0630b56149c20395c48093004c0008063228e39ac2d080272036131c0248dc702ce3c4c7cb80e9018206bc7b181dd0ccd012626380130002018c8a38e6b1ad61cac3f680f3009203e427240e7804e406c23b8d6b0e561fb4394877101ce004c27284c3097e407480c90cb028a3d8a031c0270bb9016e92d8dc68093004c0008545004e406c079847700a1009e0098cf9029e012402d901500c61494203802722f6571408885ab1a3a17a497f405b829e05d46e3809f098612fc80e96492031012600080130a8a16ac0a780490ad6149457140498002004c2a285ab029e05d46e38049202a12cc04f84c32c924072024c1570026016c0a78407004e012417441578002004c2a285ab28c633e48ef414f82ea371c80b82cd0982027c80a8525029e127c416414f813e40540798013000249f4ae28e6b081235ac80c872b09464e7a04fc013013259b48d488628027004c73581bf19f23342028c49f095a027a009c1ab002640540288dc71f2e053c01fc0e71ad600fc394901d0ee21e6a0a7c5ad0bba46dc8fe82cc822f371c23b82cd0a96406a060c1d1112a14dc07a876a80a3004c02890148027004c0748f968027004c80d8175035643dc6e34013822e3c4c06080131ec611c46b587290ee205166808f96826f42c42aa40c1822e3c4c0d580c1202e1174253804b021e004a060cf97011e045c789810d009606ac0008cf90182127c04d87330ee207a40e9901d0aa6136425c8e1707ba04dc9238d95069503067cb808f009606ac00084a701361cb439987bd0ee207a406081d3203a13649b589f70e2e4064492913e822f06ac08b873322dd045e0d58771112a3e5a087cd6b01ce48b2085c76b05d607ba084c2c501c503e62518e6a81eb1f1c3a58451002e053a01fc0f7007e35ac39287290e5e1dc404d92851a02127c28340f183a603dc3f387e90e861c9c3b88d6b2c1613b473582eb1fa245b480640d5a4ea33ea05fc079030502f68668c808133000424f84a701231514735405180c6000485d40498226044467c90da804f009c031917b080e110c6668019032e050419986530ca20d14184900c804f018c203844322f6024401780d5004e599c8058ccd08b2407c329801906664b2c1b0816d02ad00a6000921e8027059c6e3400d81da3d1c04d4003894e1f12000c00d1cd603ec6e380fd201a000480e8f9708c60394009900b00060ac4123401380d2074c2618089058e03c41fa877105ea07ba001c003019a08241d68288801b000480e8f9703a6130c23180e5005213943f4877103d2004c7698f97001a032c0d581af05bd) (ReplayFast.packedGroup 6 0x116007804f001633e40228dc713a656b41e48740808b000c80a966d0e521dc4260806f009e3e5c07b809300263b4c000804501c60b140298f630b261acc24c8037004a105c0864053810e073c0d68734809f3e5c07b8003202a40740e9803b03d207bc0d589d31b8e11bc07892ba80771dac01d800f000640543b787272cda371c8b2901d007f018c640403b8a62000c80a800b0f8e1d2c64090170a8e030c80e400fa1a6405a001c0131da6003c0018e6a801f017c00084ad01624ca4204924b0885002e00980f91cd600fc029800f0016405425680ec801700ec00780f91cd600fc029800b1ec6406c0098ed3000202c42569615202a11ac288804f0aca14c4013404f80263b4c08388050e8e023c8f5400f81f239ac01f8053001e407480d80131da6000480b8533009e02c424f84ad202a32043df95c8809f003c80e901b202e14cc0098ed300163d8c08380f91cd606ac04c9015018202f411b400f801e03e4735804f015a004c769901b095a4054288846b2c2a002c7b18a2300263b4c047c1ad1f2d013e0098ed301f239ac00784ad202a127c0058f63020e0004027803b015d013e0098ed320361444027846b00a601746e38fd12cda1c943e0874708620864096400f80263b4c007901509aa002c7b180f91cd6406c047802500a612546e3857f08e2384c7cb408f801e405407c8e6b000202c401dc1ab1f2e004c769901b00163d8c08381cf0d1d003e07c8e6b000233e4994858b215649f2005c0f91cd6024c00980010016407426a859303be038c00781ab2196069401a8021006e41940578cdd04f60eec38b82d71cc63002007d01b01f239ac005901d09aa164c9c1901500263b4c288804f001e3c4c6798f96801f002c80e80f91cd6572cab080f91cd6002c80e8f970b2606a408a84d5270640540ef80010126038c80d8053001e127c01d8cdd050a1c5c132403b88d6004c7698511009e0ffc207842d202e1f0c3f38d4e801f03e47358053001640742c981a9022a13540ef8093000256b424c859b12e1002e07c8e6b203611f40098ed3007e044c7cb81d3022203dc0f4876f0eea45643f695d11e26076c08a800b202a12b405e8861011e024c00080e30076125a005c0f703a607a43ba87ed0ede1d243b5809308fa004c769800108d647ac430800b001e023c0848148822703e4735803f00a6406c261809300263b4c00081ab13a6127c2569015009e1444235811309ca1f9c8b291590f86201c6b295d1085a10c42b490171e260ffc05084d324c20c9c659411381ee3e5a01dc0532b5a00ec17285f88223004c76983ff0812103c80a90170a221174299873c821f144422e8712821b44c4059859b252903e60098ed30007000c7cb40f3a1a603cc86590e3034503ce8698093006a008408e811b0aae0d9466240d580263b4c001c1b3000502fe3c48e6a811f406426b86a3204100fe0098184801b16a4220400381e600344bb800d201a03cc6e3800301f201940098ed3017e041c7b181051e26184401f884b05260a5c43c403f9b8e01940478cf9059a11dc08b84071c9a406c978851b02b1003607980131da602fc0828f130006003406a8293007e0b3408b84072902116201fc0f3007e371a07cc0f3001a091c07c80d59b8e004c76980bf020a3c4c0838f630006003404a884b059a045c203845925e252041c383cd0c560f2485b40bf800600340098ed3008e02fc80d80d5081202f40798dc7021e35ac425849f0e4a1d1c095850f241e03e614980950002091ca47824c81e7039c00140ed88121ce485840bd88c202f480b40d5817e000c0098ed3008e406c80c84a301aa039c6e340d588ee043a05fc00301da004c769804701aa371c05f901909464a140878731059a1d248ac91fd0256407428780c3004d02fe06a8dc7000602fc86982cd007f3e5c01f800281ab156c001841b01da004c76980591f2e05bc78980d5202e03cc80c840903a2011c6b6947b093e2002079c4c100d603b402380850946101404d8e010e621cb43a491590e2a1ef40948b3f0632120c29c853d0bce3afa06acf9702de3c4c0e880131da604348699019094635b2001c0ed202a43dc8b78dc70e661dc4001846b203605bc7cb8017912a3c4a001d01521ee371c0098ed300b6406c001850f08a6405c0868026800745bc398874901da011c00180170255016e8b787310e9203b428891eb002e000a006c0ed00263b4c02380d52036003480a846b0a2245bc0018731002e09da006c0d520361a7c0098ed3008e00040799019094612fc006847700b503ce079840701aa406c34f80131da6011c05e80f9203a130c0069009093e371c85880590e7103e607980d5002602e40bf40f381aa406c34f80131da6011c80b846109820034251901908123e5c26080131da6011c230800d0946406424f80ed18d61fa43b881e91a02074c7b186b32039035634f80ed00263b4c02380d501e614c4086901701f2405405f8f9702de406478984a3167e49d404d40f9898203e2086c0ed00263b4c02385470a96407478980c3020a1d34397874722de026c0959015093e143c02c91f081e71a7c07680131da6011c079901721a6406425184bf2a3e026a079c69f00263b4c02384c101e6405407cc4a708b60032079c0d501cf000492d40d58d3e03b40098ed3008e371c87b901501aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae2138163824a086419e83690f221e920b0d03300e900ae0158b2882b71b2c0da4159a67e1f420abc33106ad053e34f83828297080427141498cb622120a3cac52ae5051638885fc8277007ca484137804e2c4a005c1e3001504be0ee83ae80571a54015408d811a15d2096c5cd0dd504a60b58d7c823b0f2433f411b8dc6052a08bc64311a1044e0928fe4822318f430340138ca60b8c2f695ab002504363238b1e80430f4c0104109843609cc9cc917e820f1c1c0134101803e0dcc5b040f993da45fa07bc21513da51ca078c21905de18142e840ef884a191c10c886f0bed03b638494ea81cf00c41cd40dfa56e01d206ac49f05550346895850a818716ac95240c1879a04e205fc6e30fb1024600f809111d902f606880972cdd02c629d888e815f16a494c4099aaf21852049cf7b0d2e3eda048c37316bd023e07e923a80d31bb4564405383120bea008cddb08d60042028c65f19c9013e37e86cd0769011600f84dc8083213449e403f8b565472013c0271cf1008636c869307b20084b1b4027807e01045698045160e1b6432583d713de2b1c0c4804115a6013c0138afd008a2c1c27988c71cb5013e02488ed00822b4c0228b07007e009c57e8e7900a22b1c02789ef0312014c3d988111c86528452c8af500c70f047084053816e009c57e885727d2158c098405187ae39e2022ce7907a600fc2d08e79055e296402288ed15a609cc02789ef15a6011447685d5007e01d41078af514b2025c152878f0b861ebc3dd8398809f00fc36c864b1cf1011601f86d90b4201148708c34808b39e401f85d500ea1b643e780411ef211f452c85a10bd62bd40138afd0c9627bc70c8b03044a04c2020c3d31cf100fe5858e7907ae04ba013c52b004e168c58340279cf200fc53f82ab13de299458184f50b521b6c0228b0b0082204442b802727d2012600f8328804f00fc31d8027016d010657a804111da42741e9838480831c049a08040808b0f5c0db403f807e2ce473c403f807e2c2c050870907ae2b9201fc13b087216bc37288f5007e04649129563027e04048cd823c80833de4569847d0be500fe01f84390af2357a01fc01d087216bc2bc813f03e210ec01dc4bb015e4fc41404027864a4892010c23111ba58d47f596050a9a06d200bd013026d004e6ab95e7199601948f8400b8a9e57ca003c0070e0e001c60a80071502001c73c85c1000e002c11786050e1221549f4855b001e4cec2ce8672801f16ac2d682aa801731fc003c345045e197c1e7400387a61702000cf9700263b4c000800703a6035407b8e6b00424054007849f24fa06ac0f4876f22b2000c80b800b0121000e06a8e6b00424054000800f093e49f402f80b30792000c80c8407009211142d89200801f0354735801700d2003a00bc00701ee000c80c84c903a6022c00b8149235a1dac8e9401781aa39ac010901500be023400380f70006406426481d30b6a004c0008cf9058a009c789803b001600fc81082cb059e40348058041083a1a7c0d584e929f607a2005d017002e0b34230800a802f000c80c84050e4e459407b80131da61de400b955b1b8d00fe203862309b651bc31480e30a96154429a86d502c605841a3832d03fe0cba01dc0d51cd6008480a805f011a001c07b81d30b6a000c80c80131da600043b787e703d207bc86181ab035a0bb405791471ec6403415682b5022a4dec21f820d0b2d009e00380f703a6009c806803f0d3e0104810803b22b21dbc8e9403b80263b4c0828021202a00ec0034041858a03547358021202a017c0008cf9059e402c98f82ad0962337c186403f80263b4c0828021202a0354735800701ee000c80c84c903a613a43f387eb0fd2456440f8771167e1ff40f48531202e06ac93f841d09b64084492867a804f004c76981050042405400380f70006406426481d3011610dc810802709d21f9c8ac803b967e1ff42988cab202d009e0098ed3020a001c07b81d30d560bb480f81ef0c461dbc80b91590ff9008606a8e6b00064064014800e802f018c003400b82de406a003c003203212fc003901b203a000c80c80131da6000406a80f71cd6023438b90210016371c020802908ee59f480490150e461cac353805f0f061fb4806805101664c7c188829320163f440fb86a08017035405f4007a03a001c00580d5017e0b32005d01d000e405c0019019098e10140098ed30016371c02080ef24cd002e073800a801f1e246e3400ba02a000c80c8007202e131c0098ed301ee128401484e51b8e1f943f4872f0ee23b54735836b035605bc00b40078026151c8fe84d908b210448d780268007000c07c8e6a8007001c2578cf91d26003c0098ed31f2e00847b181ad039e021c001800b0126000401d82c503ca038a01dc4c100de03dc8a24021800e12bc67c81bd00160004049800303be038c2c983e31fbd000e0038003202a116c2608f9701ee127c80e803b03a607a427281ab0fce03c48b2803f1b8d002e0038003202a116c2608f9701ee127c0098ed309aa122c80e803b03a607a427281ab035a1f8c7b1849326f63c4a003cf97000640540098ed3000203dc00580df097a135480e803b03a607a40d581ad13a602c47b18dc7004259b40d187230afe001a005cf970006405400580131da6013c02285310a8e152480b8f130982116c90990df167d) (ReplayFast.packedGroup 6 0x22c4da81390d3623cc00f808701124b741e68930811758e4042808b009e07b409a807301b205040568ac5135223cc0c593e91136156c0cf8161132507b604586d9015a2b1403980870112083cb1c89a90d3607b447983b725ba24c20f6c8f311de33444c9819f1135022e027814101150306027837b1221022e027837b009e007c1c088ce810b01cc0568085158a215434d808b041e1e7c1eb804f02722444a0688e88117203c3d8804f011603040cec3d7027103067e388e88117013c06083b7009e021c04589a3250e263c88c8b390555021634d88550f3e1d841eb963911e624640429441118502160278375010e0214a0688d5041e048403a84911bd6226c94f8992815f003c99d40ad8e0e013a039c04f00e61c1c4ab4073815a013c043808b00e62204b1c894d0d362364057816d120202ac49f819d115e492c4a181f70606500ca22419d810a02247cd91d7299d02be057869b11b202b4b1c894d010e02241f0849d123e07fc45740af8d362364b1c894d00e62204043808b12a208c494588af1072492c40a8943250e07da056c04f003e0dec4804073810e022434d88d9015a02bc039869b11b258e410c894c815f06ac02780a12c722532056c04f003e0dd44804073a5ba0f8448f404f8d3601cc02788d9041224040ce88af010a0224a20821523b101ce039819d015e1c2ca1688c280e702bc0568215042e0e5c03988e8815b0bbc10480ad010e0214044829d0f2e1d9c106929f03da2974485420d85de0214044829d0f1e442c043808b0d362b14472928714ba238a104cb57015d02b605780ad04122d5c43d4209815a0674438804f11021a6c43a81ed86e20c54042808905de0854159419f810e022c042880c833b29740578ac5015a021c0458089033a1d8c3b2875f0f4220c488587af04124a1c2c38589033e16d436084f51f461c144c589270cee15c401f81ed0cca2642104c0af0d362b14056804f11262524472898d024a49cc5ab890c833b1a6c56280ad010e0214104819d1126239494f898c841302b40278087010a220446c929f1285067634d80af015a021c0458b57033a21d4446887b250e20443d084ff112e58e4385889a833b02bc2be8087011606749f18586833b02bc5ab88110f4206740cf890b09fe263cb1c8208833b205c3dc869b158a02bc36b8087010a022494f88cf212e234c1dd909f11be1c2c479819d0bca25ba104c70b1325067e34d88e2833b23ccb1c88e8815f013c4ae820d049a58e44dc804f12ba02b44518087010a15fc0578813102e1e5441887690f724a2c11289c3126e29744cc929f11f210ac11589ab119102b6043808b29de16b4056878f22161ebc5628225135e24dc94383bd26962662056d4ef015a2324027895d010a022417989c72c7226ac4dc40ad958a53bc0568987011602144d7819f10261f7ca9089b9095210944bd40ad841253bc0428089015a12444dc819d135e067c40988312516270c1418c930b79083638589c6833b06745f94209a9de24dca7782250f6e2054126819fa9de02be043808b250e02ba0a5cac5291901ceb1c870b11e5013e9eb80731146013c4e1814b137258e44e3819f119208244cc820d010e0214044929f0eca1e5441886610545082603988a3033e232402789c3029626e436c80870116021404485a90a464d0447c89372cb21ed43ca87df1062082415285010cc5067e0a589b90db2021c04583c10f9e26bc0cf8815047a02be2c48587133213d42da80af133d067e3db8247046d052e02789c3251620e40a588c9078208f4100899882974a2c41d8799010a02241ae404f841a01cc451804f1192021c042808902960edc49b8fa30f6a1edc3ca87df0ece3e6c94f89b91332082420981188297013c464814b00e6228c043808b010a1c043e785a9135e20344cc414b810a022436e86db0dfa1b6447c8999137208f43cb8f9a809f01cc451808501120f041008999047a1edc123893702960a0c11587cf0dba013c64988f9033e21040928cae8457261c4518087011602144d79287102e1da494f88f9045608e42ef85eb041e26e42148eac848f021c04483a4847b01cc4518087011602143b38815253e4a1c47c83fb135d01ce0418087011601cc34d88f9047a270c10094e713321b2412389371f461edc40a9287049b2b144d742479dfa0a0c154423d8d3623e471789b9251620ec3dc8fa3046f0f4c49b4231810a02247bb4073919238bc4dc85ad0786085c118807306de021c04488d70e0223e41178ce125ba33241d88936846338bc4dc88c9042e0f0c042808905ce0a843c9882912f623bc4e08998844b3e8c106c69b11f1082620d808b010a02247cd89b9280a10e44c341ff84364b720fbcac5129107ce177802c83e3050c00f86ef0d7e1aec9b241ed8506246c33883e50e06102c00b826a83d72dec15d41e986462b520f2c335026d078e1a48aac83bf32c438041d983f62de20e7c51f299d0736802845b200506fe10c842906721e8c3d2882b0f9906f62f88623216219b20dbcecb08d63b3a0dac55d281506be0bf818525e21e246ed41a99b3211947c14195a7d221543cf833d0e0e04da09fca5d2cd204fc0ca83d709f104feb1c83ee807716bc0f8801d087204fc6af803a83471a4407182d70d69065e31191fb0e09063e47680b7194d063600f86e7169d)) (q (ReplayFast.packedGroup 6 0x58e40b885db0b92171403e8185030638cc2a98a5d199a0b6203ec5dd265e0b5c07f80ba808b0114b1c817100de01f429892d700922974049407da5ae007cb1c81710ac2157403e404580de4b5c0a2801f008a01f69738b48808b01bc96b8145008a007c5ad8219021a1832037c57d00fa055c1c0837300de18ec00f85790ae62d24057809f06f22d6a04fc07d06e60e042bc857302ae156c049c5e92c721b6400f8b4900da0f4c42c82b701261c0c9da84332c99024ea1b96371686027c5af407d80fa0514b1c804880fb15cc057857900fe01bc2ad836f15fe024cb1c806d00fa16d4a1b963701b2024404fc42308fe021a03ec3d315aa01b402284f500fa39dc90085ad13e1024e31d8657161a4eac32f8b1e80ff007c55c837b0c1901be1b7806f028a027c9d594150c1a197c0498b0d0c8e15e42b9807f15fd024e037814506de027c9d594150cbe183400f837316b6191c049409f80de0dbc37a8171040a051404f8373161a156c2bc857315fe2c142138f7d050e2c7c3e988ed04be11ec2269642813f051400f8b5b008a0864049c5790ae62d2403fcb1f015d01be2b9806e80fb2b541e18e5b03d227c2037c06f003e15e489d961b0f96186a037c01f0db221641e985e914d501b6037869b00da0dec9eb813480df007c03693d716aa0e040a08ac080db007c0368b2506fa1a6c560406d86ee0dcc34d8ade80d711dc23940678b9a176c378945c807f50b400240098e1615f4002853f18ad00165ab806700121a6c583806b0036001461d842707da1b5c5a9945d0c7603bc0b1964f184a28fc62d803f26ea1a4c2f1893a80d7007c1b88b5280cf1c2c004c00500361a6c0048b0718762f5c32382191fee2c7c6244009800a002434d93d715bd002600d863f015a0864213860b105e1e9c2fb93d716ae2c92002c01b00ce18fc0028009072241e43ea870b164a593c5ea4009800a006c033863f0bf61a6c2bb839120f215ec1b78309001209641178fef0e162c9453d8315299e03dc3d1847113fd0016033869b20f20012033c57b14ca1a6c58386f30c760e445a9964f18b6594caf284568037006c31e813080b7007c1ba8b5280ab1c2456f404b8e122f5a01ec0cd019e24b2011c70b17b1006e48188aa80130bc417a8a7a800b1c2c56f40018f123a2c00080c7019a032c06780e501fe411400d807f004605d40b3800505260a6c4c08ffd03fa466c9468d7b0d32075a002c04f1f6e3cc40e8806b1d16348400281ab0126199c079857f20da12fc25180090eda1f9439d93d305da430a004c7d70e5e12040048e22800b07448bb8895000a012c3b7906122b232ec93f4023800201fc00d8fb701fe039406687891d163bac01182e122921ccc3b8803d112a3cc201ece8b1dd64524399877102de41c4af481d320ea494c05c906108d61ba200dd069000213047db80ff208a0394066878900fe006c8388461007a059c798853702aa074407a810a807b3edc8228e8b1dd6008c17091490e661cdc3b887ed00ce0bd4635401b809e000403f84c100de3edc07f904501ca03343c48e8b02de05d47988eeb03a2006c83a802322921cb44118703059641da011d0451d160a4c14d89811ffa07f411690652631006e0e880b08003013c3c48e8b2176457c92d80551ffa4184775805b20ea000483484cd00fa1cc43b7801b20e205bc7988f051f6e0b84082853b01d2036c8a481e722ae411414983ed058a0c1a00dc401021d000602d90752176015401e925b22be1e2400d802303560002011d0611dd641c42888e8b1f6e0b840e98d6d22ee027c24f80d5052641b485886f90f1620f200dc05b20ea42ec02a8eeb24b6418401280230f123a2c170857308b2434c070906d1b4e3dea000c04f00b641d485d80551dd6496c830915f1ffa00f401287891d16047c22c80eb0a62000403681f502ba41c40b78f311e0a3edc0828b3f00361d3439787471daa1084095415d9ffa3a2c0008245208a41d42ad8fb702fe074c0ae917710ca563202dd0bb00aa009402d906923f6154c22a405b8f1242ec02a805b05c23baa08fd0bb00aa1e240e081ab2176496c011878901c2016c834407da2ca45646b2907102de01f4798405b809e496c830840100de42ec02a8eeb22be3ff401e87891d16129c8b7845b0e62016c3e19071085e05bc3008211020a1c52070c4bd01c2418474584d309b641b408f840322de1cb43de84830cb2380c1d8829082c317fc0f240498e0e012209ac01f16aa0dcc5844101803e2c6c1b98ad481b3007c57b8373168503060808136815f1b1c0c640ad8e0e30f49eb870b177d022e1e2842708cd02266208c59161a4d5c5ad4087811203143f7910b247216d48db80890116021a044c08918bd022e0458a4b09c228b2045d2eb03120f4c5ce84e116fd02262708c0e810f1a6c2878083018a1fd43f787f91062442c3d392390b6a021c633844f011252a432e40898d3604dc3618337236e1f82043c4e102a5020e9868bd880e745fc45b9358809f013c3848087011201cc0458083015a04d4060869b11d20f4c96e892a815b013c0ce8072810b157c37740838106022c0278073026a04e448886e10182083c04280b70dde156c057813e8107022c0278073026a04e4060820f015a020c17e80d8826b0f5c03940ad811602b44da869b11e60864056804f00e6) (q (ReplayFast.packedGroup 6 0x21442a879f003e003c372869b2a4e39e4610891307c2052204fc69b2c72027c45d8d410555027e0308c8907d2123a049c2ab041e58e404288550f3e209c0a1801f001e1a6c1f087030bb6156c38480af00ee45fc1a78a0480ef063c5704075801e3052030c00f0481017605087091cf258e4570405b8e0e113a024c00f158a2ed45e98b27281a1e943fb886902d100ee61087070e12503c5958125089e4d5c5eb402b801e05b200ec00f018d000e34d8002801f00ac00e82af001e08840318ac507ae586c0949331005617a436c805d0daa0074157800f07a60f648a5803b00c6216456284990b5208a41eb804904420f04b0d95210d36083cb1c83ed0fb6016c297815b013e193c9e8870301ca58bc12a80c900ee0d6c14581d121120b2404981ee80bb007401582af001e0f4c1ec914b0076216405b85a907ae0884a90869b0bd202b410796390b4e0cbc017809f265e0dbc0be855b01bd016e599805a80931a6c705403b8f124784b13401d80ea222401596390d3600ac03a818b01e6007409980b707a600cc09f804927d221543cf86070e0e009c2ff947301d10076079802b00ea062c36c805d003a018428e803a80bb1a6c01580750db22b14234822d087a017485f40f3804200aa074caa30d0e276203ac0750af24b9c03ad331005617a41e983d700ea1b6456280998d364a0c23480992a75016e09f8707004e17fc07980e900b60dd40368b4681e7009c09f80b70dca065488f8e1e81d3009c1ba8a0081c305140a8402b80562b1499b80e105ee46dc2e583d3151503860159337158a1a6c0a2815107b60f641e98181236e02946b1402b87ae0f4c562813901d21a4c05b802b0d1603843c38a730e0e290c62b8b9518c23d2c55640e9827200ac42c80e1158a1a6c38290b30b6a17341e996ab11521c1c01385ff1486315c5ca8595189900ae42c83d901c22b141e0848507ae03a438290b30b9a18dc079809f01c60ff48ca82ab005632d2079c13926c503a61e9813901c212149b1869307b21c0ca1b82ab229603a206fc6e527d22154383879f01bd03a642c83c1013e50dc15580e107b23e4434d82bd180217d4998947081c30f5c38695fa81bf058401340db8f3e244a06ac12526ad031e38480af815e59d45ab80c701762f1a063c0af178a2e843168bc10c7e0114590869b15b60c540638a7728ce19145e182712ca5031e316869b17821f545e18adb015e2f145d0863f2c9e2c8205dd527015f50b40188945015e29dc0969338815f50b45e3963917822e84321846715b6181442a80d7010a1eac27c40938ee2024a030c0610d3651aa053cbdd1cf1026689a92830a1900ce1f080b9010a21543cf801f0066029c04c813f074e38bc8bf9639041e01d40bd8215153d026604c85e90172007c04288550f3e02bc8bf820f0c32106c19880a70922071401987f1042a1c1c20c8aa2815f02e40538099066212440e286d90c96196a04cc0330172021442a87f10f3e007c03a820f22fe02645c08b8321de106c03a820f22fe514c71840998172007c04288550f3e01d410783350172007c04288550f3e01d4107917f00661fc418980990e0e2e2c5c794ab026102662f486d90ca2514c04c9240814f00cc05c8331010a21543cf801f014e01d4107917f015d029e01980b90176083c9fc80a706fe085454f80630b1d029e0428855017200cc05d820f27f21ec406380d501b60c5c383821515462b1442c8e11014e0f7a06dc5ab041e4fe45c5821514da0abc3858b6481ab1c1c4ca40c78bd202ec1078619087a106c9fc84350172021442a87f10286007c1a780c6814f029c1d58340818f17a436c851321de13bc4488996817700cc05c801f010a21543cf917f066202be19e87072c72387a019c0b9066217a404288550f3e007c06f820f006602ec0e28335067a0c4c0908cb9018e02bc00e40c7810a21543cf820f003e0cf48bf94110e0e196c5058787071a391205dc0b9003e021442a879f0bd2037c107917f01761b6411082db28ea1b5205dc70907ae2482019c5b11b4600cc057c5e901be14248698392806702e400f808510aa1e7c2f480df041e00cca1d80ae806702e404288550f3e17a406f820f006616c400f8cb9033602ea019c08510aa1e7c05c85e901be007c107917f06620714063943b0b624a0c01940c78786196a05dc6d3062621cc29640b9ac721a6c08340b187c202ea042c08507ae0f843848143003e58e4058869b01761bbc36f9339128e2f2c56e812d017229e205dc13f093a20da058c0d7010b0f5c1f080850e121c1c0a1801f0d364fa456280270ab62f5c0588a65130a549c0898c208173086c0f840b18b3a503a042c7090286007c1eb80b126622d9c36f8084816329745b240af887234ba056c6d90711027e17f897e809f013c3874093809e1cfa03fc429043201140df86c30d8a18249c984fc80df1ebc885818905ba4a3a036c1251fc60cea022c69b00da1a6c037804506ee0dec573857d008a0ddc037837b273a2b9a022c69b158a01fc02285fc80ff007c1b7806f10fa2b22037c21d06e60cc409d8ac5008901b6562806f25ae4cc4057804506e601fc1bd80ad15fe1574036809f13e2007c1b781af0242024c88e40ad80de4b9a04fc06f1bc9024e3f787af07a604040f483a2808b01bc96b8045266202ba03ec36f2992) (ReplayFast.packedGroup 6 0xa412b825118f100a601480330082004c36c86d7040a013434180b706a500a601986d90dae5a1c01980490c5e00a40214049805259fc364804928e2320c01290bc80935a2c01940439a62320c3c491e100c100ce01980292cfe1b6436486d70db61b7432b804d045e010c31c893b00e21b6436e822f2cfe1b5c07f925d0f1242ec0258025012611640e4943901c2197a021c6d900661b5c32b804d0dba0b5402180ff009615b4183801f01c20e3402840438db21b7411780290dae1b6c0384033805259fc36c86c90dae1b74319943521a619b40198c83040a02dc026822f0cbe31ca019c0ff217600940754029acfe010c86986fb005201d468e402980660174b3f804321a6010436c86d70db611040148205009a09e2014cd35005234aa019c05d2cfe010c86986d90dae1b6c24f84410066013410288c080671b6c36b801300ba01e436c849f08821b741178033012a072432f814505560264024405dacfe010c86986fb0db21b5c36d86dd0cae0134b11822f00ba34742208093004e072204cc6fb0dfa544493540938082004cb3f86d90dae1b6c5498a9d152e2a6408b8a948087010400986d90dae1b6c36e808127ba11e42208d31093e195c34f804d0d5e08bc6998ce900661314021809c8103119400940418db21b74149822f008101d675c84b28083010414980130df61b6437e86d70db601d407f925d0f12012c64c885108d60aac1688c9e80eb0a4c02080330db21b5c36d86dd00e3009c63940338066004cb3f86fb0db21b6c02e846508de326c64c8d1d0881017636c86d70cae1abc00986d90d921b5c36e846500ba33a431c865f05aa05148cb83f91a31017607e967f0df6434c75c84b3016602d401291fb236d00ce009805d19461e24b488c831d7200ca02ec0130db21b5c36e820500e23d3405b865f191e1e24a8b4041acb6010436c86d70cae0a4c02e80950db601d4040801700a10206b3f86fb0d921b5c36e801f0b8257942ec83050772020412440758dae1b6c37d86d90dfa1b740bb81cb00ea1104155865f10a2339a03ac6d90dae195c357967f0df61b2468e835f0c710106149805d00e21b6c00b804080e359fc36c86c90dae18ec102887728fa3544497406180261bec36c86db1906116c695844100e21f2c02c80a880bb1becb3f80950db21b6c02e84411a3a0184009925d08ca31dc14c8c7280bb0254b3f86fb00ba024c68e807500c1024e36c86d70db601de00b885080eb017404a86fb0976004c22e845f05261bec36c86fd0dae1b6c42882ab00ea0a6467682d118e501d637d86fd1a120b4463b406199d20a64683405d99ce0a64682405b8db21b5c8ff40518db21b5c36e822f00a1012e37d82128093348423c8c7a80831b6436b86dd0d0100f636b86dd0b8100ce2378d2a804f005c32f40138066009c0b495e70ca6508c009403396ae009a015c0450e35009e088863d02a618f40b8813100322bcc0138a2d00562a4452e8bfd02d22b14607811316fe0edc1e68e11167a2fc404b831c805700ac1e98b7e8057009c516801915e618f40b88169158a0abc60785a91fca04945fe40279c5e05a200ec3c9292e267200bc017003a009c00782410039009e1e4933507c20fa4562803d07bd00763838041003a003c562804a803b0074a648016803b00cc0158ac500921c1c00e805b004e1b642f580990082003c34d86e5089e1af408c837f08360d32013c01d0082003c01980271829016e0078033005618ec45940498066010400e80490e0e009e00786e50d36009c2278c7101561c245408b2b1772533c7ac82748093005c024804100e9012636c95248067005ca648033001e1a6c04288550286007c0538041802e2b1400796390082021442d883100921c2402d88bb07c23684490894f116225049ac894a80b7003c00b8041010a012438480af10ba1fdc429910b07ce0fa46448ac5299246dc07180b1067e16d428985150076048402d8585030e070407e848880b7003ca4e404987ce0fa464496390b5a1a6c1e4811d0b7a1ac402680e31a06028c4b040418f5a00aa01dcac5043e066200bc00f018e0124b1c8041010a21540a1803b00c2003c34d80170e1228644e7860513c1005e00b88890e1201240209639010a21543f8814300762b14007869b01620d3c5708adf027a05a2024c0c900830104050802b00761a6c0078ac50e12305405d8b2715c228645e98303024a2ba49ab404180761a6c0078ac50dca58e40a987070e1239e45958c212a4e2f5c092856326ad00ee00786e50d3600ea00bc69b001e1b9400b803b803e0284103963900b5005e34d800f002e017400b806107c22b1434d800f0556083c04288550172209c1f393191cf210543848076802f005c1f0869b001e2b14020801d009258e401d404981420aac107870900910106015800f158a0c0c0d095270e0e1c245958c2101aa2f5a00bc2ab00c22b1400780df21660b9498c809301b6005c0a180a10082305200bc0df00c2024c06d891b0b8e0aac107800f158a027c3d3885f010a4fa4860855b03c2005c862850481b7003c015808510aa549c61080db0cb5024e06f90b30606024c01540df85560184562869b01be58e411740df8d36003c06f814300771b9401d952681bf003c06f8855281e4fa206fc2ab041e1e7c04fd17f0cb5018604f80610193)))) (q (q (ReplayFast.packedGroup 6 0x68c07f93a481631a6c02892d70a7e1504058870b193902c638581e28147028c00940ab8d5a274406e8a2f142203c44f240a78bba33d437b80672c5216b402895ad00ae1a6c009817307ee14fc35680a3839a1184235900080af014434d853f045d014602b857d0d36014429f82bd0bb601962e391fa80af015c028857d0de61a6c04c80650c220af467a85dd0b52112204cc2d90025015e028857d158a1a6c02b85dd0bb616a42e380990a7e08ca028c57d0146029c07e80ff019e032c2ed8de50bba171c37f82c119ea02ac93f80508157004c2ee85a919ea1a6c16c90ed1c5202a60b2817c814f028c16b857d25ae442418740a3814606ec88b40a38afa445c2d585a90dfe0aec2d689d30a7e1104028c01310b21bcc56282d90bb6188c0de861f0c4e171c0ad84fb00a1003667a800d0bb901ae38285cb21661a6c0cb862724fe056c96f8ed0805301140148bcf285a029a014c0a31796004c31f869b15ba00245d8869f014e0864014877d0152057c117830904de20940358012815308640158b671c420c5c8bf8bcd0f3a1ebc1d540a3816202bc0558bb10d362b740539639179e02a45e6814b158a028c0028a15002611fcaf5864d084629e4184815f042a412c82c86111fd902c633e80a681571a6c56e80a7015202ac50a80a3015e10e46ab40ab979a029cb1c8bcf0922544c53c861716cd02a61c580a794ba005c5e84029878e01143cf821922fe2d9c4138ca70c0a2f3453c848d00522f3a051c1250a1e005c5628bd1000a028c19e87a50fee4474ad1855b008614fc5e540a3841e0864af38bca81432b140024015802a0ae204fc01503d5027600a90aa813300542344093802a0ada045c015047d021600a84d081070054105407d802a1f3a03ac0150c9501c600a85bc80c300543ed405d802a427a02dc0150c39016600a964c80ab005487c4051802a1b52026c01521c1012e00a8700807f005495240238ae601f200dc01521a647ec20890db075a4852007c0152159001600794ef0009003e002800f14fe005a007c015007e1a6c584804b17260c5c0118c591556086c0078c2700361094026805129c6092c3018c5c80a31a6c09a404d801e309c2708c5e80970014020c0152a4900fe2de8004804758e462f80231c5e0012019c01526e9003e00a80050b6626c4a6490ad001e00cc62f8c89286e192c01ed5bf034603340cc803b0eb100ce00a80050e1642a45ec400f802a4dd4002c00f006600f40028082801313840094005807a0024002403dac7200cc01e942d18b100f6019869b007a00fc584403d803600fc52e864700662904022816b18790016019800f17b215f4884800f007a00145e9403d801e00cc3168bd8800b003c019800517b100ce00b869b001e0a3c01980a1010a050c42a86490556083c02a879f104e4f1419a81210d86089c69740338e12003c5e99639261500ae00a80c280530864015400f87ae2974007802927ae00cc62c8a410d362c2461e869f07aa04d40b18427003500ce9eb869b00522c245aa8a41001e00cc5559441063a1e9404a80970fee309c009803d187a04940da8889189500f62d7958880674f5c0148063184e006c34d8b0916aa290409a8201187a108c1119331288d00a6383800fa7ae00cc0078c5f0142315a007c03300524f5c01e800f18b24f5c5208c3d078e0104555821b07a2010e213801280834f5c5208b550d360f04180813529b21e8c45086b50ba6317201ec00f006600a49eb8b5518b200f41e08c592232006c0778c26807b4f5c5558b5504361a6c09a94270f4620ac00d864701de394461382f918b900ce9eb800f2c72317a014c69b27ae003c584402794ba005a00ac013002a009c01486d90dae1ad401980512d0608142358d2a8067009c01486b50095005601380290d6a1b6436b8657007a00a40208d131a6e013401380330d920054319404182de00ca01ec6d90dae00f40208043040a34da026c25d19d900f6021803d004e50d2021c02700521ad4b41403d9fb6009c01980290df61b6436486cd0dfa1b5c36d86dd23fa59242a380130cda12cc35a817902ea0ff4021803d0c4e0db40b6849b1a2e34b4353844e807b3f6c01380330c6e00543c4803c808700a468780431a1900f602280290dfa0b0c37d86d90dba33940ef8c9719ae072cb3d4027806600a437e803d004e1e24161403dacf200ca013c033007a05e4013965d19d900f601e804c80a300cc36c86db2cc5013602686d90dae195c36b804d0db20814690404d80521ae402686231a31013601980130df61b6436d845b1a2e110402c84470bb210246c384b68093005c61c403d80521bf41fe803c80871b6436b86db0dba022a019c033008300a4244403380861b6436b803300821b6436b8269049e0122019c0290db2010c36b8cf70066195c68a404198ea00cc02040498cae33fa013c6d90dae1b6c36e80268087013402480430c4e320c022825b1a424654678404d8086012c31296910025012e36c86c90dae195c31840498052010c68a8627005231e40408d10808700a437d86d90dfa1b74024804d03f6012c0ec822f1a1e12ec64a804318010136014804918f2098c671404b80ca3232024c26900521bec36c86fd0dba097463981fb191a07641178065097631a46008c7d00875794253814300b5010632b8c828067) (q (ReplayFast.packedGroup 6 0x23200dcac50066006c01388bb00ba216434583410d6a183c047402794ba011c0068027017601541e9809680ab003402380cf0d36031c02a80b7158a001406c811280ab0034023802700ea02ea013c00d2c72007434d8047018e006c064821b006600fc1f682d3004e02dc0208109012d009e006869b019e031c01f80eb285d006e0069639003a00cc01f85e1008e2b14002869b0b6e01c40ea80c705a602ec05b801b0b8e030c01380cf022602fc04b83e10195009e00681d5008e143c086401b80e22b1400681d5008e02dc2db869b05a6031c0028027012e062400d945f019d00ce5bb933f0d36020c02e82fd0f5a0f8401983ca808f2b1424f8c8901161a1402383f10ce216dc1e98054811729740069639003a2b14002803f0bc211fc06b80f50d161c142da8583102220a400989671d89011e24f8047093e020e562808b0ee6020c1f1866a808f2b142f2849d0eb23224023410d94ba033a043c3eb01ae021c444805a810f004c532809f084e42cc33b8ac5000a00fc23f844b010e18fc2ad898500f9027e057870b002d01f6562800509e61a6c09b844f020602d45fa822302920f84042405b81721c2c05d4027804e0f9435c83bb008223bc03e802b2c7201dc08686b500b61b4c18f809e80b70ed484d805a821b009c35c863b2c7200741388283007e504c9f64027ac720eec34d83e519121ac440e401d804e0072043c027010d036601380d88217009c3fd4069804e01a2060c027018102f601380bc820f009c1d44105804e1bb2081c0270fc10406013865e81ff009cacd40fd804e546a07dc027249103de013838e81eb009ca2340f3804e0d12078c027032103be01381b881d7009ca8c40e9804e542a073c027219d0396013889e81c7009c4e440e1804e315206fc027172103760138b0481b7009c5b740d5804e2f92067c027183d032e0138b428193009c54e40c7804e2bda061c027184502ee0138bba8173009c61840b7804e28d205ac027149502ce01389da8163009c57340ab804e2b52054c0271591029e0138afe814b009c59640a3804e2aca04cc0271505025e0138b868127009c5384091804e2e72046c027163502260138b8c810b009c5b04079804e287a036c027141901ae0138aa880cf009c52d4065804e27c2030c0271479015e0138a0280a3009c51d403f804e00fc5f1869b0122297402b83d3173500fe34d88ed06fa01841f080270d3623b41be805114922d7c01f8c45077e53643d287f7158a001488e95a30ab64c3c0139639003a10a467a8c2e807f009c34d88ed16be0c541be806107da26fc4e28ac514ca16a40028c5309ea1b8c3858c672c7200fc00e8ab10436505c3ce910b0f52216499c868b1d52046c1f185b501c6039c117858306b203947ff823b134d01860138b9b14ba015e0138ac5000a1a6c47680511492044c6224051804e015c0288be3031601c4562804100c20e7c14a8193028d01860138ac500ae01445f1963918ce01c4558869b11da01040658181012a0f5c18e8b5e80a3009c0288057804e015c0308c2f0b5a2b144e294372b7e172c0cc81a280c3009c0208b9b0d3623b402280711562007410d917f0f4a1fdca648a7f18a63114a55801280af009c633870b00ea2f8a028d639261d011e13e86890ce100f641b8006805f21641f48ac50b5a00bc1ef4033917600ca01dc64d002500e62118012806f16b402640358aba004a019d1b729920fa41f38c890076038a017c0a50682441a00ec01d0eee2b140028035148a29740238b97005e0f845ad402f806a291434d8b0d003a2f7c56280050eee29740238b97005e2abc0198c41185653643d187950caa07ca01aca7f00822b14019801d029e3194644807110a21104041827f046a137c24c9038806700744dd8ac50b5646fc01a800f006e00cc644803d286d00de00e921a806b291434d8b0d003a2b1400287770c92011c5cb8c41024a16ac2ee855b07c2022200ec01d006a29142d983c3009500d600e85ab006a46fc6274035806e2e5c562800503121a6c586831700a22abc52e8c41024a004c2ae81b500da1fbc3fc87af0ed21dec947401d87ae30ac0288aaf006a291404b801d18ca1a6c01c8b0c806f0144557801d18ca0fb434d8b0d004a0f346158b5b063a025c01b4051805e2e5c5628075000a29140228a5d008f1a6c5868113188100e618e8b5a806f00dc522401d803a0f5c01c8159189d00e629887aa803b0074557869b161a318c1e98b97062e0114a39879d0f5e55ea01ac3ed006d00761e988a118c6013406b8659003a070cab48085006a00e4121401d87b22b144dd914b003a291418083c1057e004c1eb8b970d3600143c3818907b6267404680cf01f609fcaaf80930351007618083db003900de03a8bde805f0eec4dd869b161a0f4c3bb814f18ca2b144778071000a3104522812507c204b45ad810326ad00961db805c803704946374017802e311a008c5ab009900362be80110a7e0032008c0110de61bdc03385db29de02642e380650c4600dc03580a88023015c379863b0dee0dbc96b8051158a1a6c03c802f00261e240b991c916ae4cc431190d30e0a216429f819701260184012801b025e13ec6f28cf500221ab40db90270d5a02ac7f48e651eba3e3c3ad80472c5500be02b802f0162028a017c5db014e00bc2e586f700ce) (ReplayFast.packedGroup 6 0x99a001c04b00a6000c00d83d300b5000e024800300361a6c00380a3026e085402080b5005a1e4c3d0833d14ba03ea003c69b0e16001c1e980b0800f1c2c00383d30131001e0248215000d012600d83d301e5001e00383d30142000c00d869b061201f4349803f009211fc02a904080fb000c34d904700ab0f841cd400790b2000c046801b0d3619dc1e983e10612001c1cd85e91fce44d489d929c809701f40258053812e006c004809080970f4c33780a1003601041f0869b00aa0eec01f804b013611fc04f8053014e1e9441c80a90cee027440887f3007102a623f869b00aa19743618003066d029e34d80550082006c1f083bb0096014c04d809f0fee00e601c95a280a7006c34d810300a6041204ed0b30e0a03a4a52409b803602e402980ca80fb006c34d809b00aa0eec1e9866f00fa012a04dc0a10d3604a4047c01b0291023600d808d07a629947158087003a46fc7088082811b0f841e9869f14ca1c2c05291bf00a716ac029407facb200fa005c0a1093e002c53f808c8017002c53f80168017023c005807e811f010404885ad10221e8404e869b0146022c09b408d808202e401f801702420244047879d0d3604dc18b808d030e444ca50408d826e0c5c1ca808d0145023e05c847f221601fea879238804301fc000801b0d36008401f80c10d4901fe24f831707ae0004050869b073a007410d885906761e8c3ce88310f5e4d641d0803f04e2005490a406b814219dc859807f00021c1401085b5007e11fc02283170d3a0cdc139879d10ce01aa03fc0a1093e19dc1ce807f007e11fc382823502560c24079870b205e09cc04c407f893e028433b839d255e1f741c9406594ba029c2d580a101da02c4000885907b22224adf8cf5286e03742ad85b5223a1fbc88590ff030e0624390806480f700d428a40538d3601ec07c83550d3616b403f801d00a6023c01f80bb01de11fc2f48859015a04442e0839b1dd101fe02d80f9013e13cc34d85ad08521c2c03f80ef007e045ca68408f8e16020e34d85ad017202d400b844f026e040c07c8fe509e605241f080850072088a03ec07f00a600742d6870b002e03dc03e407f8d36014c00e85ad017616a4077807f015d014e2d4805301061a6c2f585ad015a01e407780bb01b6202c44e82030131020e029808310160522036c06d024a0222041c0810d3617ac2d685a9015a227438580b9016a03ec10180a281031a6c03d40538d36014c03dc11f0161014e34d85c101f216a42d6807b00a61c2c03c405381f216a4029809e80f702d4029801680d3042c014405f8e160262027d33101d1012626b811080771a6c00980a1006e02dc06780d907a6044c04b4013806e02a2000c07514ba00649eb804f00be000400880a9024a033a000c04f0036006452e807527ae040c08382f10026049410a8001063a01a4153400194ba4f5c02f804f0026049406785ab000215cc024801b003201d4081810705e2156c01d81b10bb216d403d881121fe028203dc2150f421dfc3ff808d011e02049dd4013803229749eb80a7000215cc06e84f100be031c2d5801b00ea040c08382f1009e156c2ec85b5002643bc3f7910b014216140c4807787a602aa009c5ab0836010c08e8013003a384474690bf2502071c8b690d31bc5017e00d801914ba01d49eb805e80d31e4c03487a1079a022c044404f814201d49eb801900ca2974028812702460394000855b0036040c01d8077016e004408382f1042a0094036808b01d61e8c3d2807b0f021e543fb80bd054e0a7c06281f90136046c027872c80ef006402fc0090205002e23e8c908003297403a801927ae006c08180010bba16ac00480b680030114090800102fe06143c48745022a076cb1485dc8003000452e807500324f5c090838d00d2002c67a807707820abc9e3832b01f2527cb0d83d321da527c1e0810d064249f402f92d5019a12d4648829080ef297403a801927ae006c081810701060c74096400b80ee0e3400080190242184408085ab038e00942eb817d0b4e002ca4d410180ea297400c93d70036040c08081250259040652e810080ef01d452e801927ae006c0818077002202a409281018012033a03bc38d00ee04c403a8a5d00324f5c034801b020600ec083913519ea020ca08920f1d220c7474e8511014d01de000820f2795000652e807500324f5c00d810300760114090801d0cae00041c680770202086405440018002061203bc01b0032297403a93d70206007432b803b008a01a4098822f002202a403b831521cd04c652e807500324f5c00d8103007604847c981ad03663d84734878902fa076c08a92f12c5257f408480d2825f073c30580a719b60372096c1370012031a095c4d50221047e00d80ec8153006c09b80470142047c0638055015601940c4804d0b52029c05488ed02530f5c42c8c91002b00543a940a980aa02aca5088170f720f5c1d180a8823f006c09b8011008d004e22d8012823b11bc009407b80f6004a08dc41f0025045e31f8012822315fc24c410f8afe0692086c57f034d00162cc8004821316fc00240f98b42001207ac503000903ae02280f881af011471040c3808a188205fc0450c2d02f6022826c811f0114137408d808a51ca045c0452aa1020e14980bc80ab006c09b83d3008f1c2c05840338d9e0fca013c317062a))) (q (ReplayFast.packedGroup 5 0xba014c00f00e21c2c013c2150131003e00d800300820244007801b014600c409b80170006038c011801f062e009c8bf879d0f4a53243d787f701c200d4877841b01a200da013c01b006204dc10a80a28047010404780810036000c0118017004e0074007808501aa028c0439417014201a43d284f3006a010c7574027810a0cc42278003004e124405180a1299201a401a86e31c4e0484014820f22fe45e43d181870f2a070404a80f3054d00a627980290fde031420d86190232177c3c6803e80531ebca53957b23f20e8c2ef803f04e2061c30c93bd2409008e00d809f0102000c047833100361c2c00794c9014a026407f80230b82000c05294c900521b8c05084f3001e0264016841b278e083c8bf879d294e177c309803301e6030c01f402d8a261fe43d3808a80470cc400e80450436045c021812e8043006c34d85ab009a0174050844f01e2044c073400581ea00149308556802b0224036911c802701148bf806d0679002e44480028013044c0304007804a000e00d8009000e29940018083237d000e00d8009000e171c05c80a10d3604dc0018001002646dc05180b506364a5c49a40078036002405c80030d3604dc070802d0146001c0108022800f006c00480b900160054717801b0012038401680a300061a6c09b8317089e460c3ce87af000e00deabd803e800f0054004801b01c200b4001839d000e00ce1298392802b006c00480e1005a028c05080030d3604dc05c839d003a011407e8073007e005401e402d802601c4011c00900361a6c22780a109ea000c09b8317016a06247f281030af216a42eb85b52229004e00d800901421a6c09b8003000200dc0608fe50169002634d802d007e00cc00483c100260124050803711de21642f48111015a008c01d803700020284001804b07ae00e2025c051008a3f9201cc0a108fe00dc0008003073a00e40c48eb503ba043a01cc037000202840308057008a00d49ab4023878223bc01b80010142000c34d8023230631bc3d281890fee02dc01c80508093000c34d80330012004c016803f00920072004c01b0012016a024c64101ad00ce016803300be00fc00180bf0d36011a019c045006600b401f804905e2028401f869b0096031c23f800304e60e7442c8235022240d41fc902e8097000c13980010d39012600080a10006006c34d8067019201ac8c1847f0f461e747f28831221602cc32e86c12a1e160a019c0030d3600b401f801d008a0284000807506c6019c7f280b2805b028434985f10e0a324401987dd00b1005600080a1073a1a6c34988590be20f5c34e8271002a19d2003c5eb01423c5491285052a2a) (q (ReplayFast.packedGroup 4 0x4044800b01be00d400a87f90f4e00640498215002500060228001002e003c00580a100220022000c017001e014400180010142013ca1b85b51661006600783c100ba000a00bc075001d001600d8003001e00140c5800f004a024403180a3003204dc2d58001002e02d4050801d0fde47a488e401d8f5e13cc0c4806f00fd004600091830f4a1fdc278807a800b000c00c800f002e0014008802501210046070801d026e0304278800123061e943fb80430a2d001600e8019026e003c000801707a6024400291b7008a04240218bf4800b006409b800f002e16ac1e98091062e007405a801f02120044021800501fa156c0a6401f801e005c2d583d301220064279801f0b6a034a00fc0b5026e00040608b3080330064007c01b003e008c00782930036007c00b80210005003e00d801f001e008e0188136801f003c00f801b01f6028c0228215067a1e943fb800f003e006c07d80170142002c88e803501c1007e385800f0d36006c0578079016203bc050800b09e601a4011801f01fe447200fc0a109e61a6c05880030ff21fdc3d38847014a007c489833d029200ac01340238d8600d428a87f90f4e04ec19b400f8006010400d81490d36003c0238041001e008c00f801b005245fc3d287f7013e256438580a1299203fc062841b01a2) (ReplayFast.packedGroup 0 0x68a5d0d36001434f8001001e000c0328076800302840078017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37912 : (runProg 6 (evenMask 217) (s37912,get4 s37912 0) p37912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h95 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7539,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4963,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5674 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6861,Z2576,Z2576⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4071,Z7802,(R (R Z190 u84 84) u100 100)⟩,⟨Z1056,Z5244,Z1056,Z1056⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R (R Z2851 u51 51) u63 63),Z6990,(R (R Z2851 u51 51) u63 63),(R (R Z2851 u51 51) u63 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4319,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1223,Z5382,Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7195 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4540,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u20 Z1409 20),Z5532,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3512,Z7373,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3757,Z7596,(R u65 Z21 65)⟩,⟨Z897,(R Z4991 u100 100),Z897,Z897⟩,⟨Z1717,Z5722,Z1717,Z1717⟩,⟨(R u115 Z2643 115),Z6893,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨Z285,Z4114,Z285,Z285⟩,⟨(R Z1099 u54 54),Z5273,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 Z1925 40),Z6090,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2884 40),Z7042,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z440,Z4372,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5433,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨Z3341,Z7240,Z3341,Z3341⟩⟩,⟨⟨Z646,Z4616,Z646,Z646⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5588 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6782 u80 80),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3566,(R Z7423 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7691,(R u1 Z37 1)⟩,⟨(R u115 Z961 115),Z5034,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R Z1759 u100 100),Z5777,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u20 Z2679 20),Z6920,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4240,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),Z5319,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6194,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2945 57),(R Z7074 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4428,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1316,Z5461,Z1316,Z1316⟩,⟨Z2212,Z6717,Z2212,Z2212⟩,⟨Z3388,Z7277,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u80 80),Z4714,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1541 126),Z5611,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u112 Z2429 112),Z6805,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3633,(R Z7467 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z7746,(R u65 Z69 65)⟩,⟨(R u20 Z985 20),Z5212,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u40 Z1823 40),Z5857,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6948,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4272,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5346,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u40 Z2042 40),Z6354,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3022 57),Z7124,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z532,(R Z4469 u100 100),Z532,Z532⟩,⟨(R u95 Z1373 95),Z5506,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2250,Z6737,Z2250,Z2250⟩,⟨Z3452,Z7318,Z3452,Z3452⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4939,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5647,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 Z2512 57),Z6831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7502,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7567,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4975,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5681 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6866,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4080,Z7820,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z5249 u100 100),Z1070,Z1070⟩,⟨Z1898,Z6034,Z1898,Z1898⟩,⟨Z2855,Z6995,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),Z5395,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2126 121),Z6478,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7202,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨(R u76 Z1423 76),Z5542,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6763,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7386,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7633,(R u65 Z25 65)⟩,⟨Z909,(R Z4998 u100 100),Z909,Z909⟩,⟨Z1729,Z5740,Z1729,Z1729⟩,⟨(R u115 Z2651 115),Z6898,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨Z290,Z4194,Z290,Z290⟩,⟨Z1103,Z5283,Z1103,Z1103⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6110 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z7055,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4384,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z5439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨Z3355,Z7247,Z3355,Z3355⟩⟩,⟨⟨Z651,Z4639,Z651,Z651⟩,⟨(R u95 Z1475 95),(R Z5594 u100 100),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6790 u80 80),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3572,(R Z7437 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z7705,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z5052,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1763,Z5793,Z1763,Z1763⟩,⟨Z2683,Z6925,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6238,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z7084,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z506,Z4439,Z506,Z506⟩,⟨Z1331,Z5471,Z1331,Z1331⟩,⟨Z2222,Z6721,Z2222,Z2222⟩,⟨Z3415,(R Z7294 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨(R u126 Z1546 126),Z5617,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2434 112),Z6810,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3644,(R Z7473 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3892,Z7752,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),Z5222,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨Z2761,Z6957,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z4291,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1183 20),(R Z5353 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6374,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u64 Z3088 64),Z7131,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4477 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,Z5515,Z1381,Z1381⟩,⟨(R (R Z2268 u12 12) u48 48),Z6742,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3458,Z7326,Z3458,Z3458⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4943,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5655 u100 100),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6837,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3692,Z7514,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7584,(R u1 Z13 1)⟩,⟨(R u20 Z868 20),Z4980,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u65 Z1700 65),(R Z5694 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6884,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4088,Z7831,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,(R Z5256 u100 100),Z1075,Z1075⟩,⟨Z1905,Z6050,Z1905,Z1905⟩,⟨(R u127 Z2860 127),Z7014,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u84 84),Z5413,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨Z3318,Z7215,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4575,Z625,Z625⟩,⟨(R u76 Z1430 76),Z5557,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6767,Z2334,Z2334⟩,⟨Z3528,(R Z7404 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7639,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z5008,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1738,Z5750,Z1738,Z1738⟩,⟨(R (R u115 Z2660 115) u123 123),(R Z6902 u80 80),(R (R u115 Z2660 115) u123 123),(R (R u115 Z2660 115) u123 123)⟩⟩,⟨⟨Z295,Z4204,Z295,Z295⟩,⟨Z1108,Z5308,Z1108,Z1108⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z7060,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z4411,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,(R Z5444 u100 100),Z1288,Z1288⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨Z3375,Z7255,Z3375,Z3375⟩⟩,⟨⟨Z657,Z4644,Z657,Z657⟩,⟨(R u95 Z1487 95),Z5599,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2393 126),Z6794,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,(R Z7445 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7711,(R u1 Z45 1)⟩,⟨(R u20 Z977 20),Z5195,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1787,Z5811,Z1787,Z1787⟩,⟨(R u115 Z2693 115),(R Z6934 u80 80),(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨(R u71 Z324 71),Z4256,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5331,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z6266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7093,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4455,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1339,Z5484,Z1339,Z1339⟩,⟨Z2230,Z6728,Z2230,Z2230⟩,⟨Z3427,(R Z7300 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1582 95),Z5623,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u127 Z2444 127),Z6815,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3651,Z7491,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,Z7764,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5233,Z1023,Z1023⟩,⟨Z1833,(R Z5970 u80 80),Z1833,Z1833⟩,⟨(R (R Z2769 u118 118) u125 125),Z6972,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4301,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),(R Z5360 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2086 57),Z6394,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z7151,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z582 76),(R Z4498 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1395,(R Z5521 u100 100),Z1395,Z1395⟩,⟨(R u112 Z2274 112),Z6748,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3472,Z7341,Z3472,Z3472⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4950,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u64 Z1625 64),(R Z5661 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6844,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3708,Z7520,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,Z7591,(R u1 Z17 1)⟩,⟨(R u20 Z879 20),Z4985,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1706,(R Z5703 u100 100),Z1706,Z1706⟩,⟨(R Z2611 u118 118),Z6888,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z268,Z4108,Z268,Z268⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨Z1921,Z6070,Z1921,Z1921⟩,⟨(R u127 Z2865 127),Z7023,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5428,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6542,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3324,Z7226,Z3324,Z3324⟩⟩,⟨⟨Z631,Z4583,Z631,Z631⟩,⟨(R u76 Z1439 76),Z5581,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),Z6773,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,(R Z7415 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7661,(R u65 Z33 65)⟩,⟨(R u20 Z919 20),Z5018,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R (R u115 Z2665 115) u123 123),Z6911,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z4216,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R Z5315 u100 100),Z1119,Z1119⟩,⟨(R Z1975 u118 118),Z6162,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z7068 u80 80),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4416,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1312 u58 58),(R Z5450 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨Z3382,Z7268,Z3382,Z3382⟩⟩,⟨⟨Z683,Z4687,Z683,Z683⟩,⟨(R u126 Z1533 126),Z5605,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2423 u48 48),Z6799,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3596,(R Z7461 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7721,(R u65 Z65 65)⟩,⟨(R u20 Z981 20),Z5205,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1813 u100 100),Z5826,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2719,(R Z6939 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z4263,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5341,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z6318 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7111,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4460,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u31 31),Z5496,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2240 u123 123),Z6732,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3443,Z7309,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4934,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5630,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6819,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3665,Z7498,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4062,Z7797,Z141⟩,⟨Z1049,Z5238,Z1049,Z1049⟩,⟨(R u40 Z1837 40),Z5986,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2829,Z6981,Z2829,Z2829⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4307,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1210,Z5373,Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z6410,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3123 u128 128),Z7157,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4506 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1401,(R Z5526 u100 100),Z1401,Z1401⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6752,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3503,Z7356,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u95 Z1637 95),(R Z5668 u100 100),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,Z7525,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,Z7542,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5676 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6862,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z194,Z4072,Z7804,Z194⟩,⟨Z1058,Z5245,Z1058,Z1058⟩,⟨Z1894,Z6022,Z1894,Z1894⟩,⟨(R u115 Z2852 115),Z6991,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z387,(R Z4322 u100 100),Z387,Z387⟩,⟨Z1224,Z5387,Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6454,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7198 u80 80),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4543,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u20 Z1412 20),Z5533,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6758,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7377,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3763,Z7605,(R u65 Z22 65)⟩,⟨Z899,(R Z4992 u100 100),Z899,Z899⟩,⟨Z1723,Z5723,Z1723,Z1723⟩,⟨(R u115 Z2645 115),Z6894,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5274,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z1928 40),Z6094,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z7046,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z450,(R Z4376 u100 100),Z450,Z450⟩,⟨(R u121 Z1271 121),Z5434,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2173,Z6566,Z2173,Z2173⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨Z647,Z4627,Z647,Z647⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5589 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6783 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,(R Z7427 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7693,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z5044,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1760 u100 100),Z5783,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2680,Z6921,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),Z4243,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z5321,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6202,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2946 57),(R Z7075 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4431,Z486,Z486⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨Z2217,Z6718,Z2217,Z2217⟩,⟨Z3390,Z7282,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u80 80),Z4715,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1542 126),Z5613,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6806,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3635,(R Z7470 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7747,(R u65 Z70 65)⟩,⟨(R u20 Z986 20),Z5213,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z1824 40),Z5858,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6949,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4275,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5348,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2049 40),Z6358,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u57 Z3034 57),Z7126,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,(R Z4470 u100 100),Z538,Z538⟩,⟨Z1375,(R Z5509 u100 100),Z1375,Z1375⟩,⟨Z2256,Z6738,Z2256,Z2256⟩,⟨Z3454,Z7322,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5648,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u57 Z2515 57),Z6832,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z7504,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7568,(R u1 Z9 1)⟩,⟨(R u65 Z856 65),Z4976,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z5683 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6867,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,Z7822,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z5250 u100 100),Z1072,Z1072⟩,⟨Z1899,Z6038,Z1899,Z1899⟩,⟨(R u127 (R u115 Z2856 115) 127),Z6999,(R u127 (R u115 Z2856 115) 127),(R u127 (R u115 Z2856 115) 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4331,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1231 u84 84),Z5405,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2128 121),Z6490,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7204,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z615,Z4555,Z615,Z615⟩,⟨Z1424,Z5548,Z1424,Z1424⟩,⟨Z2323,(R Z6764 u80 80),Z2323,Z2323⟩,⟨Z3524,Z7396,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7635,(R u65 Z26 65)⟩,⟨Z910,(R Z4999 u100 100),Z910,Z910⟩,⟨Z1732,Z5741,Z1732,Z1732⟩,⟨(R u115 Z2652 115),Z6899,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨Z291,Z4196,Z291,Z291⟩,⟨Z1104,Z5290,Z1104,Z1104⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R u40 Z2897 40),Z7056,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z462 u12 12),Z4399,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5440,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6622,Z2185,Z2185⟩,⟨Z3359,Z7249,Z3359,Z3359⟩⟩,⟨⟨Z652,Z4640,Z652,Z652⟩,⟨(R u95 Z1476 95),(R Z5595 u100 100),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6791 u80 80),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3575,(R Z7440 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,Z7706,(R u1 Z42 1)⟩,⟨(R u20 Z974 20),Z5054,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1764 u100 100),Z5794,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u20 Z2684 20),Z6928,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5327,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6242,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z7087,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨Z1336,Z5477,Z1336,Z1336⟩,⟨Z2224,Z6723,Z2224,Z2224⟩,⟨Z3422,(R Z7295 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z704 u80 80),Z4921,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1547,Z5619,Z1547,Z1547⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6811,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3645,(R Z7485 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3918,Z7753,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z990 20),(R Z5223 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u40 Z1829 40),Z5958,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2764,Z6961,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z4292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1187 20),(R Z5354 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u40 Z2055 40) u48 48),Z6378,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u64 Z3089 64),Z7135,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4478 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u95 Z1384 95),Z5517,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 Z2269 112),Z6745,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4944,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u95 Z1600 95),(R Z5657 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2538 121),Z6840,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3694,Z7515,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7586,(R u1 Z14 1)⟩,⟨Z871,Z4981,Z871,Z871⟩,⟨(R u65 Z1701 65),(R Z5695 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u118 118),Z6885,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4091,Z7839,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨Z1909,Z6054,Z1909,Z1909⟩,⟨(R u127 (R u115 Z2862 115) 127),Z7015,(R u127 (R u115 Z2862 115) 127),(R u127 (R u115 Z2862 115) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5415,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6518,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z7217,Z3319,Z3319⟩⟩,⟨⟨Z626,Z4579,Z626,Z626⟩,⟨(R u76 Z1432 76),Z5564,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2336,Z6769,Z2336,Z2336⟩,⟨Z3530,(R Z7409 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7641,(R u65 Z30 65)⟩,⟨(R Z914 u84 84),Z5009,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1743,Z5755,Z1743,Z1743⟩,⟨(R (R u115 Z2661 115) u123 123),Z6906,(R (R u115 Z2661 115) u123 123),(R (R u115 Z2661 115) u123 123)⟩⟩,⟨⟨Z296,(R Z4206 u100 100),Z296,Z296⟩,⟨Z1113,Z5310,Z1113,Z1113⟩,⟨(R (R Z1971 u104 104) u118 118),Z6138,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7061,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4412,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1302,(R Z5445 u100 100),Z1302,Z1302⟩,⟨Z2194,Z6650,Z2194,Z2194⟩,⟨Z3376,Z7256,Z3376,Z3376⟩⟩,⟨⟨Z663,Z4680,Z663,Z663⟩,⟨Z1490,Z5600,Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6795,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,(R Z7446 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7714,(R u65 Z62 65)⟩,⟨(R u20 Z978 20),Z5198,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1788 u51 51),Z5812,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2694 115),(R Z6935 u80 80),(R u115 Z2694 115),(R u115 Z2694 115)⟩⟩,⟨⟨(R u71 Z325 71),Z4259,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5337,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z6294 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7097,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4456,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,Z5485,Z1340,Z1340⟩,⟨Z2233,Z6729,Z2233,Z2233⟩,⟨Z3428,(R Z7303 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4927,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5626,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u112 Z2481 112),Z6816,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3653,Z7493,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,Z7765,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5235 u100 100),Z1032,Z1032⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R (R Z2770 u118 118) u125 125),Z6975,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4303,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1197,(R Z5361 u100 100),Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6398,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7152,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4500 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u20 Z1396 20),(R Z5522 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6749 u80 80),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3473,Z7346,Z3473,Z3473⟩⟩,⟨⟨Z811,Z4952,Z811,Z811⟩,⟨(R u64 Z1626 64),(R Z5663 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6845,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3710,Z7521,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,Z7593,(R u1 Z18 1)⟩,⟨Z882,Z4987,Z882,Z882⟩,⟨Z1712,(R Z5705 u100 100),Z1712,Z1712⟩,⟨(R Z2612 u118 118),Z6889,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z269,Z4111,Z269,Z269⟩,⟨Z1088,Z5265,Z1088,Z1088⟩,⟨Z1922,Z6074,Z1922,Z1922⟩,⟨(R u127 Z2866 127),Z7026,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4584,Z632,Z632⟩,⟨(R Z1442 u84 84),Z5582,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2345 u125 125),Z6778,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3550,(R Z7416 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7669,(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z5019,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1756,Z5765,Z1756,Z1756⟩,⟨Z2666,Z6916,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),Z4220,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),Z5316,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6174 u80 80),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7069 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4422 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5451 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z6714,Z2207,Z2207⟩,⟨Z3384,Z7271,Z3384,Z3384⟩⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨(R u126 Z1535 126),Z5606,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6800,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3613,(R Z7464 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,Z7729,(R u65 Z66 65)⟩,⟨(R u20 Z982 20),Z5206,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u40 Z1819 40),Z5832,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2735,(R Z6942 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4264,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5342,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z6322 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7117,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4462,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1364 u31 31),Z5497,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2242,(R Z6733 u80 80),Z2242,Z2242⟩,⟨Z3446,Z7310,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5639,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6821,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3670,Z7499,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4063,Z7799,(R u20 Z160 20)⟩,⟨Z1051,Z5239,Z1051,Z1051⟩,⟨Z1842,Z5990,Z1842,Z1842⟩,⟨(R (R Z2846 u51 51) u63 63),Z6984,(R (R Z2846 u51 51) u63 63),(R (R Z2846 u51 51) u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4308,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z5374,Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6418,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z7175,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4507 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u20 Z1403 20),(R Z5528 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u76 Z2284 76),Z6753,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,Z7360,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1643,(R Z5669 u100 100),Z1643,Z1643⟩,⟨Z2560,Z6857,Z2560,Z2560⟩,⟨Z3716,Z7527,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,Z7548,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5677 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6863,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4074 u100 100),Z7813,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R Z5247 u100 100),Z1064,Z1064⟩,⟨Z1895,Z6026,Z1895,Z1895⟩,⟨(R u127 Z2853 127),Z6993,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4326,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,Z5388,Z1228,Z1228⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7200 u80 80),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4544,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1417 u12 12),Z5539,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6761,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7379,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,Z7606,(R u65 Z23 65)⟩,⟨Z907,(R Z4994 u100 100),Z907,Z907⟩,⟨Z1724,Z5729,Z1724,Z1724⟩,⟨(R u115 Z2646 115),Z6895,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5275,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R u64 Z2887 64),Z7052,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u121 Z1274 121),Z5435,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z6602,Z2177,Z2177⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨Z649,Z4628,Z649,Z649⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5590 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6785 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,(R Z7433 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7695,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z5045,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1761 u100 100),Z5784,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u20 Z2681 20),Z6922,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4244,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5323,Z1129,Z1129⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6206,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2947 57),(R Z7078 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,Z4432,Z491,Z491⟩,⟨Z1325,Z5469,Z1325,Z1325⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨Z3412,Z7289,Z3412,Z3412⟩⟩,⟨⟨(R Z701 u80 80),Z4716,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1544 126),Z5614,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 Z2432 112),Z6807,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3641,(R Z7471 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7748,(R u65 Z71 65)⟩,⟨(R u20 Z987 20),Z5219,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u40 Z1825 40),Z5860,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2745 u61 61),Z6951,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z334,Z4283,Z334,Z334⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5349,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6362,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3071,Z7127,Z3071,Z3071⟩⟩,⟨⟨Z545,(R Z4472 u100 100),Z545,Z545⟩,⟨(R u95 Z1378 95),Z5511,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6740,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3455,Z7324,Z3455,Z3455⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4941,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5650,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u57 Z2516 57),Z6833,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3690,Z7510,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7578,(R u1 Z11 1)⟩,⟨Z859,Z4977,Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z5684 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6868,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,Z7828,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R Z5254 u100 100),Z1073,Z1073⟩,⟨Z1900,(R Z6042 u80 80),Z1900,Z1900⟩,⟨(R u115 Z2857 115),Z7009,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,Z5406,Z1232,Z1232⟩,⟨Z2131,Z6494,Z2131,Z2131⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),Z7205,(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨Z620,Z4559,Z620,Z620⟩,⟨(R u76 Z1426 76),Z5549,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,Z6765,Z2330,Z2330⟩,⟨Z3525,(R Z7398 u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7636,(R u65 Z27 65)⟩,⟨(R Z911 u84 84),(R Z5000 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1734,Z5747,Z1734,Z1734⟩,⟨(R u115 Z2655 115),Z6900,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨Z293,Z4200,Z293,Z293⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u64 (R u40 Z2898 40) 64),Z7057,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4400,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z6626,Z2187,Z2187⟩,⟨Z3372,Z7250,Z3372,Z3372⟩⟩,⟨⟨Z653,Z4642,Z653,Z653⟩,⟨(R u95 Z1484 95),(R Z5596 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6792 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3587,(R Z7442 u80 80),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,Z7708,(R u1 Z43 1)⟩,⟨(R u20 Z975 20),Z5193,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1765,Z5804,Z1765,Z1765⟩,⟨(R u20 Z2685 20),(R Z6932 u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4254,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5328 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6254,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z7088,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4447,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1337,Z5478,Z1337,Z1337⟩,⟨Z2226,Z6724,Z2226,Z2226⟩,⟨Z3424,(R Z7297 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨(R u95 Z1580 95),Z5621,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6812,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3647,Z7489,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,Z7757,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z992 20),Z5225,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u40 Z1830 40),Z5962,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6963,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4298,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1191,(R Z5355 u100 100),Z1191,Z1191⟩,⟨(R (R u40 Z2056 40) u48 48),Z6386,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u64 Z3090 64),Z7145,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4484 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1391 u123 123),Z5518,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2271,Z6746,Z2271,Z2271⟩,⟨Z3470,Z7333,Z3470,Z3470⟩⟩,⟨⟨(R Z782 u48 48),Z4946,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1606,(R Z5659 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6841,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7516,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7589,(R u1 Z15 1)⟩,⟨(R u20 Z875 20),Z4982,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u118 118),(R Z6886 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1077,Z5259,Z1077,Z1077⟩,⟨Z1919,Z6058,Z1919,Z1919⟩,⟨(R u115 Z2863 115),Z7018,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5421,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6526,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨Z628,Z4580,Z628,Z628⟩,⟨Z1433,Z5574,Z1433,Z1433⟩,⟨Z2339,Z6771,Z2339,Z2339⟩,⟨Z3531,(R Z7411 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7646,(R u65 Z31 65)⟩,⟨(R Z916 u84 84),Z5010,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1744,Z5757,Z1744,Z1744⟩,⟨(R (R u115 Z2663 115) u123 123),Z6909,(R (R u115 Z2663 115) u123 123),(R (R u115 Z2663 115) u123 123)⟩⟩,⟨⟨Z297,(R Z4208 u100 100),Z297,Z297⟩,⟨Z1114,Z5313,Z1114,Z1114⟩,⟨(R (R Z1973 u104 104) u118 118),Z6142,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7062,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z476,Z4414,Z476,Z476⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5446 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z6666,Z2196,Z2196⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4683,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z5602,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z6796,Z2401,Z2401⟩,⟨Z3594,(R Z7447 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z7716,(R u65 Z63 65)⟩,⟨(R u20 Z979 20),Z5199,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1790 u51 51),Z5814,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2697 115),(R Z6936 u80 80),(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u71 Z326 71),Z4260,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z6298 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7100,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z519,Z4458,Z519,Z519⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R Z2236 u123 123),Z6730,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3430,Z7307,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4931,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1585 95),Z5628,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6817,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,Z7766,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5236,Z1044,Z1044⟩,⟨(R u40 Z1835 40),Z5978,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2771 u125 125),Z6976,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4304,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1200 20),Z5370,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2095 57),Z6402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u123 123) u128 128),Z7154,(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4502 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1398,(R Z5523 u100 100),Z1398,Z1398⟩,⟨(R u76 Z2278 76),Z6750,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3475,Z7354,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4953,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1633 95),(R Z5664 u100 100),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6846,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3712,Z7523,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z7594,(R u65 Z19 65)⟩,⟨Z883,Z4988,Z883,Z883⟩,⟨Z1713,Z5714,Z1713,Z1713⟩,⟨(R u115 Z2640 115),Z6890,(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨Z270,Z4112,Z270,Z270⟩,⟨(R Z1097 u30 30),Z5266,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1923,Z6078,Z1923,Z1923⟩,⟨(R u127 (R u115 Z2868 115) 127),Z7032,(R u127 (R u115 Z2868 115) 127),(R u127 (R u115 Z2868 115) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5431 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,⟨Z3328,Z7231,Z3328,Z3328⟩⟩,⟨⟨Z635,Z4614,Z635,Z635⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨(R Z2346 u125 125),(R Z6779 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3563,(R Z7417 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z7672,Z35⟩,⟨(R Z943 u51 51),Z5027,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1757,Z5766,Z1757,Z1757⟩,⟨Z2677,Z6918,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),Z4224,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),Z5317,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z6178,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7070 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4424 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2209,Z6715,Z2209,Z2209⟩,⟨Z3385,Z7272,Z3385,Z3385⟩⟩,⟨⟨Z686,Z4712,Z686,Z686⟩,⟨(R u126 Z1536 126),Z5608,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6803,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3620,(R Z7465 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z7741,(R u65 Z67 65)⟩,⟨(R u20 Z983 20),Z5209,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6945 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4266 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5343,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2023 71),(R Z6334 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7120,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4463,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1369,Z5503,Z1369,Z1369⟩,⟨Z2244,Z6734,Z2244,Z2244⟩,⟨Z3449,Z7312,Z3449,Z3449⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4937,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1590 95),Z5640,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6828,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3672,Z7500,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,Z7800,(R Z163 u12 12)⟩,⟨Z1053,Z5241,Z1053,Z1053⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R Z2848 u51 51),Z6985,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,Z5379,Z1217,Z1217⟩,⟨(R u121 Z2115 121),Z6434,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z7189 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4508 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u20 Z1405 20),(R Z5529 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6754,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3509,Z7361,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),Z4957,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5670 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2563,Z6859,Z2563,Z2563⟩,⟨Z3718,Z7529,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7555,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4967 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z5678 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),Z6865,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4076 u100 100),Z7814,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R Z5248 u100 100),Z1067,Z1067⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨Z2854,Z6994,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5394,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7201 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z599,Z4547,Z599,Z599⟩,⟨Z1421,Z5540,Z1421,Z1421⟩,⟨(R (R Z2319 u46 46) u61 61),Z6762,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7382,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z7616,(R u65 Z24 65)⟩,⟨Z908,(R Z4996 u100 100),Z908,Z908⟩,⟨Z1726,Z5730,Z1726,Z1726⟩,⟨(R u115 Z2649 115),Z6897,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨Z289,Z4192,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5282,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z1937 40),Z6106,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u40 Z2888 40),Z7054,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z460,Z4383,Z460,Z460⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6606,Z2180,Z2180⟩,⟨Z3353,Z7246,Z3353,Z3353⟩⟩,⟨⟨Z650,Z4636,Z650,Z650⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z6786 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,(R Z7436 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z7696,(R u1 Z40 1)⟩,⟨(R u20 Z972 20),Z5051,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1762 u100 100),Z5786,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u20 Z2682 20),Z6924,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4246,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5324,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z6234 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7081 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,Z4436,Z493,Z493⟩,⟨Z1328,Z5470,Z1328,Z1328⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,⟨Z3413,(R Z7293 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u80 80),Z4723,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1545 126),Z5615,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6808,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3642,(R Z7472 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7750,Z88⟩,⟨(R u20 Z988 20),Z5220,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1827,Z5869,Z1827,Z1827⟩,⟨Z2757,Z6953,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z4284,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5350,Z1182,Z1182⟩,⟨(R u40 Z2053 40),Z6370,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u64 Z3078 64),Z7130,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4474 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u95 Z1379 95),Z5512,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6741,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩,⟨⟨(R Z779 u12 12),Z4942,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5653 u100 100),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2525 57),Z6835,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3691,Z7512,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7581,(R u1 Z12 1)⟩,⟨Z864,(R Z4979 u100 100),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5685 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6882,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,Z7829,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R Z5255 u100 100),Z1074,Z1074⟩,⟨Z1903,Z6046,Z1903,Z1903⟩,⟨(R u127 Z2859 127),Z7012,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u84 84),Z5412,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,⟨Z3317,Z7213,Z3317,Z3317⟩⟩,⟨⟨Z621,Z4567,Z621,Z621⟩,⟨Z1427,Z5556,Z1427,Z1427⟩,⟨Z2332,Z6766,Z2332,Z2332⟩,⟨Z3527,(R Z7403 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7637,(R u65 Z28 65)⟩,⟨(R Z912 u84 84),Z5006,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1735,Z5748,Z1735,Z1735⟩,⟨(R u115 Z2658 115),Z6901,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨Z294,Z4203,Z294,Z294⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨Z1959,Z6122,Z1959,Z1959⟩,⟨Z2911,Z7058,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z467 76),Z4408,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,(R Z5443 u100 100),Z1282,Z1282⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,⟨Z3373,Z7253,Z3373,Z3373⟩⟩,⟨⟨Z654,Z4643,Z654,Z654⟩,⟨(R u95 Z1485 95),Z5598,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,(R Z7443 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,Z7710,(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z5194,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1770,Z5805,Z1770,Z1770⟩,⟨(R u20 Z2686 20),(R Z6933 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4255,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5330,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6262,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7091,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4448,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1338,Z5479,Z1338,Z1338⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨Z3425,(R Z7299 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4924,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1581 95),Z5622,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 Z2439 127),Z6814,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,Z7758,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z996 20),Z5232,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u40 Z1831 40),Z5966,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6971,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4300,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),(R Z5357 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R Z3095 u58 58),Z7150,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4490 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1394,Z5519,Z1394,Z1394⟩,⟨(R u76 Z2272 76),Z6747,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3471,Z7336,Z3471,Z3471⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4949,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1623,(R Z5660 u100 100),Z1623,Z1623⟩,⟨(R u121 Z2542 121),Z6842,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7518,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7590,(R u1 Z16 1)⟩,⟨(R u20 Z877 20),Z4983,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1704 65),(R Z5702 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6887,Z2610,Z2610⟩⟩,⟨⟨Z267,Z4099,Z267,Z267⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨Z1920,Z6062,Z1920,Z1920⟩,⟨(R u115 Z2864 115),Z7021,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u65 Z427 65),Z4358,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5427,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6538,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,Z7221,Z3323,Z3323⟩⟩,⟨⟨Z629,Z4582,Z629,Z629⟩,⟨(R u76 Z1436 76),Z5575,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2342 u125 125),Z6772,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3533,(R Z7413 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7650,(R u65 Z32 65)⟩,⟨Z917,Z5017,Z917,Z917⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,⟨(R (R u115 Z2664 115) u123 123),Z6910,(R (R u115 Z2664 115) u123 123),(R (R u115 Z2664 115) u123 123)⟩⟩,⟨⟨Z298,Z4212,Z298,Z298⟩,⟨Z1116,Z5314,Z1116,Z1116⟩,⟨(R (R Z1974 u104 104) u118 118),Z6146,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7064,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4415,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5448 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2198,Z6694,Z2198,Z2198⟩,⟨Z3380,Z7266,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4684,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5604,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2414,Z6798,Z2414,Z2414⟩,⟨Z3595,(R Z7451 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,Z7717,(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z5200,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1791 u51 51),Z5825,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6938 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z327 71),Z4262,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5340 u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2019 71),(R Z6310 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7107,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4459,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1349,Z5495,Z1349,Z1349⟩,⟨(R Z2238 u123 123),Z6731,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3441,Z7308,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4933,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5629,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6818,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3663,Z7495,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,Z7768,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5237,Z1046,Z1046⟩,⟨(R u40 Z1836 40),Z5982,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2825,Z6980,Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4306,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨(R u57 Z2097 57),Z6406,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7156,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4504 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u20 Z1399 20),(R Z5524 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 Z2280 112),Z6751,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3501,Z7355,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z4954 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u95 Z1634 95),(R Z5666 u100 100),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u121 Z2550 121),Z6847,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,Z7524,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7595,(R u65 Z20 65)⟩,⟨Z895,Z4989,Z895,Z895⟩,⟨Z1714,Z5715,Z1714,Z1714⟩,⟨(R u115 Z2642 115),Z6891,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨Z271,Z4113,Z271,Z271⟩,⟨(R (R Z1098 u30 30) u54 54),Z5268,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨Z2878,Z7033,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4371,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5432,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2167,Z6558,Z2167,Z2167⟩,⟨Z3337,Z7237,Z3337,Z3337⟩⟩,⟨⟨Z644,Z4615,Z644,Z644⟩,⟨Z1464,(R Z5587 u100 100),Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z6780 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,(R Z7422 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7684,(R u1 Z36 1)⟩,⟨(R u115 Z958 115),Z5033,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨Z2678,Z6919,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z314 7),Z4232,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),Z5318,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6182,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2941 57),(R Z7072 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4427,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1315,Z5460,Z1315,Z1315⟩,⟨Z2210,(R Z6716 u80 80),Z2210,Z2210⟩,⟨Z3386,Z7274,Z3386,Z3386⟩⟩,⟨⟨Z695,Z4713,Z695,Z695⟩,⟨(R u126 Z1539 126),Z5609,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u112 Z2428 112),Z6804,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3632,(R Z7466 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7742,(R u65 Z68 65)⟩,⟨(R u20 Z984 20),(R Z5210 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1822,Z5835,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z6946,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4271,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5344,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u104 104),Z6350,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3021 57),Z7121,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4464,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1372 95),Z5504,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2245,Z6735,Z2245,Z2245⟩,⟨Z3451,Z7313,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),Z4938,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1591 95),Z5641,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2507,Z6829,Z2507,Z2507⟩,⟨Z3675,Z7501,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4068,Z7801,(R u76 Z178 76)⟩,⟨Z1054,Z5243,Z1054,Z1054⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R (R Z2850 u51 51) u63 63),Z6988,(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4318,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5380,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6442,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z7191 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4524,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1407,(R Z5530 u100 100),Z1407,Z1407⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨Z3510,Z7370,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z845 65),Z4962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5672 u100 100),Z1659,Z1659⟩,⟨Z2570,Z6860,Z2570,Z2570⟩,⟨Z3719,Z7530,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37912 ok37912)
